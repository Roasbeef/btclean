import BtcLean.Impl.ISA.X86.VerifyReachPk
import BtcLean.Impl.ISA.X86.EvalProgram

/-!
  # Passing the represented locking script into x86-64 EvalScript

  The verifier initializes two local execution records and runs
  the empty unlocking script before reaching the locking script.
  The selected coin's script and its object occupy separate storage
  from the two frames and any supplied error output.

  Checked claims:
  * Both prevector layouts and all script bytes survive the prefix.
  * The linked reader and initialized interpreter remain available.
  * Either call receives the represented script as a base program.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead readByte)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {m heap : Memory} {p : Permissions} {s t : State} {r : Nat → Word}
  {bias sp base fs canary err data stop obj a : Word} {n : Nat} {bytes : List UInt8}

/-- The caller supplies a represented locking script and its linked
reader before initializing either execution record. -/
structure Locking (p : Permissions) (m : Memory) (eval sp err fs obj data stop : Word)
    (bytes : List UInt8) : Prop where
  /-- The prevector has the correct size and data pointer. -/
  storage : Storage m obj data bytes.length
  /-- The actual bytes are those of the selected coin. -/
  view : ScriptRange m data stop bytes
  /-- The raw size field is readable. -/
  size : UserSpan p.readable (obj + 28) 4
  /-- An external data pointer can be read. -/
  ptr : UserSpan p.readable obj 8
  /-- The preceding writes miss the entire script object. -/
  object : Outside sp err obj 32
  /-- The preceding writes miss the script bytes. -/
  script : Outside sp err data bytes.length
  /-- The checked token reader at the interpreter's load bias is available. -/
  reader : Eval.Reader p m eval sp fs data bytes.length

/-- A protected caller range includes every field in it. -/
theorem Outside.field (h : Outside sp err a n) (i j : Nat) (fits : i + j ≤ n) :
    Outside sp err (a + BitVec.ofNat 64 i) j :=
  ⟨h.1.field i j fits, fun nz => (h.2 nz).field i j fits⟩

/-- Every byte of a disjoint region is unchanged by the verifier prefix. -/
theorem Preserved.byte (keep : Preserved sp err m heap) (safe : Outside sp err a n)
    {i : Nat} (hi : i < n) : heap (a + word i) = m (a + word i) := by
  have eq := keep _ _ (safe.field i 1 (by omega))
  rw [readByte, readByte] at eq
  simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

/-- The verifier prefix preserves the prevector layout and the bytes
between the represented cursors. The reader remains executable. -/
theorem Locking.after (pk : Locking p s.mem base sp err fs obj data stop bytes)
    (path : CheckedTrace p s t) (keep : Preserved sp err s.mem t.mem) :
    Locking p t.mem base sp err fs obj data stop bytes := by
  refine ⟨?_, ⟨pk.view.span, pk.view.bound, ?_⟩, pk.size, pk.ptr,
    pk.object, pk.script, { pk.reader with
      code := Eval.preserve path pk.reader.code pk.reader.exec }⟩
  · have ptr : readLE t.mem obj 8 = readLE s.mem obj 8 := by
      simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using
        keep _ _ (pk.object.field 0 8 (by decide))
    unfold Storage
    erw [ptr, keep _ _ (pk.object.field 28 4 (by decide))]
    exact pk.storage
  · exact fun i hi => (keep.byte pk.script hi).trans (pk.view.contents i hi)

/-- Either linked call supplies the base version, stack, link, guard,
execution data and original represented script at interpreter entry. -/
theorem Locking.forCall {link obj script : Word}
    (pk : Locking p s.mem (bias + coreAMD64EvalScriptBase) sp (r 9) fs script data stop bytes)
    (ctx : Context p s.mem bias sp fs (r 9) canary)
    (path : CheckedTrace p s t) (keep : Preserved sp (r 9) s.mem t.mem)
    (call : EvalCall (bias + coreAMD64VerifyScriptBase) sp fs r link script obj t)
    (record : Object obj) (target : (bias + coreAMD64VerifyScriptBase + link).toNat < 2 ^ 47) :
    Eval.Program p t.mem (bias + coreAMD64EvalScriptBase) sp fs (r 9) canary
      (bias + coreAMD64VerifyScriptBase + link) t.regs data stop bytes := by
  obtain ⟨_, _, stack, _, _, _, script, _, _, version, output, slot, ret⟩ := call
  have now := ctx.after path keep
  have current := pk.after path keep
  refine ⟨now.warm, child_access ctx.read, child_access ctx.write, ctx.aligned,
    stack, by rw [version]; rfl, Spend.xSlot ctx.read (by decide), slot,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, current.view, current.reader⟩
  · rw [output]
    exact ⟨ctx.tls, stackPrefix ctx.away.1 (by decide), outside_outputs ctx.away record, now.value,
      Spend.xSlot ctx.read (by decide), outside_link ctx.status record, ret,
      target⟩
  · rw [output]
    exact outputs ctx.write ctx.status record
  · rw [script]
    exact pk.size
  · rw [script]
    exact pk.ptr
  · rw [script, output]
    exact ⟨stackPrefix pk.object.1 (by decide), outside_outputs pk.object record⟩
  · rw [output]
    exact ⟨stackPrefix pk.script.1 (by decide), outside_outputs pk.script record⟩
  · rw [script]
    exact current.storage

/-- The checked call supplies the base version, stack, link, guard,
execution data and original locking script at interpreter entry. -/
theorem Locking.program (pk : Locking p s.mem (bias + coreAMD64EvalScriptBase) sp (r 9) fs
      (r 6) data stop bytes)
    (ctx : Context p s.mem bias sp fs (r 9) canary)
    (path : CheckedTrace p s t)
    (start : LockingCall (bias + coreAMD64VerifyScriptBase) sp fs canary r s.mem t) :
    Eval.Program p t.mem (bias + coreAMD64EvalScriptBase) sp fs (r 9) canary
      (bias + coreAMD64VerifyScriptBase + 523) t.regs data stop bytes :=
  pk.forCall ctx path start.2.1 start.1 (.inr rfl) (ctx.exec.2 523 (by decide +kernel)).1

end BtcLean.Impl.ISA.X86.Verify
