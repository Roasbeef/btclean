import BtcLean.Impl.ISA.RV64.VerifyEmpty
import BtcLean.Impl.ISA.RV64.EvalProgram

/-!
  # Passing either represented script into RV64 EvalScript

  The verifier uses distinct execution records for the unlocking
  and locking scripts. For each call the script object and bytes
  lie outside both frames and the optional error output.

  Checked claims:
  * Both prevector layouts and all script bytes survive the prefix.
  * The linked reader and initialized interpreter remain available.
  * Each call receives the original script as a base program.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {m heap : Memory} {p : Permissions} {s : State} {r : Nat → Word}
  {bias fn sp base guard canary err data stop obj a : Word} {n : Nat} {bytes : List UInt8}

/-- The caller supplies a represented script and its linked
reader before initializing either execution record. -/
structure Locking (p : Permissions) (m : Memory) (eval sp err guard obj data stop : Word)
    (bytes : List UInt8) : Prop where
  /-- The prevector has the correct size and data pointer. -/
  storage : Storage m obj data bytes.length
  /-- The actual bytes are those of the corresponding script. -/
  view : ScriptRange m data stop bytes
  /-- The raw size field is readable. -/
  size : DataAccess p.readable (obj + 28) 4
  /-- An external data pointer can be read. -/
  ptr : DataAccess p.readable obj 8
  /-- The preceding writes miss the entire script object. -/
  object : Outside sp err obj 32
  /-- The preceding writes miss the script bytes. -/
  script : Outside sp err data bytes.length
  /-- The checked token reader at the interpreter's load bias is available. -/
  reader : Eval.Reader p m eval (child sp) guard data bytes.length
  /-- The reader's text lies outside the verifier's writable fields. -/
  text : Outside sp err (eval + 0xa50a) TokenizerImages.coreRV64GetOp.size

/-- Every byte of a disjoint region is unchanged by the verifier prefix. -/
theorem Preserved.byte (keep : Preserved sp err m heap) (safe : Outside sp err a n)
    {i : Nat} (hi : i < n) : heap (a + word i) = m (a + word i) := by
  have eq := keep _ _ (safe.field i 1 (by omega))
  rw [readByte, readByte] at eq
  simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

/-- The verifier prefix preserves the original storage layout and
the same bytes between the represented cursors. -/
theorem Locking.after (pk : Locking p m base sp err guard obj data stop bytes)
    (env : Environment p m base sp err guard canary)
    (keep : Preserved sp err m heap) :
    Locking p heap base sp err guard obj data stop bytes := by
  refine ⟨?_, ⟨pk.view.span, pk.view.bound, ?_⟩, pk.size, pk.ptr,
    pk.object, pk.script, ?_, pk.text⟩
  · have ptr : readLE heap obj 8 = readLE m obj 8 := by
      simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using
        keep _ _ (pk.object.field 0 8 (by decide))
    unfold Storage
    erw [ptr, keep _ _ (pk.object.field 28 4 (by decide))]
    exact pk.storage
  · exact fun i hi => (keep.byte pk.script hi).trans (pk.view.contents i hi)
  · exact { pk.reader with
      code := keep.mapped pk.text pk.reader.code
      cell := ⟨pk.reader.cell.1, (keep _ _ env.ptr.2.2).trans pk.reader.cell.2.1,
        pk.reader.cell.2.2⟩ }

/-- At either base script call the verified execution record and
the original script object supply the interpreter entry conditions. -/
theorem Locking.programAt {retPC object record : Word}
    (pk : Locking p m (bias + coreRV64EvalScriptBase) sp (r 15) guard
      object data stop bytes)
    (loaded : Loaded p m bias sp (r 15) fn) (frames : Frames p sp)
    (env : Environment p m (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (call : EvalCall (bias + coreRV64VerifyScriptBase) sp guard r retPC object record s)
    (even : retPC &&& ~~~1 = retPC) (fields : Fields sp (r 15) s.regs)
    (keep : Preserved sp (r 15) m s.mem) :
    Eval.Program p s.mem (bias + coreRV64EvalScriptBase) (child sp) guard canary
      s.regs data stop bytes := by
  obtain ⟨_, ret, _, script, _, _, ver, _, _, _, args⟩ := call
  have cur := pk.after env keep
  have now := env.after keep
  obtain ⟨_, write, align, read, store⟩ := frames
  have aligned : (child sp).toNat % 8 = 0 := by
    rw [child, BitVec.toNat_add]
    change (sp.toNat + 18446744073709549872) % 2 ^ 64 % 8 = 0
    omega
  rw [← script] at cur
  refine ⟨now.warm, read, store, aligned, ?_, ?_, ?_, now.guardAccess fields,
    (now.outputs write (by omega) fields).1, cur.size, cur.ptr,
    ⟨cur.object.2.1, fields.outside cur.object⟩, ⟨cur.script.2.1, fields.outside cur.script⟩,
    cur.storage, cur.view, cur.reader⟩
  · rw [args.1, child, BitVec.add_assoc, show (-1744 : Word) + 1744 = 0#64 by decide,
      BitVec.add_zero]
  · rw [ret]
    exact Guard.aligned_add loaded.2.1.1 even
  · rw [ver]
    rfl

/-- The checked call supplies the base version, stack, link, guard,
execution data and original locking script at interpreter entry. -/
theorem Locking.program (pk : Locking p m (bias + coreRV64EvalScriptBase) sp (r 15) guard
      (r 11) data stop bytes)
    (loaded : Loaded p m bias sp (r 15) fn) (frames : Frames p sp)
    (env : Environment p m (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (call : EvalCall (bias + coreRV64VerifyScriptBase) sp guard r 328 (r 11) 344 s)
    (keep : Preserved sp (r 15) m s.mem) :
    Eval.Program p s.mem (bias + coreRV64EvalScriptBase) (child sp) guard canary
      s.regs data stop bytes := by
  have ⟨_, _, _, _, _, _, _, output, status, _⟩ := call
  exact pk.programAt loaded frames env call (by decide) ⟨.inr output, status⟩ keep

end BtcLean.Impl.ISA.RV64.Verify
