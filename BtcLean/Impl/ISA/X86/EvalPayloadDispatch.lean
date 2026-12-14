import BtcLean.Impl.ISA.X86.EvalPayloadFirst

/-!
  # x86-64 dispatch for a nonempty data push

  The checked dispatcher tests the size of the reader's actual vector.
  Every push form uses the same copy helper when the main stack is
  full and MINIMALDATA is off.

  Checked claims:
  * A positive payload forces an opcode through OP_PUSHDATA4.
  * The call supplies the stack, null insertion position, data vector
    and exact return address while keeping the script object pointer.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Scan (Framed)
open GetOp (newPC deletePC UserPermit)
open Numeric (LiveExit)

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {m heap out : Memory} {f : Flags}
  {r regs : Nat → Word} {base sp low fs err ret data stop canary buf a : Word}
  {op : UInt8} {tail rest : List UInt8} {token : Script.Token} {n k : Nat}
  {s t u : State} {response : State → Option State}

open Numeric (pushLink handler_eq)

/-- Only a push opcode can carry a nonempty payload. -/
theorem push (parse : Script.Token.read op tail = some (token, rest))
    (pos : 0 < token.data.length) : token.opcode.toNat ≤ 78 := by
  rw [(Script.Token.read_consumes parse).1]
  by_contra! high
  rw [Script.Interpreter.Token.read_of_lt high] at parse
  cases parse
  exact (Nat.lt_irrefl 0 pos).elim

/-- Subtracting the two vector pointers recovers the actual byte count. -/
theorem lengthAt {limit : Word} {bytes : List UInt8}
    (holds : Output.Holds m (sp + 288#64) buf limit bytes)
    (size : bytes.length < 2 ^ 64) :
    (readLE m (sp + 296#64) 8 - readLE m (sp + 288#64) 8).toNat = bytes.length := by
  have last := holds.1.2.1
  rw [BitVec.add_assoc] at last
  rw [show readLE m (sp + 296#64) 8 = buf + word bytes.length from last, holds.1.1,
    BitVec.add_comm buf, BitVec.add_sub_cancel, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt size]

/-- Subtracting the two vector pointers recovers the actual byte count. -/
theorem lengthOfFits {bytes : List UInt8}
    (holds : Output.Holds m (sp + 288#64) buf (buf + word bytes.length) bytes)
    (size : bytes.length < 2 ^ 64) :
    (readLE m (sp + 296#64) 8 - readLE m (sp + 288#64) 8).toNat = bytes.length :=
  lengthAt holds size

/-- Successful reads of short push data take the linked dispatch
branch with the original frame and script pointer. The capacity
may exceed the actual size when a later read reused the buffer. -/
theorem dispatch {limit : Word} (image : Mapped base coreAMD64EvalScript m)
    (exec : UserSpan p.executable base coreAMD64EvalScript.size)
    (access : UserSpan p.readable sp 1848)
    (env : Eval.Copy.Resources p live m (base + 1094) sp low (r 7) fs canary)
    (top : regs 4 = sp) (bp : regs 5 = sp + 1840) (success : regs 0 = 1)
    (version : (readLE m (sp + 168#64) 4).truncate 32 = 0)
    (active : (readLE m (sp + 112#64) 4).truncate 32 = -1)
    (opcode : readLE m (sp + 180#64) 4 = word token.opcode.toNat)
    (bound : token.opcode.toNat ≤ 78)
    (holds : Output.Holds m (sp + 288#64) buf limit token.data)
    (size : token.data.length ≤ 520) :
    ∃ rs flags,
      CheckedTrace p ⟨base + 533, regs, f, m, fs⟩ ⟨base + 1094 + 627, rs, flags, m, fs⟩ ∧
      rs 4 = sp ∧ rs 5 = sp + 1840 ∧ rs 12 = regs 12 ∧
      Mapped (base + 1094) Numeric.handler m ∧
      UserSpan p.executable (base + 1094) Numeric.handler.size ∧
      UserSpan p.writable (sp - 8) 8 ∧ (base + 1094 + -0x677e6).toNat < 2 ^ 47 := by
  have fits : 0 + 2048 ≤ coreAMD64EvalScript.size := by decide +kernel
  have code := region_mapped image 0 2048
  have ex := region_span exec fits
  rw [BitVec.add_zero, ← body_eq] at code ex
  obtain ⟨_, ⟨pc, rs, flags, mem, seg⟩, branch, dest, _, tls, same, keep⟩ :=
    afterRead (n := token.opcode.toNat) (fs := fs) (f := f) code bp access success version active
      (by rw [lengthAt holds (by omega)]; exact size) opcode (by omega) ex
  dsimp only at dest tls same keep
  rw [ite_eq_right (by omega), show base + 1721 = base + 1094 + 627 by
    rw [BitVec.add_assoc]; rfl] at dest
  subst pc seg mem
  have fits' : 1094 + 1190 ≤ coreAMD64EvalScript.size := by decide +kernel
  have mapped := region_mapped image 1094 1190
  have fetch := region_span exec fits'
  rw [← handler_eq] at mapped fetch
  have write : UserSpan p.writable (sp - 8) 8 := by
    rw [env.depth, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    have w := env.write.field 112 8 (by decide)
    rw [BitVec.add_assoc] at w
    exact w
  have target : (base + 1094 + -0x677e6).toNat < 2 ^ 47 := by
    have h := (env.exec.2 0 (by decide +kernel)).1
    rw [← BitVec.add_zero (base + 1094 + -0x677e6)]
    exact h
  exact ⟨rs, flags, branch,
    (keep 4 (by decide) (by decide) (by decide)).trans top,
    (keep 5 (by decide) (by decide) (by decide)).trans bp,
    keep 12 (by decide) (by decide) (by decide), mapped, fetch, write, target⟩

/-- A successful nonempty push in the element limit reaches the
linked copy helper with the original reader vector. -/
theorem call (image : Mapped base coreAMD64EvalScript m)
    (exec : UserSpan p.executable base coreAMD64EvalScript.size)
    (access : UserSpan p.readable sp 1848)
    (env : Eval.Copy.Resources p live m (base + 1094) sp low (r 7) fs canary)
    (top : regs 4 = sp) (bp : regs 5 = sp + 1840) (success : regs 0 = 1)
    (version : (readLE m (sp + 168#64) 4).truncate 32 = 0)
    (active : (readLE m (sp + 112#64) 4).truncate 32 = -1)
    (opcode : readLE m (sp + 180#64) 4 = word token.opcode.toNat)
    (bound : token.opcode.toNat ≤ 78)
    (holds : Output.Holds m (sp + 288#64) buf (buf + word token.data.length) token.data)
    (size : token.data.length ≤ 520)
    (minimal : (readLE m (sp + 68#64) 4).truncate 32 = 0)
    (ptr : readLE m (sp + 160#64) 8 = r 7)
    (src : readLE m (sp + 136#64) 8 = sp + 288#64)
    (empty : Output.Header m (r 7) 0 0 0) :
    CheckedArrives p ⟨base + 533, regs, f, m, fs⟩ (fun t =>
      t.pc = base + 1094 + -0x677e6 ∧ t.fsBase = fs ∧ t.regs 4 = low + 128#64 ∧
      t.regs 5 = sp + 1840 ∧ t.regs 3 = r 7 ∧ t.regs 7 = r 7 ∧ t.regs 6 = 0 ∧
      t.regs 2 = sp + 288#64 ∧ t.regs 12 = regs 12 ∧
      t.mem = pushLink m low (base + 1094 + 1017)) := by
  obtain ⟨_, flags, branch, rsp, saved, script, mapped, fetch, write, target⟩ :=
    dispatch (f := f) image exec access env top bp success version active opcode bound holds size
  obtain ⟨_, t, path, addr, seg, cur, fp, stack, dst, pos, vec, keep, mem⟩ :=
    Eval.Copy.callCopyWithScript (f := flags) (fs := fs) mapped rsp saved
      env.depth access write minimal ptr src env.output.2.1 empty target fetch
  exact ⟨(exec.2 533 (by decide +kernel)).1, t, branch.trans path, addr, seg, cur, fp, stack, dst,
    pos, vec, keep.trans script, mem⟩

end BtcLean.Impl.ISA.X86.Eval.Payload
