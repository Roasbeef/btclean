import BtcLean.Impl.ISA.RV64.VerifyKeyHashAtCapacity

/-!
  # Opening the inline RV64 signature payload

  Appending data still shifts an empty suffix. The inline and allocated
  cases eventually share the zero-count library call and the copy loop.

  Checked claims:
  * The inline continuation passes the exact payload interval and count zero.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.SpendImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {hash signature key : List UInt8}
  {s t u v w x y z b : State}

variable {dst : Word}

/-- Both storage paths call the same stub with the destination just past
the planned payload, its source at the cursor and count zero. -/
def PayloadShift (r : Nat → Word) (m : Memory) (ptr dst : Word) (n : Nat) (t : State) : Prop :=
  t.pc = coreRV64MemmovePLTBase ∧ t.regs 1 = coreRV64BuildSignatureScriptBase + 138 ∧
  PayloadRegs r ptr n t.regs ∧ t.regs 8 = dst ∧ t.regs 10 = dst + word n ∧
  t.regs 11 = dst ∧ t.regs 12 = 0 ∧ t.mem = m

/-- The inline continuation advances past the marker and calls the
move stub with the cursor and the end of the planned payload. -/
theorem inlineShift
    (mapped : Text.Mapped coreRV64BuildSignatureScriptBase coreRV64BuildSignatureScript m)
    (ex : TextAccess permissions coreRV64BuildSignatureScriptBase coreRV64BuildSignatureScript.size)
    (regs : PayloadRegs r ptr n q) (cursor : q 8 = 1) (zero : q 12 = 0) :
    CheckedArrives permissions ⟨coreRV64BuildSignatureScriptBase + 122, q, m⟩
      (PayloadShift r m ptr (pushObject + 1) n) := by
  rv_window mapped ex
  rw [cursor, regs.1.2.1, regs.2.2.2.1]
  have sum : (1 : Word) + (pushObject + word n) = (pushObject + 1) + word n := by
    rw [← BitVec.add_assoc]
    rfl
  rw [sum]
  refine ⟨_, .refl, rfl, rfl, regs.after ?_, rfl, rfl, rfl, zero, rfl⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  simp (disch := omega) only [put_apply, ite_eq_right]

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
