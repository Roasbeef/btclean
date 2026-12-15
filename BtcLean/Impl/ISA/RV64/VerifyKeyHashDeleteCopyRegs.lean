import BtcLean.Impl.ISA.RV64.VerifyKeyHashDeleteLoop

/-!
  # The live RV64 deletion cursors

  Use the same cursor and register identities for every range, including
  the empty initial range.

  Checked claims:
  * The cursor arithmetic agrees with the two inline memory intervals.
  * Local temporary updates preserve both count and pointer registers.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {hash signature key : List UInt8}
  {s t u v w x y z b : State}

open Core.SequencePool (signatureBuffer)

variable {data : Word} {back out : State} {idx len removed : Nat}
  {kept : List UInt8}

/-- Advancing the first cursor by a bounded byte count gives the
iterator for the corresponding original offset. -/
theorem lockAt_add (i n : Nat) : lockAt (i + n) = lockAt i + word n := by
  simp only [lockAt, word, BitVec.ofNat_add, BitVec.add_assoc]

/-- The next free byte follows the already written range. -/
theorem resultAt_add (i n : Nat) : resultAt (i + n) = resultAt i + word n := by
  simp only [resultAt, word, BitVec.ofNat_add, BitVec.add_assoc]

/-- Both live pointers, the frame and the two global registers are
among the registers preserved by the nested calls. -/
theorem DeleteLive.keep {a : Nat → Word} (h : DeleteLive r q)
    (eq : ∀ j, j ∈ [2, 3, 4, 21, 24] → a j = q j) : DeleteLive r a := by
  obtain ⟨top, gp, tp, pat, obj⟩ := h
  exact ⟨(eq 2 (by decide)).trans top, (eq 3 (by decide)).trans gp,
    (eq 4 (by decide)).trans tp, (eq 21 (by decide)).trans pat, (eq 24 (by decide)).trans obj⟩

/-- The working cursors and counts survive updates to temporary
registers and every nested zero-length move. -/
theorem DeleteRegs.keep {a : Nat → Word} (h : DeleteRegs r q data n removed)
    (eq : ∀ j, j ∈ [2, 3, 4, 8, 19, 20, 21, 22, 23, 24, 26] → a j = q j) :
    DeleteRegs r a data n removed := by
  obtain ⟨live, cur, found, cap, size, stop, op⟩ := h
  refine ⟨live.keep ?_, (eq 8 (by decide)).trans cur, (eq 19 (by decide)).trans found,
    (eq 20 (by decide)).trans cap, (eq 22 (by decide)).trans size,
    (eq 23 (by decide)).trans stop, (eq 26 (by decide)).trans op⟩
  intro j hj
  apply eq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢
  omega

/-- The destination follows the current result, and both low and
full counts measure the distance between the cursors. -/
def CopyRegs (r q : Nat → Word) (i len n removed : Nat) : Prop :=
  DeleteRegs r q (lockAt i) len removed ∧ q 9 = resultAt len ∧
    q 18 = word n ∧ q 25 = word n ∧ q 27 = lockAt (i + n)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
