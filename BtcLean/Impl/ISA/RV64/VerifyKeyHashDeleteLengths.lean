import BtcLean.Impl.ISA.RV64.VerifyKeyHashDeleteCompareRegs

/-!
  # Measuring both operands of the deletion comparison

  The code loads the signature object's count and the local iterator.
  An allocated pattern always exceeds every remaining suffix.

  Checked claims:
  * The inline branch receives the complete size and the external branch
  *     receives its unbiased size. Both have the same true locking suffix length.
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

/-- The linked length test selects the actual pattern representation
and prepares the exact remaining length for the next branch. -/
theorem deleteLengths
    (mapped : Text.Mapped coreRV64FindAndDeleteBase coreRV64FindAndDelete m)
    (ex : TextAccess permissions coreRV64FindAndDeleteBase coreRV64FindAndDelete.size)
    (regs : DeleteRegs r q (lockAt idx) len removed)
    (locals : DeleteLocals m (lockAt idx) len)
    (count : readLE m (pushObject + 28) 4 = word (patternCount n))
    (limit : n ≤ 523) (bound : idx ≤ 25) :
    CheckedArrives permissions ⟨coreRV64FindAndDeleteBase + 198, q, m⟩ (fun t =>
      t.pc = coreRV64FindAndDeleteBase + (if n ≤ 28 then 388 else 240) ∧
      Remaining r t.regs idx len removed ∧ PatternRegs t.regs n ∧ t.mem = m) := by
  obtain ⟨⟨top, gp, tp, pattern, obj⟩, _, found, cap, old, stop, op⟩ := regs
  have few := patternCount_small limit
  have value : (word (patternCount n)).toNat = patternCount n := by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rv_window mapped ex
  rw [pattern, count, top, locals.2.2.1, stop, cap, lockAt_remaining bound,
    Tokenizer.extend_small (by omega : patternCount n < 2 ^ 31),
    Tokenizer.extend_small (by omega : 25 - idx < 2 ^ 31), value,
    show (28 : Word).toNat = 28 from rfl]
  refine ⟨access (by decide), access (by decide), _, .refl, ?_,
    ⟨⟨⟨top, gp, tp, pattern, obj⟩, rfl, found, cap, old, stop, op⟩, rfl, rfl⟩, ?_, rfl⟩
  · dsimp only
    have discr : patternCount n ≤ 28 ↔ n ≤ 28 := by
      unfold patternCount
      split <;> omega
    simp only [decide_eq_true_eq, discr]
    split <;> rfl
  unfold PatternRegs patternCount
  split
  · rw [growthLow (by omega : n ≤ 784)]
    exact ⟨rfl, rfl, rfl⟩
  exact patternUnbias limit

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
