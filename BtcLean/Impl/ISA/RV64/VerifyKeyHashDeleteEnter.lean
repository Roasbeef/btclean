import BtcLean.Impl.ISA.RV64.VerifyKeyHashDeleteSave

/-!
  # Entering the RV64 signature deletion scan

  The same entry accepts both script representations. The common
  comparison sees the unbiased, nonzero pattern length.

  Checked claims:
  * The prologue preserves the script addresses and saves the original caller.
  * The inline and external branches both reach the locking length load.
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

/-- The live script addresses and frame are stable throughout the scan. -/
def DeleteLive (r q : Nat → Word) : Prop :=
  q 2 = deleteFrame ∧ q 3 = r 3 ∧ q 4 = r 4 ∧ q 21 = pushObject ∧ q 24 = checkFrame + 56

/-- The encoded count selects the matching size branch after the
callee saves the link, guard and all twelve preserved registers. -/
theorem saveDelete
    (mapped : Text.Mapped coreRV64FindAndDeleteBase coreRV64FindAndDelete m)
    (ex : TextAccess permissions coreRV64FindAndDeleteBase coreRV64FindAndDelete.size)
    (top : r 2 = checkFrame) (script : r 10 = checkFrame + 56) (pattern : r 11 = pushObject)
    (count : readLE m (pushObject + 28) 4 = word (patternCount n)) (bound : n ≤ 523)
    (cell : readLE m 0xd04a98 8 = 0x6028) (guard : readLE m 0x6028 8 = 0xc0ffee) :
    CheckedArrives permissions ⟨coreRV64FindAndDeleteBase, r, m⟩ (fun t =>
      t.pc = coreRV64FindAndDeleteBase + (if n ≤ 28 then 56 else 54) ∧
      DeleteLive r t.regs ∧ t.regs 15 = word (patternCount n) ∧ t.mem = deleteSave m r) := by
  rv_window mapped ex
  change readLE m (coreRV64FindAndDeleteBase + (7065602#64 + -1480)) 8 = 0x6028 at cell
  erw [cell, pattern, count, guard]
  refine ⟨access (by decide), access (by decide), access (by decide), ?_⟩
  rv_stores mapped ex as saved with [top]
  have limit : patternCount n ≤ 552 := by unfold patternCount; split <;> omega
  have value : (word (patternCount n)).toNat = patternCount n := by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [Tokenizer.extend_small (by omega : patternCount n < 2 ^ 31), value]
  refine ⟨_, .refl, ?_, ⟨rfl, rfl, rfl, pattern, script⟩, rfl, rfl⟩
  dsimp only
  rw [show (28 : Word).toNat = 28 from rfl]
  have discr : patternCount n ≤ 28 ↔ n ≤ 28 := by
    unfold patternCount
    split <;> omega
  simp only [decide_eq_true_eq, discr]
  split <;> rfl

/-- The allocated path subtracts the bias in a word-sized operation.
Both forms reach the nonempty branch with the same true count. -/
theorem deleteNonempty
    (mapped : Text.Mapped coreRV64FindAndDeleteBase coreRV64FindAndDelete m)
    (ex : TextAccess permissions coreRV64FindAndDeleteBase coreRV64FindAndDelete.size)
    (live : DeleteLive r q) (count : q 15 = word (patternCount n)) (pos : 0 < n)
    (bound : n ≤ 523) :
    CheckedArrives permissions
      ⟨coreRV64FindAndDeleteBase + (if n ≤ 28 then 56 else 54), q, m⟩ (fun t =>
        t.pc = coreRV64FindAndDeleteBase + 60 ∧ DeleteLive r t.regs ∧ t.mem = m) := by
  have nz : word n ≠ 0 := by
    intro eq
    have same := congrArg BitVec.toNat eq
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      show (0 : Word).toNat = 0 from rfl] at same
    omega
  unfold patternCount at count
  obtain ⟨top, gp, tp, dst, src⟩ := live
  by_cases short : n ≤ 28
  · rw [ite_eq_left short] at count ⊢
    rv_window mapped ex
    simp only [count, beq_iff_eq, nz, ↓reduceIte]
    exact ⟨_, .refl, rfl, ⟨top, gp, tp, dst, src⟩, rfl⟩
  rw [ite_eq_right short] at count ⊢
  have minus : word (n + 29) + (-29) = word n := by
    rw [word, BitVec.ofNat_add, BitVec.add_assoc]
    change word n + 0 = word n
    exact BitVec.add_zero _
  rv_window mapped ex
  simp only [count, minus, Tokenizer.extend_small (by omega : n < 2 ^ 31), beq_iff_eq,
    nz, ↓reduceIte]
  exact ⟨_, .refl, rfl, ⟨top, gp, tp, dst, src⟩, rfl⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
