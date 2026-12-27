import BtcLean.Impl.ISA.BlockImages.CoreCoinsRV64
import BtcLean.Impl.ISA.RV64.Chain.Coins.NullScan
import BtcLean.Impl.ISA.RV64.Chain.Host

/-!
# The coinbase test of `UpdateCoins`

The compiler has put the test for a coinbase into the function. It looks for a nonzero byte
in the hash of the first outpoint, four bytes in one round.

Checked claims:

* `updateScan`: one round of the search.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {b : Word} {heap : Memory}

/-- The scan has found a nonzero byte, and the number of inputs is one. -/
def UpdateLeft (pc : Word) (t : State) : Prop := t.pc = pc ∧ t.regs 14 = 1#64

set_option maxRecDepth 65536 in
/-- One round of the search for a nonzero byte. -/
theorem updateScan (code : Linked p CoreCoinsRV64.image heap) (shown : Shown p.readable 8 (b, 104))
    (i : Nat) (lt : i < 8) (w : Nat → Word) (end_ : w 13 = b + 32#64)
    (at_ : w 15 = b + BitVec.ofNat 64 (4 * i)) :
    Leads p lib ⟨coreRV64UpdateCoinsBase + 506#64, w, heap⟩
      (ScanRound (coreRV64UpdateCoinsBase + 506#64) (UpdateLeft (coreRV64UpdateCoinsBase + 88#64))
        (coreRV64UpdateCoinsBase + 518#64) b 15
        [2, 3, 4, 8, 9, 10, 11, 12, 13, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] i w heap) := by
  have code' := code .updateCoins
  have at' (j : Nat) : b + (BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j) =
      b + BitVec.ofNat 64 (4 * i + j) := by rw [← BitVec.ofNat_add]
  have before (j : Nat) (small : j < 4) :
      b + 32#64 ≠ b + (BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j) := by
    intro eq
    have := (BitVec.add_right_inj b).mp eq
    rw [← BitVec.ofNat_add] at this
    have := congrArg BitVec.toNat this
    rw [toNat_small (by omega), toNat_small (by omega)] at this
    omega
  have found (j : Nat) (small : j < 4) (q : Nat → Word) (same : Keeps
      [2, 3, 4, 8, 9, 10, 11, 12, 13, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] q w)
      (other : readLE heap (b + (BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j)) 1 ≠ 0#64)
      (z : q 14 = 1#64) :
      ScanRound (coreRV64UpdateCoinsBase + 506#64) (UpdateLeft (coreRV64UpdateCoinsBase + 88#64))
        (coreRV64UpdateCoinsBase + 518#64) b 15
        [2, 3, 4, 8, 9, 10, 11, 12, 13, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] i w heap
        ⟨coreRV64UpdateCoinsBase + 88#64, q, heap⟩ :=
    ⟨rfl, same, .inl ⟨⟨rfl, z⟩, 4 * i + j, by omega, by rwa [← at']⟩⟩
  rv_run code' 88 476
  refine leads_branch (fun zero => ?_) fun other => ?_
  · rv_run code' 88
    refine leads_branch (fun one => ?_) fun other => ?_
    · rv_run code' 88
      refine leads_branch (fun two => ?_) fun other => ?_
      · rv_run code' 88
        refine leads_branch (fun three => ?_) fun other => ?_
        · rv_run code' 88 518 506
          refine .done ⟨rfl, by dsimp only; rv_keeps, .inr ⟨fun j small => ?_, ?_, ?_⟩⟩
          · have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
            rcases this with rfl | rfl | rfl | rfl
            · exact zero
            · rwa [← at']
            · rwa [← at']
            · rwa [← at']
          · dsimp only
            rv_fact
          · dsimp only
            by_cases last : i = 7
            · subst last
              rw [ite_eq_left (by rw [← BitVec.ofNat_add]), ite_eq_left rfl]
              rfl
            · rw [ite_eq_right last, ite_eq_right fun eq => last (by
                have := (BitVec.add_right_inj b).mp eq
                rw [show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add] at this
                have := congrArg BitVec.toNat this
                rw [toNat_small (by omega), toNat_small (by omega)] at this
                omega)]
              rfl
        · rv_run code' 88
          rw [ite_eq_right (before 3 (by decide))]
          exact .done (found 3 (by decide) _ (by rv_keeps) other (by rv_fact))
      · rv_run code' 88
        rw [ite_eq_right (before 2 (by decide))]
        exact .done (found 2 (by decide) _ (by rv_keeps) other (by rv_fact))
    · rv_run code' 88
      rw [ite_eq_right (before 1 (by decide))]
      exact .done (found 1 (by decide) _ (by rv_keeps) other (by rv_fact))
  · rv_run code' 88
    rw [ite_eq_right (by simpa using before 0 (by decide))]
    exact .done (found 0 (by decide) _ (by rv_keeps) (by simpa using other)
      (by rv_fact))

end BtcLean.Impl.ISA.RV64.Chain
