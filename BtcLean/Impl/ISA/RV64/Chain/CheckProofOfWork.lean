import BtcLean.Consensus.Pow.CheckProofOfWork
import BtcLean.Impl.ISA.BlockImages.CoreHeaderRV64
import BtcLean.Impl.ISA.RV64.Chain.SetCompact
import BtcLean.Impl.ISA.RV64.Chain.UintCompare
import BtcLean.Impl.ISA.RV64.Chain.UintEqual
import BtcLean.Impl.ISA.RV64.Chain.UintToArith

/-!
  # The proof-of-work check in Core on RV64

  CheckProofOfWork decodes the target of a header, tests its range, and
  compares the block hash with it.

  Checked claims:
  * `leads_checkProofOfWork`: the function returns the result of the consensus
    check for the hash, the target bits and the limit in memory.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus BtcLean.Consensus.Pow
open Wide

variable {p : Permissions} {lib : Library} {cell : Word} {m heap : Memory} {r u : Nat → Word}
  {bits : UInt32} {hash : Hash256} {params : PowParams}

private theorem refused (h : compactNegative bits = true ∨ setCompact bits = 0 ∨
    compactOverflow bits = true ∨ params.powLimit < setCompact bits) :
    flag (params.checkProofOfWork hash bits) = 0#64 := by
  have none : params.deriveTarget bits = none := by
    rw [PowParams.deriveTarget, ite_eq_left]
    simpa [or_assoc] using h
  rw [PowParams.checkProofOfWork, none]
  rfl

private theorem compared (neg : compactNegative bits = false) (some : setCompact bits ≠ 0)
    (over : compactOverflow bits = false) (le : ¬params.powLimit < setCompact bits) :
    params.checkProofOfWork hash bits = decide (hashToNat hash ≤ setCompact bits) := by
  have : params.deriveTarget bits = .some (setCompact bits) := by
    rw [PowParams.deriveTarget, ite_eq_right]
    simp [neg, some, over, le]
  rw [PowParams.checkProofOfWork, this]

private theorem flag_zero {b : Bool} : flag b = 0#64 ↔ b = false := by cases b <;> decide

/-- The end of the function. -/
macro "leave" code:ident : tactic =>
  `(tactic| (rv_run $code; rv_run $code; rv_return))

set_option maxRecDepth 65536 in
/-- CheckProofOfWork returns the result of the consensus check. -/
theorem leads_checkProofOfWork (host : Host p lib cell m)
    (code : Linked p CoreHeaderRV64.image m) (uint : Linked p CoreUintRV64.image m)
    (link : (r 1).toNat % 2 = 0) (stack : Owned p.readable p.writable 16 (r 2 - 4512#64, 4512))
    (src : Shown p.readable 1 (r 10, 32)) (top : Shown p.readable 1 (r 12 + 216#64, 32))
    (one : Apart (r 2 - 4512#64, 4512) (r 10, 32))
    (two : Apart (r 2 - 4512#64, 4512) (r 12 + 216#64, 32))
    (bytes : Symbolic.Bytes m (r 10) hash.bytes) (arg : (r 11).setWidth 32 = bits.toBitVec)
    (limit : number m (r 12 + 216#64) 32 = params.powLimit) :
    Leads p lib ⟨coreRV64CheckProofOfWorkBase, r, m⟩
      (Returned ⟨coreRV64CheckProofOfWorkBase, r, m⟩ [(r 2 - 4512#64, 4512)] fun q _ =>
        q 10 = flag (params.checkProofOfWork hash bits)) := by
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, cover, _⟩ := host
  have code' := code .checkProofOfWork
  rv_run code'
  have negLive : r 2 + 18446744073709551462#64 ≠ 0#64 := host.live (by region)
  have overLive : r 2 + 18446744073709551463#64 ≠ 0#64 := host.live (by region)
  rv_call leads_setCompact host uint (bits := bits) with q heap changes ⟨result, value, sign, over⟩
  have code' := code .checkProofOfWork
  rv_run code'
  refine leads_branch (fun h => ?_) fun h => ?_
  · rv_run code'
    rv_call leads_uintEqual host uint with q heap changes result
    rw [value] at result
    have value := (number_changes changes (by region)).trans value
    have code' := code .checkProofOfWork
    rv_run code'
    refine leads_branch (fun some => ?_) fun h => ?_
    · rv_run code'
      refine leads_branch (fun h => ?_) fun h => ?_
      · rv_run code'
        rv_call leads_uintToArith host uint with q heap changes ⟨result, first⟩
        rw [(number_changes (rs := [(r 2 - 4512#64, 4512)]) (by region) (by region)).trans limit]
          at first
        have value := (number_changes changes (by region)).trans value
        have code' := code .checkProofOfWork
        rv_run code'
        rv_call leads_uintCompare host uint with q heap changes result
        rw [first, value] at result
        have value := (number_changes changes (by region)).trans value
        have code' := code .checkProofOfWork
        rv_run code'
        simp only [order_more_iff]
        refine leads_branch (fun h => ?_) fun h => ?_
        · leave code'
          exact (refused (.inr (.inr (.inr h)))).symm
        · rv_run code'
          rv_call leads_uintToArith host uint with q heap changes ⟨result, second⟩
          rw [(number_changes (rs := [(r 2 - 4512#64, 4512)]) (by region) (by region)).trans
            (number_hash bytes)] at second
          have value := (number_changes changes (by region)).trans value
          have code' := code .checkProofOfWork
          rv_run code'
          rv_call leads_uintCompare host uint with q heap changes result
          rw [second, value] at result
          have code' := code .checkProofOfWork
          leave code'
          rw [compared (flag_zero.1 ‹_›) (by simpa using some) (flag_zero.1 ‹_›) h]
          simp only [order_le_iff, flag, decide_eq_true_eq]
      · leave code'
        exact (refused (.inr (.inr (.inl (by simpa using mt flag_zero.2 h))))).symm
    · leave code'
      exact (refused (.inr (.inl (by simpa using h)))).symm
  · leave code'
    exact (refused (.inl (by simpa using mt flag_zero.2 h))).symm

end BtcLean.Impl.ISA.RV64.Chain
