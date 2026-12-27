import BtcLean.Impl.ISA.RV64.Chain.HeightTable
import BtcLean.Impl.ISA.RV64.Chain.LengthWitness
import BtcLean.Impl.ISA.RV64.Chain.SequenceLoop

/-!
  # The relative lock times of a transaction in Core on RV64

  Checked claims:
  * `leads_calculateSequenceLocks`: the function returns the two locks of
    `calculateSequenceLocks`.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide SequenceLoop

variable {p : Permissions} {lib : Library} {cell b : Word} {m : Memory} {r : Nat → Word}
  {tx : Tx} {hs : List Nat} {e : Word × BlockHeader} {rest : Branch} {enforce : Bool}

private theorem version_low (x : UInt32) :
    (x.toBitVec.signExtend 64).toNat ≤ 1 ↔ x.toNat < 2 := by
  have small := x.toNat_lt
  rw [toNat_signed]
  change (if x.toNat < 2 ^ 31 then x.toNat else _) ≤ 1 ↔ _
  split_ifs <;> omega

set_option maxRecDepth 65536 in
/-- `CalculateSequenceLocks` for the transaction at A0, the flags in A1, the
heights of its coins at A2 and the block at A3 returns the locks. The upper
half of A0 is padding. -/
theorem leads_calculateSequenceLocks (host : Host p lib cell m)
    (code : Linked p CoreConnectRV64.image m) (index : Linked p CoreHeaderRV64.image m)
    (moves : lib.Covers (moveLibrary p)) (inverses : Inverses p m) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4480#64, 4480)) (object : TxAt p (r 10) tx m)
    (flags : r 11 &&& 1#64 = if enforce then 1#64 else 0#64)
    (table : HeightTable p (r 12) b hs m) (tableStack : Apart (r 2 - 4480#64, 4480) (r 12, 16))
    (heightsStack : Apart (r 2 - 4480#64, 4480) (b, 4 * hs.length))
    (same : hs.length = tx.body.inputs.val.length) (chain : BranchAt p (e :: rest) m)
    (tip : r 13 = e.1) (some : rest ≠ []) (low : ∀ h ∈ hs, h ≤ rest.length)
    (small : rest.length + 2 ^ 16 ≤ 2 ^ 31) :
    Leads p lib ⟨coreRV64CalculateSequenceLocksBase, r, m⟩ (Told r m b hs.length
      (calculateSequenceLocks enforce tx.body hs
        (ancestorMedianTimePast rest.length rest.headers))) := by
  obtain ⟨header, v, first, last, room, rows⟩ := object.inputs
  obtain ⟨⟨shown, fixed⟩, -, -, -, version, -, -, -, -⟩ := object
  obtain ⟨⟨thirteenShown, thirteenFixed, thirteen⟩, -, -⟩ := inverses.words
  have set : Setting p r m b v tx.body.inputs.val hs e rest :=
    ⟨link, stack, header, first, last, room, rows, table.header, table.first, tableStack,
      table.apart, table.own, heightsStack, same, chain, tip, some, low, small⟩
  have host' := host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := host'
  obtain ⟨tableShown, tableFirst, tableLast, tableRoom, own, apart, values⟩ := table
  rw [← same] at last room
  have still : Frozen p m m := .refl
  have code' := code .calculateSequenceLocks
  unfold calculateSequenceLocks
  generalize tx.body.inputs.val = xs at set
  clear chain rows
  have none : LockFits (-1, -1) := by constructor <;> decide
  have minus : 18446744073709551615#64 = BitVec.ofInt 64 (-1) := by decide
  rv_run code'
  simp only [add_sub_cancel_word, ↓reduceIte,
    quarter_count (show hs.length < 2 ^ 61 by omega),
    count_rows (k := 13) (i := 5675921253449092805) (n := hs.length) (by decide) (by omega)]
  rv_run code' 274
  refine leads_branch (fun yes => ?_) fun no => ?_
  · have off : ¬(enforce && decide (2 ≤ tx.body.version.toNat)) = true := by
      have := (version_low _).mp yes
      rw [Bool.and_eq_true, decide_eq_true_eq]
      omega
    rw [ite_eq_right off]
    rv_run code' 278
    refine finish (cell := cell) link stack none ?_
    constructor <;> rv_fact
    all_goals exact minus
  have new := mt (version_low _).mpr no
  rv_run code' 274
  refine leads_branch (fun yes => ?_) fun no => ?_
  · have off : ¬(enforce && decide (2 ≤ tx.body.version.toNat)) = true := by
      cases enforce with
      | false => exact Bool.false_ne_true
      | true => exact absurd (flags.symm.trans yes) (by decide)
    rw [ite_eq_right off]
    rv_run code' 278
    refine finish (cell := cell) link stack none ?_
    constructor <;> rv_fact
    all_goals exact minus
  have on : (enforce && decide (2 ≤ tx.body.version.toNat)) = true := by
    cases enforce with
    | false => exact absurd flags no
    | true =>
      rw [Bool.true_and, decide_eq_true_eq]
      omega
  rw [ite_eq_left on]
  rv_run code'
  by_cases empty : hs.length = 0
  · refine leads_branch (fun _ => ?_) fun no => absurd ?_ no
    · rw [List.length_eq_zero_iff.mp empty, List.zip_nil_right, List.foldl_nil]
      rv_run code' 278
      refine finish (cell := cell) link stack none ?_
      constructor <;> rv_fact
      all_goals exact minus
    · rw [empty, Nat.mul_zero, BitVec.add_zero]
  · refine leads_branch (fun yes => absurd yes ?_) fun _ => ?_
    · obtain ⟨n, eq⟩ := Nat.exists_eq_succ_of_ne_zero empty
      rw [eq] at room ⊢
      exact some_rows (by decide) room
    rv_run code' 222
    refine rounds (cell := cell) (i := 0) moves set (Nat.pos_of_ne_zero empty) none ?_ ?_
    · constructor
      · constructor <;> rv_fact
        all_goals exact minus
      case heights =>
        exact values.keep (by omega) (r := (r 2 - 4480#64, 4480)) (by region) heightsStack
      all_goals rv_fact
    · rv_fact

end BtcLean.Impl.ISA.RV64.Chain
