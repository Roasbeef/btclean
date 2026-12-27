import BtcLean.Impl.ISA.RV64.Chain.HeightTable
import BtcLean.Impl.ISA.X86.Chain.SequenceLoop

/-!
  # The relative lock times of a transaction in Core on x86-64

  Checked claims:
  * `leads_calculateSequenceLocks`: the function returns the two locks of
    `calculateSequenceLocks`.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.RV64.Chain
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide SequenceLoop

variable {p : Permissions} {lib : Library} {fs b : Word} {m : Memory} {r : Nat → Word} {f : Flags}
  {tx : Tx} {hs : List Nat} {e : Word × BlockHeader} {rest : Branch} {enforce : Bool}

set_option maxRecDepth 65536 in
/-- `CalculateSequenceLocks` for the transaction at RDI, the flags in ESI, the
heights of its coins at RDX and the block at RCX returns the locks. The upper
half of RAX is padding. -/
theorem leads_calculateSequenceLocks (host : Host p lib fs)
    (code : Linked p CoreConnectAMD64.image m) (index : Linked p CoreHeaderAMD64.image m)
    (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4392#64, 4392)) (top : Shown (reads p) 8 (r 4, 8))
    (object : TxAt (user p) (r 7) tx m)
    (flags : (r 6).setWidth 32 &&& 1#32 = if enforce then 1#32 else 0#32)
    (table : HeightTable (user p) (r 2) b hs m) (tableStack : Apart (r 4 - 4392#64, 4392) (r 2, 16))
    (heightsStack : Apart (r 4 - 4392#64, 4400) (b, 4 * hs.length))
    (same : hs.length = tx.body.inputs.val.length) (chain : BranchAt (user p) (e :: rest) m)
    (tip : r 1 = e.1) (some : rest ≠ []) (low : ∀ h ∈ hs, h ≤ rest.length)
    (small : rest.length + 2 ^ 16 ≤ 2 ^ 31) :
    Leads p lib ⟨coreAMD64CalculateSequenceLocksBase, r, f, m, fs⟩ (Told r f m fs b hs.length
      (calculateSequenceLocks enforce tx.body hs
        (ancestorMedianTimePast rest.length rest.headers))) := by
  obtain ⟨header, v, first, last, room, rows⟩ := object.inputs
  obtain ⟨object, -, -, -, version, -, -, -, -⟩ := object
  obtain ⟨shown, fixed⟩ := object.user
  have set : Setting p r m b v tx.body.inputs.val hs e rest :=
    ⟨link, stack, top, header, first, last, room, rows, table.header, table.first, tableStack,
      table.apart, table.own, heightsStack, same, chain, tip, some, low, small⟩
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  obtain ⟨tableShown, tableFirst, tableLast, tableRoom, own, apart, values⟩ := table
  replace tableShown : Shown (reads p) 8 (r 2, 16) := tableShown
  rw [← same] at last room
  have still : Frozen (user p) m m := .refl
  have code' := code .calculateSequenceLocks
  unfold calculateSequenceLocks
  generalize tx.body.inputs.val = xs at set
  clear chain rows
  have none : LockFits (-1, -1) := by constructor <;> decide
  have late : 18446744073709551615#64 = BitVec.ofInt 64 (-1) := by decide
  have high : 4294967295#64 = (BitVec.ofInt 32 (-1)).setWidth 64 := by decide
  x_run code' 320
  simp only [add_sub_cancel_word, quarter_count (show hs.length < 2 ^ 61 by omega),
    count_rows (k := 13) (i := 5675921253449092805) (n := hs.length) (by decide) (by omega),
    ↓reduceIte]
  x_run code' 320
  have low_version : tx.body.version.toBitVec.toNat = tx.body.version.toNat := rfl
  rw [low_version]
  clear low_version
  refine leads_branch (fun yes => ?_) fun no => ?_
  · have off : ¬(enforce && decide (2 ≤ tx.body.version.toNat)) = true := by
      rw [Bool.and_eq_true, decide_eq_true_eq]
      omega
    rw [ite_eq_right off]
    x_run code' 333
    refine finish host link stack top none ?_
    constructor <;> x_fact
  x_run code' 320
  rw [flags]
  refine leads_branch (fun yes => ?_) fun no => ?_
  · have off : ¬(enforce && decide (2 ≤ tx.body.version.toNat)) = true := by
      cases enforce with
      | false => exact Bool.false_ne_true
      | true => exact absurd yes (by decide)
    rw [ite_eq_right off]
    x_run code' 333
    refine finish host link stack top none ?_
    constructor <;> x_fact
  have on : (enforce && decide (2 ≤ tx.body.version.toNat)) = true := by
    cases enforce with
    | false => exact absurd rfl no
    | true =>
      rw [Bool.true_and, decide_eq_true_eq]
      omega
  rw [ite_eq_left on]
  x_run code' 333
  by_cases empty : hs.length = 0
  · refine leads_branch (fun _ => ?_) fun no => absurd ?_ no
    · rw [List.length_eq_zero_iff.mp empty, List.zip_nil_right, List.foldl_nil]
      refine finish host link stack top none ?_
      constructor <;> x_fact
    · rw [empty, Nat.mul_zero, BitVec.add_zero]
  · refine leads_branch (fun yes => absurd yes ?_) fun _ => ?_
    · obtain ⟨n, eq⟩ := Nat.exists_eq_succ_of_ne_zero empty
      rw [eq] at room ⊢
      exact some_rows (by decide) room
    x_run code' 261
    refine rounds (i := 0) host set (Nat.pos_of_ne_zero empty) none ?_ ?_
    · constructor
      · constructor <;> x_fact
      case heights =>
        exact values.keep (by omega) (r := (r 4 - 4392#64, 4392)) (by region) (by region)
      all_goals x_fact
    · x_fact

end BtcLean.Impl.ISA.X86.Chain
