import BtcLean.Impl.ISA.RV64.Chain.Coins.HaveInputs.Saved
import BtcLean.Impl.ISA.RV64.Chain.Coins.HaveInputs.Scan
import BtcLean.Impl.ISA.RV64.Chain.Coins.HaveInputs.Site
import BtcLean.Impl.ISA.RV64.Chain.Coins.Watching
import BtcLean.Impl.ISA.RV64.Chain.LockValues
import BtcLean.Impl.ISA.RV64.Chain.RowWords

/-!
# The start and the end of `HaveInputs`

Checked claims:

* `haveStart`: the function returns true for a coinbase and for a transaction without
  inputs. Otherwise it goes over the inputs.
* `haveEnd`: the end of the function gives the answer to the caller.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H}
  {r u : Nat → Word} {cell b : Word} {tx : Tx} {utxos : UtxoSet} {F F' : List (Word × Nat)}
  {i spent : Nat} {m m₀ mid heap : Memory}

set_option maxRecDepth 65536 in
/-- The end of the function. -/
theorem haveEnd {all : Bool} {cost : Nat} (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 65600#64, 65600))
    (saved : HaveSaved p lib cell r heap)
    (now : Watching V (r 2 - 65600#64, 65600) (r 10) utxos F m spent F' heap)
    (few : spent ≤ cost) (u2 : u 2 = r 2 - 96#64) (u19 : u 19 = cell)
    (u10 : u 10 = if all then 1#64 else 0#64) (kept : Keeps [3, 4, 24, 25, 26, 27] u r) :
    Leads p lib ⟨coreRV64HaveInputsBase + 152#64, u, heap⟩ (HaveBack V r utxos F cost all m) := by
  have code' := saved.code .haveInputs
  obtain ⟨s1, s8, s9, s18, s19, s20, s21, s22, s23, sg, host, code⟩ := id saved
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := id host
  replace now := fun _ : Unit => now
  rv_run code'
  rv_run code'
  refine handed_back link rfl ?_ ?_
    (now ()).step.keeps ⟨?_, (now ()).step.less (fun _ => V.room_less) few, F',
    (now ()).grown, (now ()).view⟩
  · rv_fact
  · rv_keeps
  · rv_fact

/-- The function goes over the inputs. -/
def HaveReady (V : CoinView p H) (lib : Library) (cell : Word) (r : Nat → Word) (b : Word)
    (utxos : UtxoSet) (F : List (Word × Nat)) (m : Memory) : State → Prop :=
  Reached (coreRV64HaveInputsBase + 60#64) fun u heap => u 2 = r 2 - 96#64 ∧ u 12 = b ∧
    u 14 = 0#64 ∧ u 19 = cell ∧ u 21 = 0#64 ∧ u 22 = r 11 ∧ u 23 = r 10 ∧
    Keeps [3, 4, 24, 25, 26, 27] u r ∧ HaveSaved p lib cell r heap ∧
    Watching V (r 2 - 65600#64, 65600) (r 10) utxos F m 0 F heap

set_option maxRecDepth 65536 in
/-- The coinbase test at the start of the function. -/
theorem haveStart {cost : Nat} (host : Host p lib cell m) (code : Linked p CoreCoinsRV64.image m)
    (site : HaveSite V r tx utxos F m) :
    Leads p lib ⟨coreRV64HaveInputsBase, r, m⟩ fun t =>
      HaveBack V r utxos F cost true m t ∧ (tx.Coinbase ∨ tx.body.inputs.val.length = 0) ∨
        HaveReady V lib cell r (readLE m (r 11) 8) utxos F m t ∧ ¬tx.Coinbase ∧
          0 < tx.body.inputs.val.length := by
  obtain ⟨link, stack, taken, off, object, inverses, view, count, spare⟩ := site
  obtain ⟨⟨shown, fixed⟩, start, first, last, room, rows⟩ := object.inputs
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := id host
  have code' := code .haveInputs
  rw [first]
  rv_run code' 60 250
  refine leads_pause (known := fun mid => Changes [(r 2 - 96#64, 96)] m mid ∧
    HaveSaved p lib cell r mid ∧ Rows p (InputAt p) 104 start tx.body.inputs.val mid)
      ⟨by region, ?_, rows⟩ ?_
  · constructor <;> rv_fact
  rintro mid ⟨stores, saved, rows⟩
  have part : Part (r 2 - 96#64, 96) (r 2 - 65600#64, 65600) := by region
  have still := changes_frozen (p := p) stores (by simpa using by region)
  have now := Watching.start (Q := (r 2 - 96#64, 96)) (S := (r 2 - 65600#64, 65600)) taken off
    view stores still part
  rw [add_sub_cancel_word]
  have coinbase := coinbase_point_iff rows
  clear stores still view first last
  have finish (q : Nat → Word) (none : tx.Coinbase ∨ tx.body.inputs.val.length = 0)
      (q2 : q 2 = r 2 - 96#64) (q19 : q 19 = cell) (q10 : q 10 = 1#64)
      (kept : Keeps [3, 4, 24, 25, 26, 27] q r) :
      Leads p lib ⟨coreRV64HaveInputsBase + 152#64, q, mid⟩ fun t =>
        HaveBack V r utxos F cost true m t ∧ (tx.Coinbase ∨ tx.body.inputs.val.length = 0) ∨
          HaveReady V lib cell r start utxos F m t ∧ ¬tx.Coinbase ∧
            0 < tx.body.inputs.val.length :=
    (haveEnd (all := true) link stack saved now (Nat.zero_le _) q2 q19 q10 kept).mono fun _ done =>
      .inl ⟨done, none⟩
  replace now := fun _ : Unit => now
  have code' := saved.code .haveInputs
  by_cases one : tx.body.inputs.val.length = 1
  · rw [ite_eq_left (by rw [one])]
    obtain ⟨shown', fixed'⟩ : Given p 8 (start, 104) := by
      have := rows.at (i := 0) (by omega)
      rw [Nat.mul_zero, BitVec.add_zero] at this
      exact this.record
    rv_run code' 224
    refine (leads_nullScan (b := start) (cur := 15) (fun i lt w same at_ => haveScan saved.code
      shown' i lt w (by rw [same 13 (by decide)]; rv_fact) at_) (by rv_fact)).bind ?_
    rintro ⟨pc, q, out⟩ ⟨rfl, same, ⟨⟨at_, q21, q14⟩, j, lt, other⟩ | ⟨at_, zeros⟩⟩
    all_goals dsimp only at at_ same
    all_goals subst at_
    all_goals have q2 : q 2 = r 2 - 96#64 := by rv_fact
    all_goals have q12 : q 12 = start := by rv_fact
    all_goals have q19 : q 19 = cell := by rv_fact
    all_goals have q22 : q 22 = r 11 := by rv_fact
    all_goals have q23 : q 23 = r 10 := by rv_fact
    all_goals have kept : Keeps [3, 4, 24, 25, 26, 27] q r := by rv_keeps
    · exact .done (.inr ⟨⟨rfl, q2, q12, q14, q19, q21, q22, q23, kept, saved, now ()⟩,
        fun yes => other ((coinbase.mp yes).2.1 j lt), by omega⟩)
    · obtain ⟨vout, number⟩ : ∃ v, readLE out (start + 32#64) 4 = v := ⟨_, rfl⟩
      have clip := clip_four out (start + 32#64)
      rw [number] at clip
      have mark := number_mark clip
      rv_run code' 60 250
      refine leads_branch (fun yes => ?_) fun no => ?_
      · rv_run code' 152
        exact finish _ (.inl (coinbase.mpr ⟨one, zeros, number.trans (mark.mp yes)⟩)) (by rv_fact)
          (by rv_fact) (by rv_fact) (by rv_keeps)
      · exact .done (.inr ⟨⟨rfl, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
          by rv_fact, by rv_fact, by dsimp only; rv_keeps, saved, now ()⟩,
          fun yes => no (mark.mpr (number.symm.trans (coinbase.mp yes).2.2)), by omega⟩)
  · rw [ite_eq_right fun eq => one (by
      have := congrArg BitVec.toNat eq
      rw [toNat_small (by omega), toNat_small (by omega)] at this
      omega)]
    rv_run code' 60 250
    by_cases empty : tx.body.inputs.val.length = 0
    · rw [ite_eq_left (by rw [empty])]
      rv_run code' 152
      exact finish _ (.inr empty) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_keeps)
    · rw [ite_eq_right fun eq => empty (by
        have := congrArg BitVec.toNat eq
        rw [toNat_small (by omega), toNat_small (by omega)] at this
        omega)]
      rv_run code' 60
      exact .done (.inr ⟨⟨rfl, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
        by rv_fact, by rv_fact, by dsimp only; rv_keeps, saved, now ()⟩,
        fun yes => one (coinbase.mp yes).1, by omega⟩)

end BtcLean.Impl.ISA.RV64.Chain
