import BtcLean.Impl.ISA.RV64.Chain.LegacySigOps
import BtcLean.Impl.ISA.RV64.Chain.SigOpCost.TotalRegs
import BtcLean.Impl.ISA.RV64.Chain.SigOpCost.TotalScan

/-!
# The start of `GetTransactionSigOpCost`

Checked claims:

* `four_counts`: two shifts give four times a count of 32 bits.
* `one_record`: the test of the function for one input.
* `totalStart`: the function returns four times the legacy count of a coinbase. For
  another transaction it goes on.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.Count (sx)
open CoreSpend (Data heapLibrary)
open BtcLean.Script
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H}
  {r u : Nat → Word} {cell b : Word} {tx : Tx} {utxos : UtxoSet} {coins : List Coin}
  {F F' : List (Word × Nat)} {i n spent cost : Nat} {m heap : Memory} {flags : Flags}

/-- Two shifts clear the upper half. -/
private theorem four_word (x : Word) : BitVec.signExtend 64 (BitVec.setWidth 32 x <<< 2) <<< 32 >>>
    32 = BitVec.setWidth 64 (BitVec.setWidth 32 (x * 4#64)) := by
  bv_decide

/-- Four times a count with 32 bits. -/
theorem four_counts (small : 4 * n < 2 ^ 32) :
    BitVec.signExtend 64 (BitVec.setWidth 32 (word n) <<< 2) <<< 32 >>> 32 =
      BitVec.ofNat 64 (4 * n) := by
  rw [four_word, word, ← BitVec.ofNat_mul, Nat.mul_comm n 4]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- A difference of 104 bytes. -/
private theorem one_step (b x : Word) :
    b + (x + 18446744073709551512#64) = b ↔ x = 104#64 := by
  constructor <;> intro eq <;> bv_decide

/-- The end of the records is one record after their start when there is one record. -/
theorem one_record (small : n < 2 ^ 31) :
    b + (BitVec.ofNat 64 (104 * n) + 18446744073709551512#64) = b ↔ n = 1 := by
  rw [one_step]
  constructor
  · intro eq
    have := congrArg BitVec.toNat eq
    rw [toNat_small (by omega), toNat_small (by omega)] at this
    omega
  · rintro rfl
    rfl

set_option maxRecDepth 65536 in
/-- The legacy count and the coinbase test at the start of the function. -/
theorem totalStart (host : Host p lib cell m) (code : Linked p CoreConnectRV64.image m)
    (callees : Linked p CoreBlockRV64.image m)
    (total : TotalSite V lib r flags tx utxos coins F m) :
    Leads p lib ⟨coreRV64GetTransactionSigOpCostBase, r, m⟩ fun t =>
      TotalBack V r utxos F cost (4 * tx.legacySigOpCount) m t ∧ tx.Coinbase ∨
        TotalAt V lib cell r (readLE m (r 10) 8) tx utxos F m 74#64 (4 * tx.legacySigOpCount) 0 t ∧
          ¬tx.Coinbase := by
  obtain ⟨link, stack, taken, off, object, inverses, view, found, count, small⟩ := total.site
  have legacy := total.legacy
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := id host
  have code' := code .getTransactionSigOpCost
  rv_run code'
  refine leads_pause (known := fun mid => Changes [(r 2 - 112#64, 112)] m mid ∧
    InputSaved p lib cell r mid) ⟨by region, ?_⟩ ?_
  · constructor <;> rv_fact
  rintro mid ⟨stores, saved⟩
  have part : Part (r 2 - 112#64, 112) (r 2 - 65760#64, 65760) := by region
  have still := changes_frozen (p := p) stores (by simpa using by region)
  have step := Since.changes (H := H) stores (by simpa using taken_part taken part)
  have clear : ∀ q ∈ [] ++ [(r 2 - 112#64, 112)], ∀ f ∈ F, Apart q f := by
    simpa using fun a n mem => ((off (a, n) mem).mono_right part).symm
  have now : Viewing V lib cell r (r 2 - 65760#64, 65760) (r 11) utxos F m 0 F mid := {
    frame := by region
    taken := taken
    off := off
    saved := saved
    step := (step.parts (T := [(r 2 - 65760#64, 65760)]) (by simpa using part)).beside
      (V.room_after view step still (by simp) clear)
    same := still
    grown := .refl
    view := V.after view step still (by simp) clear }
  clear stores step view clear
  replace object := total.site.object.frozen still
  have code'' := now.saved.code
  rv_call (leads_legacySigOpCount (tx := tx) now.saved.host now.saved.callees) with q out changes
    result
  have part₁ : Part (r 2 + 18446744073709551504#64 - 304#64, 304) (r 2 - 65760#64, 65760) := by
    region
  have still' := changes_frozen (p := p) changes (by simpa using by region)
  have step := Since.changes (H := H) changes (by simpa using taken_part now.mine part₁)
  replace now := now.beside step still' (by simpa using ⟨part₁, by region⟩)
  clear changes step still still' object code''
  obtain ⟨⟨shown, fixed⟩, start, first, last, room, rows⟩ :=
    (total.site.object.frozen now.same).inputs
  have begin_ := total.site.object.inputs.header.first now.same 8 (by decide)
  have coinbase := coinbase_point_iff rows
  rw [← begin_, first]
  have finish (w : Nat → Word)
      (w8 : w 8 = BitVec.signExtend 64 (BitVec.setWidth 32 (word tx.legacySigOpCount) <<< 2) <<<
        32 >>> 32)
      (same : Keeps [2, 3, 4, 9, 18, 22, 25, 26, 27] w q) :
      TotalRegs cell (4 * tx.legacySigOpCount) r w := by
    have kept : Keeps [3, 4, 26, 27] q r := by rv_keeps
    constructor
    case u8 => rw [w8, four_counts legacy]
    case kept => exact fun k mem => (same k (by revert k; decide)).trans (kept k mem)
    all_goals rw [same _ (by decide)]
    all_goals rv_fact
  have code' := now.saved.code .getTransactionSigOpCost
  rv_run code' 74
  rw [ite_congr (propext (one_record count)) (fun _ => rfl) fun _ => rfl]
  have known : Shown p.readable 8 (start, 104) → True := fun _ => trivial
  by_cases one : tx.body.inputs.val.length = 1
  · rw [ite_eq_left one]
    obtain ⟨shown', fixed'⟩ : Given p 8 (start, 104) := by
      have := rows.at (i := 0) (by omega)
      rw [Nat.mul_zero, BitVec.add_zero] at this
      exact this.record
    rv_run code' 284
    refine (leads_nullScan (b := start) (cur := 15) (fun i lt w same at_ => totalScan now.saved.code
      shown' i lt w (by rw [same 13 (by decide)]; rv_fact) at_) (by rv_fact)).bind ?_
    rintro ⟨pc, w, out'⟩ ⟨rfl, same, ⟨at_, j, lt, other⟩ | ⟨at_, zeros⟩⟩
    all_goals dsimp only at at_ same
    all_goals subst at_
    all_goals have w8 : w 8 = BitVec.signExtend 64 (BitVec.setWidth 32
      (word tx.legacySigOpCount) <<< 2) <<< 32 >>> 32 := (same 8 (by decide)).trans (by rv_fact)
    all_goals have w11 : w 11 = start := (same 11 (by decide)).trans (by rv_fact)
    all_goals have w12 : w 12 = start + BitVec.ofNat 64 (104 * tx.body.inputs.val.length) :=
      (same 12 (by decide)).trans (by rv_fact)
    all_goals have kept : Keeps [2, 3, 4, 9, 18, 22, 25, 26, 27] w q := by rv_keeps
    · refine .done (.inr ⟨⟨rfl, finish _ w8 kept, w11, w12, F, now⟩,
        fun yes => other ((coinbase.mp yes).2.1 j lt)⟩)
    · obtain ⟨vout, number⟩ : ∃ v, readLE out' (start + 32#64) 4 = v := ⟨_, rfl⟩
      have clip := clip_four out' (start + 32#64)
      rw [number] at clip
      have mark := number_mark clip
      have regs := finish _ w8 kept
      rv_run code' 74 184
      refine leads_branch (fun yes => ?_) fun no => ?_
      · rv_run code' 184
        exact (totalEnd link stack now (Nat.zero_le _) (finish _ (by rv_fact) (by rv_keeps))).mono
          fun _ done => .inl ⟨done, coinbase.mpr ⟨one, zeros, number.trans (mark.mp yes)⟩⟩
      · exact .done (.inr ⟨⟨rfl, finish _ (by rv_fact) (by dsimp only; rv_keeps), by rv_fact,
          by rv_fact, F, now⟩,
          fun yes => no (mark.mpr (number.symm.trans (coinbase.mp yes).2.2))⟩)
  · rw [ite_eq_right one]
    refine .done (.inr ⟨⟨rfl, finish _ (by rv_fact) (by dsimp only; rv_keeps), by rv_fact, by
      rv_fact, F, now⟩, fun yes => one (coinbase.mp yes).1⟩)

end BtcLean.Impl.ISA.RV64.Chain
