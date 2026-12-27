import BtcLean.Impl.ISA.RV64.Chain.Coins.UpdateCoins.Regs
import BtcLean.Impl.ISA.RV64.Chain.Coins.UpdateCoins.Scan
import BtcLean.Impl.ISA.RV64.Chain.LockValues

/-!
# The start of `UpdateCoins`

Checked claims:

* `updateStart`: the function stores its frame and tests for a coinbase. A coinbase spends
  no coins, so only its outputs are left to do.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H}
  {r u : Nat → Word} {cell a : Word} {tx : Tx} {coins : UtxoSet}
  {F : List (Word × Nat)} {height : Nat} {m heap out : Memory}

set_option maxRecDepth 65536 in
/-- The start of the function. -/
theorem updateStart (host : Host p lib cell m) (code : Linked p CoreCoinsRV64.image m)
    (cover : lib.Covers (heapLibrary H)) (add : AddsCoins V lib m)
    (site : UpdateSite V r tx coins height F m) :
    Leads p lib ⟨coreRV64UpdateCoinsBase, r, m⟩ fun t =>
      UpdateBack V r tx coins height F m t ∨ ¬tx.Coinbase ∧
        UpdateReady V lib cell (readLE m (r 10) 8) r tx coins F m t := by
  replace add : Unit → AddsCoins V lib m := fun _ => add
  have stack := site.stack
  obtain ⟨⟨shown, fixed⟩, start, first, last, room, rows⟩ := site.object.inputs
  obtain ⟨⟨perInput, perInputFixed, inverse⟩, -, -⟩ := site.inverses.words
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := id host
  have code' := code .updateCoins
  rw [first]
  rv_run code' 88 468
  refine leads_pause (known := fun mid => Changes [(r 2 - 144#64, 144)] m mid ∧
    UpdateSaved p lib cell r mid ∧ Rows p (InputAt p) 104 start tx.body.inputs.val mid ∧
    readLE mid 9417776#64 8 = 5675921253449092805#64)
      ⟨by region, ?_, rows, by rv_fact⟩ ?_
  · constructor <;> rv_fact
  rintro mid ⟨stores, saved, rows, inverse⟩
  have part : Part (r 2 - 144#64, 144) (r 2 - 65728#64, 65728) := by region
  have still := changes_frozen (p := p) stores (by simpa using by region)
  have now := ((HandingOver.start site.taken site.off site.view).beside (B := []) (Since.changes
      stores (by
    simpa using taken_part (site.taken _ (.head _)) part)) still (by
      simpa using .inl part) (by simp) (by simp))
  have header : Copy m mid (r 12) (r 12) 24 := changes_copy stores (by
    simpa using site.gap.mono part)
  have coinbase := coinbase_point_iff rows
  clear stores first last
  rw [add_sub_cancel_word]
  replace now := fun _ : Unit => now
  replace header := fun _ : Unit => header
  have code' := saved.code .updateCoins
  have many := site.many
  unfold largeLimit at many
  by_cases one : tx.body.inputs.val.length = 1
  · rw [ite_eq_left (by rw [one])]
    obtain ⟨shown', fixed'⟩ : Given p 8 (start, 104) := by
      have := rows.at (i := 0) (by omega)
      rw [Nat.mul_zero, BitVec.add_zero] at this
      exact this.record
    rv_run code' 506
    refine (leads_nullScan (b := start) (cur := 15) (fun i lt w same at_ => updateScan saved.code
      shown' i lt w (by rw [same 13 (by decide)]; rv_fact) at_) (by rv_fact)).bind ?_
    rintro ⟨pc, q, out⟩ ⟨rfl, same, ⟨⟨at_, q14⟩, j, lt, other⟩ | ⟨at_, zeros⟩⟩
    all_goals dsimp only at at_ same
    all_goals subst at_
    all_goals have q17 : q 17 = start := by rv_fact
    all_goals have regs : UpdateRegs (start + BitVec.ofNat 64 (104 * tx.body.inputs.val.length)) r q
      := ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩
    · exact .done (.inr ⟨fun yes => other ((coinbase.mp yes).2.1 j lt), rfl, regs, q17,
        by rw [one]; exact q14, saved, header (), now ()⟩)
    · obtain ⟨u2, u8, u9, u20, u27, kept⟩ := id regs
      obtain ⟨vout, number⟩ : ∃ v, readLE out (start + 32#64) 4 = v := ⟨_, rfl⟩
      have clip := clip_four out (start + 32#64)
      rw [number] at clip
      have mark := number_mark clip
      rv_run code' 88 530
      refine leads_branch (fun yes => ?_) fun no => ?_
      · have is := coinbase.mpr ⟨one, zeros, number.trans (mark.mp yes)⟩
        have undo : UndoMade p H (r 12) tx coins [] out :=
          .inl ⟨is, rfl, empty_copied (header ()) site.empty⟩
        refine Leads.mono (show Leads p lib _ (UpdateBack V r tx coins height F m) from ?_)
          fun _ => .inl
        refine updateEnd cover (add ()) site saved (now ()) (Nat.zero_le _) undo
          (applyCore_coinbase (site.none is)) (fun no => absurd is no) ?_ ?_ ?_ ?_
        · rv_fact
        · rv_fact
        · rv_fact
        · rv_keeps
      · refine .done (.inr ⟨fun yes => no (mark.mpr (number.symm.trans (coinbase.mp yes).2.2)), rfl,
          ?_, by rv_fact, by rw [one]; rv_fact, saved, header (), now ()⟩)
        constructor
        case kept => dsimp only; rv_keeps
        all_goals rv_fact
  · rw [ite_eq_right fun eq => one (by
      have := congrArg BitVec.toNat eq
      rw [toNat_small (by omega), toNat_small (by omega)] at this
      omega)]
    rv_run code' 88
    rw [toInt_small (by omega), ite_eq_right (by omega), count_rows (k := 13)
      (i := 5675921253449092805) (n := tx.body.inputs.val.length) (by decide) (by omega)]
    refine .done (.inr ⟨fun yes => one (coinbase.mp yes).1, rfl, ?_, by rv_fact, by rv_fact, saved,
      header (), now ()⟩)
    constructor
    case kept => dsimp only; rv_keeps
    all_goals rv_fact

end BtcLean.Impl.ISA.RV64.Chain
