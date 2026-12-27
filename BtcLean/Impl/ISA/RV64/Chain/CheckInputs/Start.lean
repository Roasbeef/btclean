import BtcLean.Impl.ISA.RV64.Chain.CheckInputs.Regs
import BtcLean.Impl.ISA.RV64.Chain.CheckInputs.Site
import BtcLean.Impl.ISA.RV64.Chain.Coins.HaveInputs
import BtcLean.Impl.ISA.RV64.Chain.NameRegs

/-!
# The first question of `CheckTxInputs`

Checked claims:

* `feeStart`: the function goes to the rejection `bad-txns-inputs-missingorspent` or
  to the loop over the inputs.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H}
  {r u : Nat → Word} {cell b : Word} {tx : Tx} {utxos : UtxoSet} {F F' : List (Word × Nat)}
  {i spent height : Nat} {m mid heap : Memory}

set_option maxRecDepth 65536 in
/-- The function asks whether the inputs have coins. -/
theorem feeStart (host : Host p lib cell m) (code : Linked p CoreConnectRV64.image m)
    (coins : Linked p CoreCoinsRV64.image m) (fetch : FetchesCoins V lib m)
    (site : FeeSite V r tx utxos height F m) :
    Leads p lib ⟨coreRV64CheckTxInputsBase, r, m⟩ fun t =>
      FeeAt V lib cell r utxos F m 512#64 (tx.body.inputs.val.length * V.cost)
        (fun _ _ heap => Flagged r 0#64 heap) t ∧ (tx.inputCoins? utxos).isSome = false ∨
      FeeAt V lib cell r utxos F m 100#64 (tx.body.inputs.val.length * V.cost)
        (fun u _ heap => Flagged r 1#64 heap ∧ u 25 = r 10) t ∧
        (tx.inputCoins? utxos).isSome = true := by
  have stack := site.stack
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := id host
  have code' := code .checkTxInputs
  rv_run code'
  refine leads_pause (known := fun mid => Changes [(r 2 - 784#64, 784)] m mid ∧
    FeeSaved p lib cell r mid ∧ FetchesCoins V lib mid) ⟨by region, ?_, fetch⟩ ?_
  · constructor <;> rv_fact
  rintro mid ⟨stores, saved, fetch⟩
  have part : Part (r 2 - 784#64, 784) (r 2 - 66384#64, 66384) := by region
  have still := changes_frozen (p := p) stores (by simpa using by region)
  have now := Watching.start (Q := (r 2 - 784#64, 784)) (S := (r 2 - 66384#64, 66384)) site.taken
    site.off site.view stores still part
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64CheckTxInputsBase + 94#64 := by subst regs'; rfl
  have w10 : w 10 = r 12 := by subst regs'; rv_fact
  have w11 : w 11 = r 10 := by subst regs'; rv_fact
  have w25 : w 25 = r 10 := by subst regs'; rv_fact
  have wregs : FeeRegs r w := by
    subst regs'
    constructor
    case kept => rv_keeps
    all_goals rv_fact
  clear regs' stores
  have w2 := wregs.u2
  have below : w 2 - 65600#64 = r 2 - 66384#64 := by rw [w2, BitVec.sub_sub]; rfl
  have low : Part (r 2 - 66384#64, 65600) (r 2 - 66384#64, 66384) := by region
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := id saved.host
  refine leads_handed (leads_haveInputs (tx := tx) (utxos := utxos) (F := F) saved.host saved.coins
    fetch ⟨by rw [w1]; decide, by rw [below]; region,
      by rw [below]; exact taken_part now.mine low,
      by rw [below]; exact fun f mem => (now.away f mem).mono_right low,
      by rw [w11]; exact site.object.frozen still, site.inverses.frozen still,
      by rw [w10]; exact now.view, site.count, w10 ▸ now.room site.room (by omega)⟩) keep ?_
  rintro q out q2 kept' - ⟨q10, step, F', grown, view⟩ same
  rw [w1]
  rw [below, w10] at step
  have copy : Copy mid out (r 2 - 784#64) (r 2 - 784#64) 784 :=
    now.copy step part (by simpa using by region)
  replace saved := saved.copied same copy
  replace now := (now.access step same grown (w10 ▸ view) (by simpa using low)).less
    (Nat.zero_add _).le
  have q25 : q 25 = r 10 := by rv_fact
  have regs : FeeRegs r q := by
    obtain ⟨w2, w8, w19, w23, kept⟩ := wregs
    constructor
    case kept => exact fun k mem => (kept' k (by revert k; decide)).trans (kept k mem)
    all_goals rv_fact
  clear w1 w2 w10 w11 w25 below step copy grown view kept' q2 still same wregs
  obtain ⟨u2, u8, u19, u23, kept⟩ := id regs
  have code' := saved.code .checkTxInputs
  obtain ⟨s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, sg, fee, host, code,
    coins⟩ := saved
  rv_run code' 100 512
  obtain ⟨v, eq⟩ : ∃ v, v = if (tx.inputCoins? utxos).isSome then 1#64 else 0#64 := ⟨_, rfl⟩
  rw [← eq] at host code coins ⊢
  refine leads_pause (known := fun mid => Changes [(r 2 - 776#64, 8)] out mid ∧
    FeeSaved p lib cell r mid ∧ Flagged r v mid) ⟨by region, ?_, ?_⟩ ?_
  · constructor
    case host => exact host
    case code => exact code
    case coins => exact coins
    all_goals rv_fact
  · unfold Flagged
    rv_fact
  rintro fin ⟨stores, saved, flag⟩
  have part : Part (r 2 - 776#64, 8) (r 2 - 66384#64, 66384) := by region
  have own : H.Owned out (r 2 - 776#64) 8 := taken_part now.mine part
  have still := changes_frozen (p := p) stores (by simpa using by region)
  replace now := (now.beside (Since.changes stores (by simpa using own)) still (by
    simpa using part)).less (Nat.add_zero _).le
  cases all : (tx.inputCoins? utxos).isSome with
  | false =>
    rw [all] at eq
    subst eq
    exact .done (.inl ⟨⟨rfl, regs, saved, F', flag, now⟩, rfl⟩)
  | true =>
    rw [all] at eq
    subst eq
    exact .done (.inr ⟨⟨rfl, regs, saved, F', ⟨flag, q25⟩, now⟩, rfl⟩)

end BtcLean.Impl.ISA.RV64.Chain
