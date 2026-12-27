import BtcLean.Impl.ISA.RV64.Chain.CheckInputs.Fault
import BtcLean.Impl.ISA.RV64.Chain.CheckInputs.Loop
import BtcLean.Impl.ISA.RV64.Chain.CheckInputs.Site

/-!
# The fee in `CheckTxInputs`

Checked claims:

* `feePay`: after the loop the function rejects outputs with too much value, or it
  stores the fee and returns true.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H}
  {r u : Nat → Word} {cell b : Word} {tx : Tx} {utxos : UtxoSet} {F F' : List (Word × Nat)}
  {i spent height : Nat} {m mid heap : Memory}

/-- What the function returns for a good transaction: true and the fee. -/
def FeePaid (V : CoinView p H) (r : Nat → Word) (utxos : UtxoSet) (F : List (Word × Nat))
    (cost fee : Nat) (m : Memory) : State → Prop :=
  Handed H ⟨coreRV64CheckTxInputsBase, r, m⟩ (F ++ [(r 2 - 66384#64, 66384), (r 14, 8)])
    fun q heap => q 10 = 1#64 ∧ readLE heap (r 14) 8 = BitVec.ofNat 64 fee ∧
      Through H (V.room (r 12)) F [(r 2 - 66384#64, 66384), (r 14, 8)] cost m heap ∧
      ∃ F', Spread H m F F' ∧ V.holds (r 12) utxos F' heap

set_option maxRecDepth 65536 in
/-- The function compares the amounts of the inputs and the outputs and stores the fee. -/
theorem feePay (site : FeeSite V r tx utxos height F m) {t : State}
    (now : FeeSummed V lib cell r tx utxos height F m t) :
    Leads p lib t fun t =>
      (∃ fault, FeeRefused V lib cell r tx utxos height F m fault t) ∨
      FeePaid V r utxos F (2 * (tx.body.inputs.val.length * V.cost))
        (firstValue utxos tx tx.body.inputs.val.length - tx.valueOut) m t ∧
        tx.valueOut ≤ firstValue utxos tx tx.body.inputs.val.length ∧
        firstValue utxos tx tx.body.inputs.val.length ≤ Consensus.maxMoney ∧
        FirstMature utxos tx height tx.body.inputs.val.length := by
  obtain ⟨pc, u, heap⟩ := t
  obtain ⟨at_, regs, saved, F', ⟨flag, u25, u27, low, mature⟩, now⟩ := now
  dsimp only at at_ regs saved flag u25 u27 now
  subst at_
  have max : Consensus.maxMoney = 2100000000000000 := by decide
  have stack := site.stack
  have outputs := site.outputs
  obtain ⟨u2, u8, u19, u23, kept⟩ := id regs
  have code' := saved.code .checkTxInputs
  rv_run code'
  have object := site.object.frozen now.same
  have money := site.money.frozen now.same
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := id saved.host
  rv_call (leads_valueOut (tx := tx) saved.host saved.code money) with q out changes result
  have part : Part (r 2 - 784#64 - 128#64, 128) (r 2 - 66384#64, 66384) := by region
  have own : H.Owned heap (r 2 - 784#64 - 128#64) 128 := taken_part now.mine part
  have still := changes_frozen (p := p) changes (by simpa using by region)
  have step := Since.changes (H := H) changes (by simpa using own)
  have frame : Part (r 2 - 784#64, 784) (r 2 - 66384#64, 66384) := by region
  have copy : Copy heap out (r 2 - 784#64) (r 2 - 784#64) 784 :=
    now.copy step.plain frame (by simpa using by region)
  replace saved := saved.copied still copy
  replace flag : Flagged r 1#64 out := by
    unfold Flagged at flag ⊢
    rv_fact
  replace now := (now.beside step still (by simpa using part)).less (Nat.add_zero _).le
  have q27 : q 27 = BitVec.ofNat 64 (firstValue utxos tx tx.body.inputs.val.length) := by rv_fact
  replace regs : FeeRegs r q := by
    constructor
    case kept => rv_keeps
    all_goals rv_fact
  clear changes step copy still own part object
  obtain ⟨u2, u8, u19, u23, kept⟩ := id regs
  have money := site.money.frozen now.same
  obtain ⟨moneyShown, moneyFixed, moneyAt⟩ := money.read
  have code' := saved.code .checkTxInputs
  rv_run code'
  rw [toInt_small (by omega), toInt_small (by omega)]
  by_cases under : firstValue utxos tx tx.body.inputs.val.length < tx.valueOut
  · rw [ite_eq_left (by omega)]
    refine .done (.inl ⟨.below, ⟨rfl, ?_, saved, F', trivial, now⟩, under⟩)
    constructor
    case kept => dsimp only; rv_keeps
    all_goals rv_fact
  · rw [ite_eq_right (by omega)]
    obtain ⟨fee, total⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.mp under)
    have less : BitVec.ofNat 64 (firstValue utxos tx tx.body.inputs.val.length) -
        BitVec.ofNat 64 tx.valueOut = BitVec.ofNat 64 fee := by
      rw [total, BitVec.ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel]
    rv_run code'
    rw [less, toInt_small (by omega), toInt_small (by omega), ite_eq_right (by omega)]
    have place := site.fee
    have gap : Apart (r 2 - 784#64, 784) (r 14, 8) := site.feeGap.mono frame
    obtain ⟨s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, sg, feeAt, host, code,
      coins⟩ := id saved
    obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := id host
    unfold Flagged at flag
    have mine : H.Owned out (r 14) 8 := now.step.owned site.feeTaken site.feeOff
    have away : ∀ f ∈ F', Apart f (r 14, 8) :=
      now.grown.apart (a := r 14) (n := 8) site.feeTaken site.feeOff
    replace now := fun _ : Unit => now
    rv_run code'
    refine leads_pause (known := fun fin => Changes [(r 14, 8)] out fin ∧
      FeeSaved p lib cell r fin ∧ readLE fin (r 2 - 776#64) 8 = 1#64 ∧
      readLE fin (r 14) 8 = BitVec.ofNat 64 fee) ⟨by region, ?_, by rv_fact, by rv_fact⟩ ?_
    · constructor
      case host => exact host
      case code => exact code
      case coins => exact coins
      all_goals rv_fact
    rintro fin ⟨stores, saved, flag, paid⟩
    have still := changes_frozen (p := p) stores (by simpa using by region)
    have step := Since.changes (H := H) stores (by simpa using mine)
    have clear : ∀ q ∈ [] ++ [(r 14, 8)], ∀ f ∈ F', Apart q f := by
      simpa using fun a n mem => (away (a, n) mem).symm
    have all : Through H (V.room (r 12)) F [(r 2 - 66384#64, 66384), (r 14, 8)]
        (2 * (tx.body.inputs.val.length * V.cost)) m fin :=
      ((now ()).step.parts (T := [(r 2 - 66384#64, 66384), (r 14, 8)]) (by
        simpa using .inl .refl)).join (d := 0) (step.beside
          (V.room_after (now ()).view step still (by simp) clear)) (now ()).grown
          fun q mem => .inl ⟨q, by simp [List.mem_singleton.mp mem], .refl⟩
    have view := V.after (now ()).view step still (by simp) clear
    have grown := (now ()).grown
    clear stores still step now clear
    replace all := fun _ : Unit => all
    replace view := fun _ : Unit => view
    obtain ⟨s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, sg, feeAt, host, code,
      coins⟩ := saved
    obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := id host
    have code' := code .checkTxInputs
    rv_run code'
    rw [total, Nat.add_sub_cancel_left]
    refine (handed_back (H := H) (pc := coreRV64CheckTxInputsBase) (m := m)
      (rs := F ++ [(r 2 - 66384#64, 66384), (r 14, 8)])
      (out := fun q heap => q 10 = 1#64 ∧ readLE heap (r 14) 8 = BitVec.ofNat 64 fee ∧
        Through H (V.room (r 12)) F [(r 2 - 66384#64, 66384), (r 14, 8)]
          (2 * (tx.body.inputs.val.length * V.cost)) m heap ∧
        ∃ F', Spread H m F F' ∧ V.holds (r 12) utxos F' heap)
      site.link rfl ?_ ?_ (all ()).keeps ⟨?_, paid, all (), F', grown, view ()⟩).mono fun _ done =>
        .inr ⟨done, Nat.le_add_right _ _, total ▸ low, mature⟩
    · rv_fact
    · rv_keeps
    · rv_fact

end BtcLean.Impl.ISA.RV64.Chain
