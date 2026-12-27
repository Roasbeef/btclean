import BtcLean.Impl.ISA.RV64.Chain.CheckInputs.Next
import BtcLean.Impl.ISA.RV64.Chain.Coins.AccessCoin
import BtcLean.Impl.ISA.RV64.Chain.Coins.CoinWord
import BtcLean.Impl.ISA.RV64.Chain.NameRegs

/-!
# One input in `CheckTxInputs`

The function looks up the coin and tests the depth of a coinbase.

Checked claims:

* `feeRound`: the function rejects the transaction or goes on with the next input.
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
/-- One round of the loop. -/
theorem feeRound (access : AccessesCoins V lib m) (site : FeeSite V r tx utxos height F m)
    (all : (tx.inputCoins? utxos).isSome) (lt : i < tx.body.inputs.val.length)
    (start : readLE m (r 10) 8 = b) {t : State}
    (now : FeeLoop V lib cell r b tx utxos height F m i t) :
    Leads p lib t fun t => (∃ fault, FeeRefused V lib cell r tx utxos height F m fault t) ∨
      FeeSummed V lib cell r tx utxos height F m t ∨
      i + 1 < tx.body.inputs.val.length ∧
        FeeLoop V lib cell r b tx utxos height F m (i + 1) t := by
  obtain ⟨pc, u, heap⟩ := t
  obtain ⟨at_, loop, u11, u14, low, mature, saved, flag, F', now⟩ := now
  dsimp only at at_ loop u11 u14 saved flag now
  subst at_
  have stack := site.stack
  have count := site.count
  have rows : Rows p (InputAt p) 104 b tx.body.inputs.val heap := by
    obtain ⟨-, s, first, -, -, rows⟩ := (site.object.frozen now.same).inputs
    have begin_ := site.object.inputs.header.first now.same 8 (by decide)
    rwa [show s = b by rw [← first, begin_, start]] at rows
  have row := rows.at lt
  obtain ⟨⟨u2, u8, u19, u23, kept⟩, u25, u9, u18, u20, u21, u22, u24, u26, u27⟩ := id loop
  have code' := saved.code .checkTxInputs
  rv_run code'
  have fixed := row.record.fixed
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := id saved.host
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64CheckTxInputsBase + 202#64 := by subst regs'; rfl
  have w10 : w 10 = r 12 := by subst regs'; rv_fact
  have w11 : w 11 = b + BitVec.ofNat 64 (104 * i) := by
    subst regs'
    rv_fact
    rw [BitVec.mul_comm, ← BitVec.ofNat_mul]
  have wloop : FeeLoopRegs i (firstValue utxos tx i) r w := by
    subst regs'
    refine ⟨?_, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
      by rv_fact, by rv_fact, by rv_fact⟩
    constructor <;> rv_fact
  clear regs' u11 u14
  have w2 := wloop.regs.u2
  have below : w 2 - 65536#64 = r 2 - 66320#64 := by rw [w2, BitVec.sub_sub]; rfl
  have deep : Part (r 2 - 66320#64, 65536) (r 2 - 66384#64, 66384) := by region
  have part : Part (r 2 - 784#64, 784) (r 2 - 66384#64, 66384) := by region
  have most : (i + 1) * V.cost ≤ tx.body.inputs.val.length * V.cost := Nat.mul_le_mul_right _ lt
  rw [Nat.succ_mul] at most
  refine leads_access (o := tx.body.inputs.val[i].prevout) access now.same (now.site (n := 65536)
    (stack := by rw [below]; region) (part := by rw [below]; exact deep)
    (link := by rw [w1]; decide) (w10 := w10) (point := by rw [w11]; exact row.point)
    (fixed := by rw [w11]; exact fun x hit => fixed x (Part.head (by decide) x hit)) site.room
    (by omega)) keep ?_
  intro q out F'' q2 kept' still step grown view shown
  rw [w1]
  rw [below, w10] at step
  have copy : Copy heap out (r 2 - 784#64) (r 2 - 784#64) 784 :=
    now.copy step part (by simpa using by region)
  replace saved := saved.copied still copy
  replace flag : Flagged r 1#64 out := by
    unfold Flagged at flag ⊢
    rv_fact
  replace now := now.access step still grown (w10 ▸ view) (by simpa using deep)
  obtain ⟨a, q10⟩ : ∃ a, q 10 = a := ⟨_, rfl⟩
  rw [q10] at shown
  have loop : FeeLoopRegs i (firstValue utxos tx i) r q := by
    obtain ⟨⟨w2, w8, w19, w23, kept⟩, w25, w9, w18, w20, w21, w22, w24, w26, w27⟩ := wloop
    refine ⟨?_, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
      by rv_fact, by rv_fact, by rv_fact⟩
    constructor
    case kept => exact fun k mem => (kept' k (by revert k; decide)).trans (kept k mem)
    all_goals rv_fact
  clear kept' wloop w10 w11 w1 w2 q2 grown view step copy rows row still fixed
  obtain ⟨coin, found⟩ : ∃ coin, utxos.lookup tx.body.inputs.val[i].prevout = some coin :=
    each_found all site.plain lt
  rw [found] at shown
  have whole := shown
  obtain ⟨-, s, coinAt, -⟩ := shown
  have object := coinAt.object
  have value := coinAt.value
  have origin := coinAt.origin
  obtain ⟨⟨u2, u8, u19, u23, kept⟩, u25, u9, u18, u20, u21, u22, u24, u26, u27⟩ := id loop
  have code' := saved.code .checkTxInputs
  rv_run code'
  refine leads_branch (fun yes => absurd yes coinAt.unspent) fun _ => ?_
  rv_run code' 230
  rw [code_flag]
  replace now := now.less (k := tx.body.inputs.val.length * V.cost + (i + 1) * V.cost) (by
    rw [Nat.succ_mul]
    omega)
  have onward (x : Nat → Word) (x11 : x 11 = coin.output.value.toBitVec)
      (loop : FeeLoopRegs i (firstValue utxos tx i) r x) (ok : coin.Mature height) :=
    feeNext site lt start found loop x11 low (mature.next found ok) saved flag now
  by_cases mined : coin.provenance.coinbase = true
  · rw [ite_eq_left mined]
    refine leads_branch (fun no => absurd no (by decide)) fun _ => ?_
    rv_run code' 230
    rw [site.tall, code_height origin coinAt.high, depth_int site.high coinAt.high]
    by_cases ok : coin.provenance.height + Consensus.coinbaseMaturity ≤ height
    · rw [ite_eq_right (by
        rw [Consensus.coinbaseMaturity] at ok
        omega)]
      refine onward _ (by rv_fact) ?_ (fun _ => ok)
      refine ⟨?_, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
        by rv_fact, by rv_fact, by rv_fact⟩
      constructor
      case kept => rv_keeps
      all_goals rv_fact
    · rw [ite_eq_left (by
        rw [Consensus.coinbaseMaturity] at ok
        omega)]
      refine .done (.inl ⟨.immature, ⟨rfl, ?_, saved, F'', ⟨by rv_fact, coin, ?_⟩, now.less (by
        rw [Nat.succ_mul]
        omega)⟩, fun every => ok (every i lt lt coin found mined)⟩)
      swap
      · refine (congrArg (CoinShown p H F'' · (some coin) out) (?_ : _ = a)).mpr whole
        rv_fact
      constructor
      case kept => dsimp only; rv_keeps
      all_goals rv_fact
  · rw [ite_eq_right mined]
    refine leads_branch (fun _ => ?_) fun no => absurd rfl no
    refine onward _ (by rv_fact) ?_ (fun yes => absurd yes mined)
    refine ⟨?_, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
      by rv_fact, by rv_fact, by rv_fact⟩
    constructor <;> rv_fact

end BtcLean.Impl.ISA.RV64.Chain
