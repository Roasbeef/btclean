import BtcLean.Impl.ISA.RV64.Chain.CheckInputs.Pay
import BtcLean.Impl.ISA.RV64.Chain.CheckInputs.Round
import BtcLean.Impl.ISA.RV64.Chain.CheckInputs.Rule
import BtcLean.Impl.ISA.RV64.Chain.CheckInputs.Start
import BtcLean.Impl.ISA.RV64.Chain.Coins.AccessProof

/-!
# Core's `Consensus::CheckTxInputs` on RV64

The function checks that a transaction spends coins that exist, that a spent coinbase is
100 blocks deep, that the amounts are in range and that the outputs do not have more
value than the inputs. The proof takes the contract of `FetchCoin` as a premise. It ends
in front of the code that builds the reason of a rejection.

Checked claims:

* `feeAll`: the loop ends with a rejection or with the amounts of all inputs.
* `leads_checkTxInputs`: the machine code accepts a transaction exactly when the Lean
  rule `Tx.InputsValid` holds.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H}
  {r u : Nat → Word} {cell b : Word} {tx : Tx} {utxos : UtxoSet} {F F' : List (Word × Nat)}
  {i spent height : Nat} {m mid heap : Memory}

/-- The loop ends with a rejection or with the amounts of all inputs. -/
theorem feeAll (access : AccessesCoins V lib m) (site : FeeSite V r tx utxos height F m)
    (all : (tx.inputCoins? utxos).isSome) (start : readLE m (r 10) 8 = b) {t : State} {k : Nat}
    (rest : i + k = tx.body.inputs.val.length) (lt : i < tx.body.inputs.val.length)
    (now : FeeLoop V lib cell r b tx utxos height F m i t) :
    Leads p lib t fun t => (∃ fault, FeeRefused V lib cell r tx utxos height F m fault t) ∨
      FeeSummed V lib cell r tx utxos height F m t := by
  induction k generalizing i t with
  | zero => omega
  | succ k ih =>
    refine (feeRound access site all lt start now).bind ?_
    rintro t (stop | done | ⟨more, now⟩)
    · exact .done (.inl stop)
    · exact .done (.inr done)
    · exact ih (by omega) more now

set_option maxRecDepth 65536 in
/-- `CheckTxInputs` accepts a transaction exactly when the Lean rule holds, and then it
returns the fee. Otherwise it goes to the code that builds the reason of the rejection. -/
theorem leads_checkTxInputs (host : Host p lib cell m) (code : Linked p CoreConnectRV64.image m)
    (coins : Linked p CoreCoinsRV64.image m) (fetch : FetchesCoins V lib m)
    (site : FeeSite V r tx utxos height F m) :
    Leads p lib ⟨coreRV64CheckTxInputsBase, r, m⟩ fun t =>
      (∃ fault, FeeRefused V lib cell r tx utxos height F m fault t) ∧
        ¬tx.InputsValid utxos height ∨
      FeePaid V r utxos F (2 * (tx.body.inputs.val.length * V.cost))
        (firstValue utxos tx tx.body.inputs.val.length - tx.valueOut) m t ∧
        tx.InputsValid utxos height := by
  have stopped {t : State} (h : ∃ fault, FeeRefused V lib cell r tx utxos height F m fault t) :
      (∃ fault, FeeRefused V lib cell r tx utxos height F m fault t) ∧
        ¬tx.InputsValid utxos height := by
    obtain ⟨fault, at_, fails⟩ := h
    exact ⟨⟨fault, at_, fails⟩, fee_invalid fails site.plain⟩
  have access : AccessesCoins V lib m := accessesCoins host coins fetch
  refine (feeStart host code coins fetch site).bind ?_
  rintro ⟨pc, u, heap⟩ (⟨⟨at_, regs, saved, F', flag, now⟩, none⟩ | ⟨⟨at_, regs, saved, F',
    ⟨flag, u25⟩, now⟩, all⟩)
  · exact .done (.inl (stopped ⟨.missing, ⟨at_, regs, saved, F', trivial, now.less (by
      omega)⟩, none⟩))
  dsimp only at at_ regs saved flag u25 now
  subst at_
  have count := site.count
  suffices summed : Leads p lib ⟨coreRV64CheckTxInputsBase + 100#64, u, heap⟩ fun t =>
      (∃ fault, FeeRefused V lib cell r tx utxos height F m fault t) ∨
        FeeSummed V lib cell r tx utxos height F m t by
    refine summed.bind ?_
    rintro t (stop | now)
    · exact .done (.inl (stopped stop))
    refine (feePay site now).mono ?_
    rintro t (stop | ⟨done, cover, low, mature⟩)
    · exact .inl (stopped stop)
    · exact .inr ⟨done, fee_valid all site.plain cover low mature⟩
  obtain ⟨⟨shown, fixed⟩, s, first, last, room, rows⟩ := (site.object.frozen now.same).inputs
  have begin_ := site.object.inputs.header.first now.same 8 (by decide)
  obtain ⟨⟨perInput, perInputFixed, inverse⟩, -, -⟩ := (site.inverses.frozen now.same).words
  obtain ⟨moneyShown, moneyFixed, moneyAt⟩ := (site.money.frozen now.same).read
  obtain ⟨u2, u8, u19, u23, kept⟩ := id regs
  have code' := saved.code .checkTxInputs
  rv_run code' 1196
  have none : FirstMature utxos tx height 0 := fun j no => absurd no (Nat.not_lt_zero j)
  have zero : firstValue utxos tx 0 = 0 := rfl
  have fine {x : Nat → Word} (same : Keeps [2, 3, 4, 8, 19, 23] x u) : FeeRegs r x := by
    constructor
    case kept => rv_keeps
    all_goals rv_fact
  by_cases empty : tx.body.inputs.val.length = 0
  · rw [ite_eq_left (by rw [empty]; exact (BitVec.add_zero _).symm)]
    refine .done (.inr ⟨rfl, fine (by dsimp only; rv_keeps), saved, F', ⟨flag, by rv_fact, ?_, ?_,
      ?_⟩, now.less (by omega)⟩)
    · rw [empty, zero]
      rv_fact
    · rw [empty, zero]
      exact Nat.zero_le _
    · rw [empty]
      exact none
  · rw [ite_eq_right fun eq => empty (by
      have := (BitVec.add_right_inj _).mp ((BitVec.add_zero _).trans eq)
      have := congrArg BitVec.toNat this
      rw [toNat_small (by omega), toNat_small (by omega)] at this
      omega)]
    rv_run code' 186
    refine feeAll access site all (begin_.symm.trans first) (i := 0) (Nat.zero_add _) (by omega)
      ⟨rfl, ⟨fine (by dsimp only; rv_keeps), by rv_fact, by rv_fact, by rv_fact, by rv_fact,
        by rv_fact, by rv_fact, by rv_fact, by rv_fact, ?_⟩, by rv_fact, by rv_fact, ?_, none,
        saved, flag, F', now.less (by omega)⟩
    · rw [zero]
      rv_fact
    · rw [zero]
      exact Nat.zero_le _

end BtcLean.Impl.ISA.RV64.Chain
