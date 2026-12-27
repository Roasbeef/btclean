import BtcLean.Impl.ISA.RV64.Chain.CheckInputs.Rule
import BtcLean.Impl.ISA.X86.Chain.CheckInputs.Pay
import BtcLean.Impl.ISA.X86.Chain.CheckInputs.Round
import BtcLean.Impl.ISA.X86.Chain.CheckInputs.Start
import BtcLean.Impl.ISA.X86.Chain.Coins.AccessProof

/-!
# Core's `Consensus::CheckTxInputs` on x86-64

The function finds the coins of a transaction and adds their amounts. It rejects a missing
coin, an early spend of a coinbase, amounts out of range and outputs with more value than
the inputs. The proof takes the contract of `FetchCoin` as a premise. It ends in front of
the code that builds the texts of a rejection.

Checked claims:

* `leads_checkTxInputs`: the function accepts the transaction exactly when the Lean rule holds, and
  then it returns the fee.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (FirstMature Since changes_frozen fee_invalid fee_valid
  firstValue taken_part)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {V : CoinView p H} {fs b : Word}
  {r : Nat → Word} {f : Flags} {tx : Tx} {utxos : UtxoSet} {F : List (Word × Nat)}
  {i height : Nat} {m : Memory}

/-- The loop ends with a rejection or with the amounts of all inputs. -/
theorem feeAll (host : Host p lib fs) (access : AccessesCoins V lib fs m)
    (site : FeeSite V r tx utxos height F m) (all : (tx.inputCoins? utxos).isSome)
    (start : readLE m (r 7) 8 = b) {t : State} {k : Nat}
    (rest : i + k = tx.body.inputs.val.length) (lt : i < tx.body.inputs.val.length)
    (now : FeeLoop V fs r b tx utxos height F m i t) :
    Leads p lib t fun t => (∃ fault, FeeRefused V fs r tx utxos height F m fault t) ∨
      FeeSummed V fs r tx utxos height F m t := by
  induction k generalizing i t with
  | zero => omega
  | succ k ih =>
    refine (feeRound host access site all lt start now).bind ?_
    rintro t (stop | done | ⟨more, now⟩)
    · exact .done (.inl stop)
    · exact .done (.inr done)
    · exact ih (by omega) more now

set_option maxRecDepth 65536 in
/-- `CheckTxInputs` accepts a transaction exactly when the Lean rule holds, and then it returns
the fee. Otherwise it goes to the code that builds the reason of the rejection. -/
theorem leads_checkTxInputs (host : Host p lib fs) (code : Linked p CoreConnectAMD64.image m)
    (coins : Linked p CoreCoinsAMD64.image m) (fetch : FetchesCoins V lib fs m)
    (site : FeeSite V r tx utxos height F m) :
    Leads p lib ⟨coreAMD64CheckTxInputsBase, r, f, m, fs⟩ fun t =>
      (∃ fault, FeeRefused V fs r tx utxos height F m fault t) ∧ ¬tx.InputsValid utxos height ∨
      FeePaid V r f fs utxos F (2 * (tx.body.inputs.val.length * V.cost))
        (firstValue utxos tx tx.body.inputs.val.length - tx.valueOut) m t ∧
        tx.InputsValid utxos height := by
  have stopped {t : State} (h : ∃ fault, FeeRefused V fs r tx utxos height F m fault t) :
      (∃ fault, FeeRefused V fs r tx utxos height F m fault t) ∧
        ¬tx.InputsValid utxos height := by
    obtain ⟨fault, at_, fails⟩ := h
    exact ⟨⟨fault, at_, fails⟩, fee_invalid fails site.plain⟩
  have access : AccessesCoins V lib fs m := accessesCoins host coins fetch
  refine (feeStart host code coins fetch site).bind ?_
  rintro ⟨_, u, g, heap, seg⟩ (⟨⟨at_, tls, regs, saved, F', u3, now⟩, none⟩ |
    ⟨⟨at_, tls, regs, saved, F', ⟨⟨u3, u14, tall⟩, u0⟩, now⟩, all⟩)
  · exact .done (.inl (stopped ⟨.missing, ⟨at_, tls, regs, saved, F', u3, now.less (by
      omega)⟩, none⟩))
  dsimp only at at_ tls regs saved u3 u14 tall u0 now
  subst at_
  obtain rfl := tls.symm
  have count := site.count
  suffices summed : Leads p lib ⟨coreAMD64CheckTxInputsBase + 77#64, u, g, heap, fs⟩ fun t =>
      (∃ fault, FeeRefused V fs r tx utxos height F m fault t) ∨
        FeeSummed V fs r tx utxos height F m t by
    refine summed.bind ?_
    rintro t (stop | now)
    · exact .done (.inl (stopped stop))
    refine (feePay (f := f) host site now).mono ?_
    rintro t (stop | ⟨done, cover, low, mature⟩)
    · exact .inl (stopped stop)
    · exact .inr ⟨done, fee_valid all site.plain cover low mature⟩
  have stack := site.stack
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  obtain ⟨shown, fixed⟩ := site.object.inputs.header.user
  obtain ⟨-, s, first, last, room, -⟩ := (site.object.frozen now.same).inputs
  have begin_ := site.object.inputs.header.first now.same 8 (by decide)
  have ⟨u4, u12, df⟩ := regs
  have none : FirstMature utxos tx height 0 := fun j no => absurd no (Nat.not_lt_zero j)
  have zero : firstValue utxos tx 0 = 0 := rfl
  replace now := fun _ : Unit => now
  have code' := saved.code .checkTxInputs
  x_run code' 1740
  by_cases empty : tx.body.inputs.val.length = 0
  · rw [ite_eq_left (by rw [empty]; exact (BitVec.add_zero _).symm)]
    refine .done (.inr ⟨rfl, rfl, ⟨by x_fact, by x_fact, by x_fact⟩, saved, F', ⟨by x_fact,
      by x_fact, by x_fact, ?_, ?_, ?_⟩, (now ()).less (by omega)⟩)
    · rw [empty, zero]
      x_fact
    · rw [empty, zero]
      exact Nat.zero_le _
    · rw [empty]
      exact none
  · rw [ite_eq_right fun eq => empty (by
      have := (BitVec.add_right_inj _).mp ((BitVec.add_zero _).trans eq)
      have := congrArg BitVec.toNat this
      rw [toNat_small (by omega), toNat_small (by omega)] at this
      omega)]
    have ⟨back, s15, s14, s13, s12, s5, s3, sg, fee, code, coins⟩ := saved
    x_run code' 185
    refine leads_pause (known := fun fin => Changes [(r 4 - 760#64, 40)] heap fin ∧
      FeeSaved p fs r m fin ∧ FeeLocal r fin) ⟨by region, ?_, by x_fact, ?_⟩ ?_
    · constructor <;> x_fact
    · x_fact
      rfl
    rintro fin ⟨stores, saved, data⟩
    have part : Part (r 4 - 760#64, 40) (r 4 - 66344#64, 66344) := by region
    have still := changes_frozen (p := user p) stores (by simpa using by region)
    replace now := ((now ()).beside (Since.changes (H := H) stores
      (by simpa using taken_part (now ()).mine part)) still (by simpa using part)).less
        (Nat.add_zero _).le
    have high := site.high
    refine feeAll host access site all (begin_.symm.trans first) (i := 0) (Nat.zero_add _)
      (by omega) ⟨rfl, rfl, ⟨⟨by x_fact, by x_fact, by x_fact⟩, by x_fact, by x_fact, ?_, by x_fact,
        ?_⟩, by x_fact, by x_fact, ?_, none, saved, data, F', now.less (by omega)⟩
    · x_fact
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    · rw [zero]
      x_fact
    · rw [zero]
      exact Nat.zero_le _

end BtcLean.Impl.ISA.X86.Chain
