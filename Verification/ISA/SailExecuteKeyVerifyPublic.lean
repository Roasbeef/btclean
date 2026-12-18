import SailExecuteKeyVerifyMemory
import BtcLean.Impl.ISA.Spend.KeyHashReject

/-!
  # The public RV64 mismatch and independent Script decision

  Read the actual returned interface. A mismatch supplies its own
  error, independent of the signature bytes and checker result.

  Checked claims:
  * Every paired rejection returns the full typed error.
  * The public nil test agrees with Script under clear flags while
    preserving both stack items and the selected transaction.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness (old Segment)
open Spend (PushSequence ErrorAt)
open EngineWitness.KeyHash (verifierMemory verifierInstalled EqualRejected)
open Tokenizer (stringBytes)

set_option maxRecDepth 65536

variable {i : Nat} {h : List UInt8} {signature key : Script.Token} {tx : Tx} {input : TxIn}
  {coins : List Coin} {coin : Coin} {m : Memory} {result final : State} {verdict : Bool}

/-- The observed public error includes the saved return link,
stack and thread registers, interface words, typed error 21 and
its script message. The nil test supplies the observed verdict. -/
def ErrorView (final : State) (verdict : Bool) : Prop :=
  final.pc = 0x5000 ∧ final.regs 2 = old + 200 ∧ final.regs 27 = 0x6000 ∧
    final.regs 10 = btcdRV64ErrorITabBase ∧ final.regs 11 = EngineWitness.window 5 ∧
    (final.regs 10 == 0) = verdict ∧
    Text.Mapped btcdRV64ErrorITabBase btcdRV64ErrorITab final.mem ∧
    ErrorAt final.mem (final.regs 11) 21 (EngineWitness.window 6) 21 ∧
    stringBytes final.mem (EngineWitness.window 6) 21 = VerifyMessage.bytes

/-- A checked rejection exposes the full public error interface
with the given nil-interface test result. -/
theorem errorView (run : EqualRejected m result final)
    (agree : (final.regs 10 == 0) = verdict) : ErrorView final verdict := by
  obtain ⟨_, pc, sp, tp, tag, obj, _, table, typed, bytes, _⟩ := run
  exact ⟨pc, sp, tp, tag, obj, agree, table, typed, bytes⟩

/-- Each hash and error service response leads through the checked
Execute returns, retaining the same transaction and both items. -/
def Rejects (tx : Tx) (coins : List Coin) (i : Nat) (input : TxIn) (coin : Coin)
    (h : List UInt8) (signature key : Script.Token) (verdict : Bool) : Prop :=
  ThroughVerify tx coins i input coin h signature key fun _ result =>
    ∃ final, Rejected (verifierMemory tx.body i input input.scriptSig.code.val h) result final ∧
      CallerView tx i input h signature key final.mem ∧ ErrorView final verdict

/-- A mismatch returns the original typed error for every
admissible reply and agrees with the selected Script check
under clear flags. -/
theorem reject_of_weight {block : BtcLean.Block}
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript h)
    (size : h.length = 20) (different : Hash160.hash160 key.data ≠ h) :
    Script.scriptCheck .none coins i tx = false ∧
      Rejects tx coins i input coin h signature key (Script.scriptCheck .none coins i tx) := by
  have verdict := Spend.scriptCheck_keyHashReject ordered selected spent rfl pk unlock
    size different
  have bounds := Spend.TxLimits.of_weight weight member
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  have fit := bounds.inputs.trans (by decide : 2 ^ 15 ≤ 2 ^ 21)
  obtain ⟨ok, _⟩ := verifierInstalled valid fit unlock size input
  have path := verify_of_weight weight member selected spent unlock pk size
  have lock := ThroughBoolean.locking path bounds unlock size
  refine ⟨verdict, ?_⟩
  apply path.extend
  intro z v s out u left right y result prior _ checked exit _
  obtain ⟨final, returned⟩ := lock.reject exit.1 checked different
    (Segment.Installed.mapped (i := 55) ok rfl)
  obtain ⟨_, _, _, _, _, _, nil, _, _, _, same, _⟩ := id returned.1
  exact ⟨final, returned, same.symm ▸
    prior.afterDispatch checked exit bounds selected unlock size,
    errorView returned.1 (nil.trans verdict.symm)⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.errorView
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.reject_of_weight

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
