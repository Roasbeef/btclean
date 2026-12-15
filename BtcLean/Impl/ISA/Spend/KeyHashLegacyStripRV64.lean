import BtcLean.Impl.ISA.RV64.EngineWitnessStripEnter
import BtcLean.Impl.ISA.Spend.KeyHashLegacyBranchRV64

/-!
  # The first RV64 legacy separator-filter iteration

  Checked claims:
  * All signing paths except missing-output SINGLE call the linked
    filter with the selected scriptCode after signature deletion.
  * Its first Next call receives those bytes at cursor zero.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Impl.ISA.RV64.EngineWitness
open BtcLean.Script BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

set_option maxRecDepth 32768

variable {i : Nat} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {signature key : Token} {hash : List UInt8}

/-- The legacy signing call reaches the ordinary branch and first
tokenizer call on the same selected script. -/
def RVLegacyStrip (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  RVHashThrough tx i input hash signature key verdict fun actual u =>
    actual = method ∧ ∃ v a s, SigningCut u v 116 ∧ StripCall v a
      (keyHashCode hash signature.data) ∧ RV64.CheckedTrace permissions a s ∧
      StripFrame a.mem s.mem ∧ StripAt (u.regs 10) (keyHashCode hash signature.data) 0 s

variable {method : UInt8}

/-- Except for missing-output SINGLE, the measured script is the input
to the checked separator loop under the same earlier runtime replies. -/
theorem rvLegacyStrip (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyStrip tx i input hash signature key method (scriptCheck .none coins i tx) := by
  apply RVHashThrough.advance (rvLegacyBranch bounds ordered selected spent unlock locking
    size same passed)
  rintro actual _ _ _ raw entry ⟨v, cut, _⟩
  have which := Option.some.inj (raw.symm.trans last)
  subst actual
  rw [ite_eq_right regular] at cut
  obtain ⟨a, call⟩ := cut.filter entry unlock size
  obtain ⟨s, path, frame, atNext⟩ := call.firstToken
  rw [call.args.1, cut.script.1] at atNext
  exact ⟨rfl, v, a, s, cut, call, path, frame, atNext⟩

/-- Block weight provides the bounds for the same first iteration. -/
theorem rvLegacyStrip_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyStrip tx i input hash signature key method (scriptCheck .none coins i tx) :=
  rvLegacyStrip (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
