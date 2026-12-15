import BtcLean.Impl.ISA.RV64.EngineWitnessSingleReturn
import BtcLean.Impl.ISA.Spend.KeyHashLegacyBranchRV64

/-!
  # The exceptional SINGLE digest at the RV64 base verifier

  Checked claims:
  * If the selected input has no matching output and its signature
    ends in a SINGLE type, calcSignatureHash returns the independent
    legacy digest through the actual caller link.
  * The three allocations have independent private stack contents.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

set_option maxRecDepth 32768

variable {i : Nat} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {signature key : Token} {hash : List UInt8}

/-- The same reached method, transaction and selected input yield the
computed signing digest after every permitted allocation response. -/
def RVLegacySingle (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  RVHashThrough tx i input hash signature key verdict fun actual u =>
    actual = method ∧ ∃ v a, SigningCut u v 84 ∧ SingleRequest v a ∧
      ∀ scratch, ∃ b c, SingleGrant scratch a b ∧ SingleReturned u b c ∧
        ShaReply.argument c.mem (c.regs 10) (c.regs 11) =
          (Sighash.legacy (keyHashCode hash signature.data) tx i method.toUInt32).bytes

variable {method : UInt8}

/-- The exceptional branch returns the selected transaction's independent
legacy digest after the linked store and return to the base verifier. -/
theorem rvLegacySingle (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (single : Sighash.isSingle method.toUInt32 = true) (missing : tx.body.outputs.val.length ≤ i) :
    RVLegacySingle tx i input hash signature key method (scriptCheck .none coins i tx) := by
  apply RVHashThrough.advance (rvLegacyBranch bounds ordered selected spent unlock locking
    size same passed)
  rintro actual _ _ _ raw entry ⟨v, cut, _⟩
  have which := Option.some.inj (raw.symm.trans last)
  subst actual
  rw [ite_eq_left ⟨single, missing⟩] at cut
  obtain ⟨a, ask⟩ := cut.request entry
  refine ⟨rfl, v, a, cut, ask, ?_⟩
  intro scratch
  obtain ⟨b, alloc⟩ := ask.grant scratch
  obtain ⟨c, ret⟩ := alloc.returned ask cut entry
  refine ⟨b, c, alloc, ret, ?_⟩
  rw [Sighash.legacy_single_bug _ _ single missing]
  exact ret.digest

/-- The checked missing-output result follows with the layout bounds
obtained directly from the block weight limit. -/
theorem rvLegacySingle_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (single : Sighash.isSingle method.toUInt32 = true) (missing : tx.body.outputs.val.length ≤ i) :
    RVLegacySingle tx i input hash signature key method (scriptCheck .none coins i tx) :=
  rvLegacySingle (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed last single missing

end BtcLean.Impl.ISA.Spend.KeyHashFixture
