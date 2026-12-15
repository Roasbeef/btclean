import BtcLean.Impl.ISA.RV64.EngineWitnessStripResult
import BtcLean.Impl.ISA.Spend.KeyHashLegacyStripRV64

/-!
  # The checked RV64 separator filter on both legacy P2PKH forms

  Checked claims:
  * Outside missing-output SINGLE, the reached tokenizer traverses
    each complete token of the measured script code.
  * The same slice returns through the linked +124 continuation,
    agreeing with the independent filter for every earlier allocation.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Impl.ISA.RV64.EngineWitness
open BtcLean.Script BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

set_option maxRecDepth 32768

variable {i : Nat} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {signature key : Token} {hash : List UInt8}

open BtcLean.Impl.ISA.SpendImages

/-- The actual checked traversal ends with the caller's original link,
slice and unmodified bytes, also equal to the independent filter output. -/
def RVLegacyStripped (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  RVHashThrough tx i input hash signature key verdict fun actual u =>
    let code := keyHashCode hash signature.data
    actual = method ∧ ∃ v a s t, SigningCut u v 116 ∧ StripCall v a code ∧
      RV64.CheckedTrace permissions a s ∧ StripFrame a.mem s.mem ∧
      StripWalk (u.regs 10) code 0 s t ∧ StripReturned (u.regs 10) code v t ∧
      readLE t.mem signingSP 8 = btcdRV64BaseSigVerifierVerifyBase + 76 ∧
      ShaReply.argument t.mem (t.regs 10) (t.regs 11) = code ∧
      ShaReply.argument t.mem (t.regs 10) (t.regs 11) = Sighash.removeCodeSeparators code

variable {method : UInt8}

/-- The retained 25-byte script and the four-byte deletion result
each traverse the linked filter and return unchanged at +124. -/
theorem rvLegacyStripped (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyStripped tx i input hash signature key method (scriptCheck .none coins i tx) := by
  apply RVHashThrough.advance (rvLegacyStrip bounds ordered selected spent unlock locking
    size same passed last regular)
  rintro _ _ _ _ _ entry ⟨which, v, a, s, cut, call, path, frame, ready⟩
  rw [← cut.script.1, ← call.args.1] at ready
  obtain ⟨t, walk, exit, filtered⟩ := call.returned path frame ready (keyHashCode_tokens size)
  rw [call.args.1, cut.script.1] at walk exit
  exact ⟨which, v, a, s, t, cut, call, path, frame, walk, exit,
    exit.saved cut entry, exit.readback, filtered⟩

/-- Block weight gives the same unchanged result through all checked iterations. -/
theorem rvLegacyStripped_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyStripped tx i input hash signature key method (scriptCheck .none coins i tx) :=
  rvLegacyStripped (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
