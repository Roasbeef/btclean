import BtcLean.Impl.ISA.X86.EngineWitnessStripNext
import BtcLean.Impl.ISA.Spend.KeyHashLegacyBranchX86

/-!
  # Calling the script-code tokenizer during ordinary legacy signing

  Checked claims:
  * Outside the missing-output SINGLE branch the filter runs on the
    actual result of signature deletion and reaches the first Next.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Secp256k1 BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64.EngineWitness (old)
open BtcLean.Impl.ISA.X86.EngineWitness
open BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

set_option maxRecDepth 32768

variable {i : Nat} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {signature key : Token} {hash : List UInt8}

/-- In the ordinary signing branch the same measured program
reaches the first checked call of the local tokenizer. -/
def XLegacyStrip (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  XHashThrough tx i input hash signature key verdict fun actual u =>
    actual = method ∧ ∃ v k s y, SigningCut u v 107 ∧ StripCall u v k ∧
      X86.CheckedTrace permissions k s ∧ s.fsBase = k.fsBase ∧ s.mem = stripMemory k ∧
      StripNext s y

variable {method : UInt8}

/-- The measured signature hash type selects the ordinary branch
and passes the actual slice to removeOpcodeRaw and Next. -/
theorem xLegacyStrip (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyStrip tx i input hash signature key method (scriptCheck .none coins i tx) := by
  apply XHashThrough.advance (xLegacyBranch bounds ordered selected spent unlock locking
    size same passed)
  rintro _ _ actual u raw entry ⟨v, cut, code⟩
  have sameMethod := Option.some.inj (raw.symm.trans last)
  subst actual
  rw [ite_eq_right regular] at cut
  obtain ⟨k, s, y, call, path, fs, mem, next⟩ := cut.firstToken entry code size
  exact ⟨rfl, v, k, s, y, cut, call, path, fs, mem, next⟩

/-- Block weight supplies the layout bounds to reach the same tokenizer call. -/
theorem xLegacyStrip_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyStrip tx i input hash signature key method (scriptCheck .none coins i tx) :=
  xLegacyStrip (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
