import BtcLean.Impl.ISA.X86.EngineWitnessStripResult
import BtcLean.Impl.ISA.Spend.KeyHashLegacyStripX86

/-!
  # Filtering the actual legacy signing program on x86-64

  Checked claims:
  * After either deletion outcome the tokenizer visits every opcode
    and the real filter returns the exact legacy script code.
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

/-- Each call and return belongs to one trace on the emitted script.
The returned slice contains the complete separator-free program. -/
def XLegacyStripped (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  XHashThrough tx i input hash signature key verdict fun actual u =>
    let code := keyHashCode hash signature.data
    actual = method ∧ ∃ v k s y t, SigningCut u v 107 ∧ StripCall u v k ∧
      X86.CheckedTrace permissions k s ∧ s.fsBase = k.fsBase ∧ s.mem = stripMemory k ∧
      StripNext s y ∧ StripWalk (u.regs 0) code 0 y t ∧ StripReturned (u.regs 0) code v t ∧
      readLE t.mem (signingSP + 240) 8 = removalSP + 160 ∧
      readLE t.mem (signingSP + 248) 8 = btcdAMD64BaseSigVerifierVerifyBase + 101 ∧
      ShaReply.argument t.mem (t.regs 0) (t.regs 3) = Sighash.removeCodeSeparators code

variable {method : UInt8}

/-- The nonexceptional branch returns from the checked separator scan
with the bytes used by the independent signing specification. -/
theorem xLegacyStripped (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyStripped tx i input hash signature key method (scriptCheck .none coins i tx) := by
  apply XHashThrough.advance (xLegacyStrip bounds ordered selected spent unlock locking
    size same passed last regular)
  rintro _ _ actual u _ entry ⟨eq, v, k, s, y, cut, call, path, fs, mem, next⟩
  have ready := next.first entry cut call mem unlock size
  obtain ⟨t, walk, exit, read⟩ := call.returned path fs mem next ready (keyHashCode_tokens size)
  have saved := exit.saved cut entry
  exact ⟨eq, v, k, s, y, t, cut, call, path, fs, mem, next, walk, exit,
    saved.1, saved.2, read⟩

/-- The same checked return holds under block weight and membership. -/
theorem xLegacyStripped_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyStripped tx i input hash signature key method (scriptCheck .none coins i tx) :=
  xLegacyStripped (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
