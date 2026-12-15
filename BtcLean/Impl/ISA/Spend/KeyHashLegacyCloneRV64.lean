import BtcLean.Impl.ISA.RV64.EngineWitnessCloneReserve
import BtcLean.Impl.ISA.Spend.KeyHashLegacyStrippedRV64

/-!
  # The first RV64 shallow copy request outside exceptional SINGLE

  Checked claims:
  * The selected transaction supplies the allocator's actual count.
  * The copied script and the selected index survive at the call.
  * No allocation response or extra permission is required to reach it.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Impl.ISA.RV64.EngineWitness
open BtcLean.Script BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

set_option maxRecDepth 32768

variable {i : Nat} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {signature key : Token} {hash : List UInt8}

open BtcLean.Impl.ISA.SpendImages

/-- The signing helper reaches the allocator on the same path that
returned from the separator filter. The continuation starts here. -/
def RVCloneThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : Word → State → State → State → Prop) : Prop :=
  RVHashThrough tx i input hash signature key verdict fun actual u =>
    let code := keyHashCode hash signature.data
    actual = method ∧ ∃ v a s t c b, SigningCut u v 116 ∧ StripCall v a code ∧
      RV64.CheckedTrace permissions a s ∧ StripFrame a.mem s.mem ∧
      StripWalk (u.regs 10) code 0 s t ∧ StripReturned (u.regs 10) code v t ∧
      ShaReply.argument t.mem (t.regs 10) (t.regs 11) = Sighash.removeCodeSeparators code ∧
      CloneAt tx.body i method (u.regs 10) code t c ∧
      CloneReserve tx.body.inputs.val.length c b ∧ next (u.regs 10) t c b

/-- The linked request has an actual checked path from the selected input. -/
def RVLegacyClone (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  RVCloneThrough tx i input hash signature key method verdict fun _ _ _ b =>
    readLE b.mem (cloneSP + 64) 8 = ISA.Tokenizer.word tx.body.inputs.val.length ∧
    readLE b.mem (cloneSP + 240) 8 = window 0 + 8 ∧
    readLE b.mem cloneSP 8 = btcdRV64CalcSignatureHashBase + 136

variable {method : UInt8}

/-- The nonexceptional signing branch enters the transaction copier
and invokes makeslice with the original input count at both arguments. -/
theorem rvLegacyClone (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyClone tx i input hash signature key method (scriptCheck .none coins i tx) := by
  apply RVHashThrough.advance (rvLegacyStripped bounds ordered selected spent unlock locking
    size same passed last regular)
  rintro _ _ _ _ _ entry ⟨rfl, v, a, s, t, cut, call, path, frame, walk, exit, _, _, filtered⟩
  obtain ⟨c, copy⟩ := exit.enterClone cut entry selected rfl unlock size
  obtain ⟨b, ask⟩ := copy.reserve
  exact ⟨rfl, v, a, s, t, c, b, cut, call, path, frame, walk, exit, filtered, copy, ask,
    ask.saved copy⟩

/-- The copy's checked allocator request holds under block weight and membership. -/
theorem rvLegacyClone_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyClone tx i input hash signature key method (scriptCheck .none coins i tx) :=
  rvLegacyClone (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
