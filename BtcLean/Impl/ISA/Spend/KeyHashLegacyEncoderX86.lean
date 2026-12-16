import BtcLean.Impl.ISA.X86.EngineWitnessSigningEncoder
import BtcLean.Impl.ISA.Spend.KeyHashLegacyCallbackX86

/-!
  # The legacy serializer call on x86-64

  Checked claims:
  * The checked callback enters BtcEncode with the measured
    transaction, base encoding, live writer and actual method slot.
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

variable {method : UInt8}

/-- Continue from the reached callback with the original input,
transaction copy, signing edits and writer still in scope. -/
theorem XCallbackThrough.advance {verdict : Bool}
    {P Q : Word → X86.State → X86.State → X86.State → X86.State → Prop}
    (path : XCallbackThrough tx i input hash signature key method verdict P)
    (more : ∀ {j s u v t a b z w g x e c : X86.State},
      LegacyHashAt (verifierMemory tx.body i input input.scriptSig.code.val hash)
        tx.body i hash signature.data method j s u →
      SigningCut u v 107 →
      StripReturned (u.regs 0) (keyHashCode hash signature.data) v t →
      CloneAt tx.body i method (u.regs 0) (keyHashCode hash signature.data) t a →
      CloneRequest tx.body a b →
      CloneCopied tx.body i method (u.regs 0) (keyHashCode hash signature.data) a b z →
      SigningReady tx.body i method (u.regs 0) (keyHashCode hash signature.data).length z w →
      SigningWriter tx i hash signature.data method w g x →
      SigningCallback tx i hash signature.data method x e c →
      P (u.regs 0) w g x c → Q (u.regs 0) w g x c) :
    XCallbackThrough tx i input hash signature key method verdict Q := by
  unfold XCallbackThrough XTableThrough XAssertionThrough XResetThrough at path ⊢
  apply XHashStateThrough.advance path
  rintro _ _ _ _ _ _ _ _ _ _ _ _ _ _ site cut exit entry start copy ready writer _ _ _
    ⟨z, result, state, ptr, d, req, replies⟩
  refine ⟨z, result, state, ptr, d, req, ?_⟩
  intro temp
  obtain ⟨e, grant, live, c, atCall, output⟩ := replies temp
  exact ⟨e, grant, live, c, atCall,
    more site cut exit entry start copy ready writer atCall output⟩

/-- The transaction encoder entry follows the callback on every
private-stack choice. -/
def XEncoderThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : Word → X86.State → X86.State → X86.State → X86.State → Prop) : Prop :=
  XCallbackThrough tx i input hash signature key method verdict fun ptr w g x c =>
    ∃ y, SigningEncoder tx i hash signature.data method x c y ∧ next ptr w g x y

open BtcLean.Serialize

/-- The encoder arguments supply a writer and a transaction whose
Lean encoding, followed by the saved hash type, is the signing preimage. -/
def XLegacyEncoder (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  XEncoderThrough tx i input hash signature key method verdict fun _ _ _ _ y =>
    y.pc = btcdAMD64TxEncodeBase ∧ Text.Mapped y.pc btcdAMD64TxEncode y.mem ∧
    X86.UserSpan (hashAccess permissions).executable y.pc btcdAMD64TxEncode.size ∧
    y.regs 7 = 0 ∧ y.regs 6 = 1 ∧ HashInitial y.mem (y.regs 1) ∧
    readLE y.mem (y.regs 3 + 24) 8 = btcdAMD64ShaWriteBase ∧
    readLE y.mem (y.regs 4) 8 = btcdAMD64CalcSignatureHashFuncBase + 60 ∧
    Codec.encode (TxRead.body y.mem (y.regs 0)) ++
      Codec.encode (UInt32.ofBitVec ((readLE y.mem (y.regs 4 + 56) 4).truncate 32)) =
      Sighash.legacyPreimage (keyHashCode hash signature.data) tx.body i method.toUInt32

/-- The signed message and the installed writer reach the actual
base-encoding call from the ordinary signing callback. -/
theorem xLegacyEncoder (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyEncoder tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have path := xLegacyCallback bounds ordered selected spent unlock locking size same passed
    last regular
  unfold XLegacyCallback at path
  unfold XLegacyEncoder XEncoderThrough
  apply XCallbackThrough.advance path
  rintro _ _ _ _ _ _ _ _ _ _ _ _ _ site cut exit entry start copy ready writer atCall _
  obtain ⟨y, encoder⟩ := atCall.encoder writer site cut exit entry start copy ready selected
    unlock size regular
  have live := encoder.call.writer atCall
  have slots := encoder.call.slots atCall
  have code := SigningSerial.encoder encoder.linked
  refine ⟨y, encoder, encoder.call.pc, ?_⟩
  rw [encoder.call.pc, encoder.call.caller.1]
  exact ⟨code.1, code.2.1.mono (fun _ seen => ⟨seen.1, Or.inl seen.2⟩),
    encoder.call.args.2.2.2.1, encoder.call.args.2.2.2.2, live.1, live.2.2.2.2, slots.1,
    TxCopy.body_preimage size entry.tx.valid regular slots.2.1 (encoder.fields size)⟩

/-- This result also follows under block weight and membership. -/
theorem xLegacyEncoder_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyEncoder tx i input hash signature key method (scriptCheck .none coins i tx) :=
  xLegacyEncoder (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
