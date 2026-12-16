import BtcLean.Impl.ISA.X86.EngineWitnessSigningPreimage
import BtcLean.Impl.ISA.Spend.KeyHashLegacyInputSliceX86

/-!
  # The measured legacy signing preimage

  Checked claims:
  * The independent codec on the edited transaction and the four
    saved method bytes gives the signing preimage and its digest.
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

/-- Continue from the reached input slice while keeping all earlier
allocator choices and the transaction, script and caller they produced. -/
theorem XInputSliceThrough.advance {verdict : Bool}
    {P Q : Word → X86.State → X86.State → X86.State → X86.State → Prop}
    (path : XInputSliceThrough tx i input hash signature key method verdict P)
    (more : ∀ {j s u v t a b z q : X86.State},
      LegacyHashAt (verifierMemory tx.body i input input.scriptSig.code.val hash)
        tx.body i hash signature.data method j s u →
      SigningCut u v 107 →
      StripReturned (u.regs 0) (keyHashCode hash signature.data) v t →
      CloneAt tx.body i method (u.regs 0) (keyHashCode hash signature.data) t a →
      CloneRequest tx.body a b →
      CloneCopied tx.body i method (u.regs 0) (keyHashCode hash signature.data) a b z →
      TxFixture.BodyAt z.mem (RV64.EngineWitness.window 0 + 8) i tx.body →
      SigningReady tx.body i method (u.regs 0) (keyHashCode hash signature.data).length z q →
      P (u.regs 0) a b z q → Q (u.regs 0) a b z q) :
    XInputSliceThrough tx i input hash signature key method verdict Q := by
  unfold XInputSliceThrough at path ⊢
  apply XSequencesThrough.advance path
  rintro _ _ _ _ _ _ _ _ _ site cut exit entry start copy body _ _ ⟨x, run, ready, pass⟩
  exact ⟨x, run, ready, more site cut exit entry start copy body ready pass⟩

/-- The independently serialized body and the actual full method
give the preimage and digest at the checked input-slice continuation. -/
def XLegacyPreimage (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  XInputSliceThrough tx i input hash signature key method verdict fun _ _ _ _ x =>
    SigningPreimage tx i hash signature.data method x.mem

/-- The ordinary path reaches a transaction and method whose Lean
serialization gives precisely the preimage of the selected input. -/
theorem xLegacyPreimage (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyPreimage tx i input hash signature key method (scriptCheck .none coins i tx) := by
  unfold XLegacyPreimage
  apply XInputSliceThrough.advance (xLegacyInputSlice bounds ordered selected spent unlock
    locking size same passed last regular)
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ copy body ready _
  exact ready.preimage copy body size regular

/-- This result also follows under block weight and membership. -/
theorem xLegacyPreimage_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyPreimage tx i input hash signature key method (scriptCheck .none coins i tx) :=
  xLegacyPreimage (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
