import BtcLean.Impl.ISA.X86.EngineWitnessCloneRetained
import BtcLean.Impl.ISA.Spend.KeyHashLegacyInputsX86

/-!
  # Checked input rows through the fourth allocator reply

  Checked claims:
  * The checked loop copies every input and publishes its address.
  * All copied inputs remain accessible after the output grant.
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

/-- Each fresh choice of scratch reaches the same count of
completed input records, with the actual output call and response. -/
def XInputThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : Word → X86.State → X86.State → X86.State → Prop) : Prop :=
  XCloneThrough tx i input hash signature key method verdict fun ptr a b =>
    CloneTypes a.mem ∧ ∃ space : TxCopy.Buffers permissions tx.body,
      ∀ first second third fourth : Memory, ∃ c d e f g z w u v,
        CloneLaunch tx.body space first second third b c d e f g ∧
        CloneCursor tx.body g z ∧ CloneInput tx.body i a b 0 z ∧
        X86.CheckedTrace space.inputs.grant z w ∧
        CloneInput tx.body i a b tx.body.inputs.val.length w ∧
        CloneOutputs tx.body space fourth w u v ∧ CloneFrame b.mem v.mem ∧
        CloneLocal tx.body v.mem ∧
        TxCopy.Prefix a.mem (TxFixture.inputPtr i) TxCopy.inputTable TxCopy.inputRows 96
          tx.body.inputs.val.length v.mem ∧ next ptr a b v

/-- The copied inputs still have all fields in their original order
before the signing method begins either input modification pass. -/
def XLegacyInputRows (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  XInputThrough tx i input hash signature key method verdict fun ptr _ _ v =>
    TxCopy.InputPass v.mem tx.body i ptr (keyHashCode hash signature.data).length 0 0

/-- Every input byte and published pointer follows from the original
transaction and checked loop, for all four private stack choices. -/
theorem xLegacyInputRows (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyInputRows tx i input hash signature key method (scriptCheck .none coins i tx) := by
  unfold XLegacyInputRows XInputThrough
  apply XCloneThrough.advance (xLegacyInputs bounds ordered selected spent unlock locking
    size same passed last regular)
  rintro ptr t a b entry start ⟨types, space, before⟩
  refine ⟨types, space, ?_⟩
  intro first second third fourth
  obtain ⟨c, d, e, f, g, z, launch, cursor, init⟩ := before first second third
  obtain ⟨w, path, full⟩ := init.complete entry start
  obtain ⟨u, v, out⟩ := full.outputs entry types start fourth
  exact ⟨c, d, e, f, g, z, w, u, v, launch, cursor, init, path, full, out,
    full.kept.trans out.kept, out.fields full.fields, out.prefix full, out.beginSigning entry full⟩

/-- This result also follows under block weight and membership. -/
theorem xLegacyInputRows_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyInputRows tx i input hash signature key method (scriptCheck .none coins i tx) :=
  xLegacyInputRows (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
