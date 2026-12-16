import BtcLean.Impl.ISA.Spend.KeyHashLegacyInputCountX86
import BtcLean.Impl.ISA.X86.EngineWitnessSigningCompactInput

/-!
  # The x86-64 input count in the SHA stream

  Checked claims:
  * The real count helper appends exactly the CompactSize length.
  * Both nil error words and the earlier body reach the checked +325 continuation.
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

open BtcLean.Serialize

/-- Continue the measured count call with the actual body and earlier
reply choices, preserving the original caller and selected method. -/
theorem XInputCountThrough.advance {verdict : Bool}
    {P Q : Word → X86.State → X86.State → X86.State → X86.State → X86.State → Prop}
    (path : XInputCountThrough tx i input hash signature key method verdict P)
    (more : ∀ {ptr : Word} {w g x r q t d : X86.State},
      SerializerAt tx i hash signature.data method ptr x r q →
      TxCopy.Buffers permissions tx.body →
      VersionWritten method tx.body.version q t →
      InputCountAt tx.body method q t d →
      P ptr w g x q d → Q ptr w g x q d) :
    XInputCountThrough tx i input hash signature key method verdict Q := by
  unfold XInputCountThrough XWrittenThrough XVersionThrough at path ⊢
  apply XBodyThrough.advance path
  rintro _ _ _ _ _ _ entry space ⟨a, state, req, replies⟩
  refine ⟨a, state, req, ?_⟩
  intro scratch
  obtain ⟨t, reply, written, d, call, rest⟩ := replies scratch
  exact ⟨t, reply, written, d, call, more entry space written call rest⟩

/-- A separately quantified stack models the second SHA response.
The checked helper has returned and the next input starts at position zero. -/
def XCountWrittenThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : Word → X86.State → X86.State → X86.State → X86.State → X86.State → Prop) : Prop :=
  XInputCountThrough tx i input hash signature key method verdict fun ptr w g x q d =>
    ∀ scratch, ∃ v, CompactUpdate scratch (Codec.encode tx.body.version) inputCountSP
        (btcdAMD64TxEncodeBodyBase + 325) (inputCount tx.body method) d v ∧
      ∃ ctx : WireBody tx i hash signature.data method ptr q v.mem,
        WireWriter v.mem (SerializerInputs.bytes ctx.effective 0) ∧ next ptr w g x q v

/-- The caller sees the nil interface and exact version and count
prefix for the transaction with the signing method's effective inputs. -/
def XLegacyCountWritten (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  XCountWrittenThrough tx i input hash signature key method verdict fun _ _ _ _ _ v =>
    v.pc = btcdAMD64TxEncodeBodyBase + 325 ∧ v.regs 4 = bodySP ∧
    v.regs 0 = 0 ∧ v.regs 3 = 0 ∧
    ∃ size : hash.length = 20, ShaStream.At v.mem hashPtr
      (Codec.encode tx.body.version ++ CompactSize.encode (UInt64.ofNat
        (LegacySigning.modified tx.body i
          (LegacyInputs.keyHashScript hash signature.data size) method.toUInt32).inputs.val.length))

/-- Ordinary signing reaches the actual count return, with the selected
count appended to the version for every prior and current private stack. -/
theorem xLegacyCountWritten (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyCountWritten tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have path := xLegacyInputCount bounds ordered selected spent unlock locking size same passed
    last regular
  unfold XLegacyInputCount at path
  unfold XLegacyCountWritten XCountWrittenThrough
  apply XInputCountThrough.advance path
  intro ptr w g x r q t d entry space written call _ scratch
  have ctx := call.toWire written entry size space
  obtain ⟨v, run, after, ready⟩ := call.transmit ctx scratch
  obtain ⟨pc, sp, _, _, _, _, _, tag, obj⟩ := run.returned
  refine ⟨v, run, after, ready, pc, sp, tag, obj, size, ?_⟩
  have stream := ready.stream
  rw [SerializerInputs.start] at stream
  exact stream

/-- This result also follows under block weight and membership. -/
theorem xLegacyCountWritten_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyCountWritten tx i input hash signature key method (scriptCheck .none coins i tx) :=
  xLegacyCountWritten (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
