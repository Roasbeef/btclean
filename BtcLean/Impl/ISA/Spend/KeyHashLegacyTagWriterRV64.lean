import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireTagWriter
import BtcLean.Impl.ISA.Spend.KeyHashLegacyTagMethodRV64

/-!
  # The RV64 method bytes at the SHA writer

  Checked claims:
  * The complete tag encoding reaches the selected writer after two checked returns.
  * The earlier receiver still represents precisely the modified transaction.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Impl.ISA.RV64.EngineWitness
open BtcLean.Script BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

set_option maxRecDepth 32768

variable {i : Nat} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {signature key : Token} {hash : List UInt8}

open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.Tokenizer

variable {method : UInt8} {verdict : Bool}

open BtcLean.Serialize BtcLean.Impl.ISA.RV64

/-- The continuation runs at the byte-order entry reached after
the same allocation response and type dispatch. -/
theorem RVTagMethodThrough.advance
    {P Q : Word → State → State → State → State → State → Prop}
    (path : RVTagMethodThrough tx i input hash signature key method verdict P)
    (more : ∀ {ptr : Word} {w b x d k : State} {size : hash.length = 20},
      let body := LegacySigning.modified tx.body i
        (LegacyInputs.keyHashScript hash signature.data size) method.toUInt32
      TagMethod x.mem method (Codec.encode body) k →
      P ptr w b x d k → Q ptr w b x d k) :
    RVTagMethodThrough tx i input hash signature key method verdict Q := by
  unfold RVTagMethodThrough at path ⊢
  apply RVTagBufferThrough.advance path
  intro ptr w b x d s size body ready choice
  obtain ⟨k, steps, hx, state, rest⟩ := choice
  exact ⟨k, steps, hx, state, more state rest⟩

/-- The SHA call occurs after the checked stores and returns in
the same encoder that received the original four-byte allocation. -/
def RVTagWriterThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : Word → State → State → State → State → State → Prop) : Prop :=
  RVTagMethodThrough tx i input hash signature key method verdict fun ptr w b x d k =>
    ∃ t, CheckedTrace permissions k t ∧ ∃ size : hash.length = 20,
      let body := LegacySigning.modified tx.body i
        (LegacyInputs.keyHashScript hash signature.data size) method.toUInt32
      TagWriter x.mem method (Codec.encode body) t ∧ next ptr w b x d t

/-- The measured SHA call supplies the little-endian signing method
to the receiver holding the complete serialized body. -/
def RVLegacyTagWriter (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  RVTagWriterThrough tx i input hash signature key method verdict fun _ _ _ _ _ t =>
    t.pc = btcdRV64ShaWriteBase ∧ t.regs 1 = btcdRV64BinaryWriteBase + 134 ∧
      t.regs 10 = hashPtr ∧ t.regs 11 = tagPtr ∧ t.regs 12 = 4 ∧ t.regs 13 = 4 ∧
      ShaReply.argument t.mem (t.regs 11) (t.regs 12) = Codec.encode method.toUInt32 ∧
      ∃ size : hash.length = 20,
        let body := LegacySigning.modified tx.body i
          (LegacyInputs.keyHashScript hash signature.data size) method.toUInt32
        ShaStream.At t.mem (t.regs 10) (Codec.encode body)

/-- The method stores supply all four bytes to the linked SHA
writer with the original transaction stream still in that receiver. -/
theorem rvLegacyTagWriter (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyTagWriter tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have path := rvLegacyTagMethod bounds ordered selected spent unlock locking size same
    passed last regular
  unfold RVLegacyTagMethod at path
  unfold RVLegacyTagWriter RVTagWriterThrough
  apply RVTagMethodThrough.advance path
  intro ptr w b x d k hx body call _
  obtain ⟨t, steps, writer⟩ := call.emit
  refine ⟨t, steps, hx, writer, writer.pc, writer.link, writer.receiver, writer.slice.1,
    writer.slice.2.1, writer.slice.2.2, writer.payload, hx, ?_⟩
  rw [writer.receiver]
  exact writer.held.ready.stream

/-- The same SHA call follows from block membership and weight. -/
theorem rvLegacyTagWriter_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyTagWriter tx i input hash signature key method (scriptCheck .none coins i tx) :=
  rvLegacyTagWriter (TxLimits.of_weight weight member) ordered selected spent unlock locking
    size same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
