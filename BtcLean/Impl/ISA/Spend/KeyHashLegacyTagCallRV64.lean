import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireTagEntry
import BtcLean.Impl.ISA.Spend.KeyHashLegacyReleasedRV64

/-!
  # The RV64 signing method reaches the binary writer

  Checked claims:
  * The checked callback and its trampoline pass the actual four-byte method.
  * The live receiver holds the full transaction body at this call.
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

/-- Every private send stack supplies the actual encoder return
and callback state for its own continuation. -/
theorem RVReleasedThrough.advance
    {P Q : Word → State → State → State → State → State → Prop}
    (path : RVReleasedThrough tx i input hash signature key method verdict P)
    (more : ∀ {ptr : Word} {w b x d u : State} {size : hash.length = 20},
      let body := LegacySigning.modified tx.body i
        (LegacyInputs.keyHashScript hash signature.data size) method.toUInt32
      EncoderReturned x.mem method (Codec.encode body) u →
      P ptr w b x d u → Q ptr w b x d u) :
    RVReleasedThrough tx i input hash signature key method verdict Q := by
  unfold RVReleasedThrough at path ⊢
  apply RVDeferThrough.advance path
  intro ptr w b x d s size body req children scratch
  obtain ⟨t, u, sent, steps, hx, state, rest⟩ := children scratch
  exact ⟨t, u, sent, steps, hx, state, more state rest⟩

/-- The callback invokes BinaryWrite on the same stream after
completing its measured transaction encoding. -/
def RVTagCallThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : Word → State → State → State → State → State → Prop) : Prop :=
  RVReleasedThrough tx i input hash signature key method verdict fun ptr w b x d u =>
    ∃ s, CheckedTrace permissions u s ∧ ∃ size : hash.length = 20,
      let body := LegacySigning.modified tx.body i
        (LegacyInputs.keyHashScript hash signature.data size) method.toUInt32
      TagEntry x.mem method (Codec.encode body) s ∧ next ptr w b x d s

/-- The callee sees the complete earlier stream, measured writer,
type, little-endian method slot and actual four-byte payload. -/
def RVLegacyTagCall (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  RVTagCallThrough tx i input hash signature key method verdict fun _ _ _ _ _ s =>
    s.pc = btcdRV64BinaryWriteBase ∧ s.regs 1 = btcdRV64CalcSignatureHashFuncBase + 104 ∧
      s.regs 10 = writerPtr ∧ s.regs 11 = hashPtr ∧ s.regs 14 = btcdRV64Uint32TypeBase ∧
      readLE s.mem (s.regs 12 + 32) 8 = btcdRV64PutUint32Base ∧
      ShaReply.argument s.mem (s.regs 15) 4 = Codec.encode method.toUInt32 ∧
      ∃ size : hash.length = 20,
        let body := LegacySigning.modified tx.body i
          (LegacyInputs.keyHashScript hash signature.data size) method.toUInt32
        ShaStream.At s.mem (s.regs 11) (Codec.encode body)

/-- The same writer and selected signing body reach the binary writer
with the final hash type under each independent scratch choice. -/
theorem rvLegacyTagCall (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyTagCall tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have path := rvLegacyReleased bounds ordered selected spent unlock locking size same
    passed last regular
  unfold RVLegacyReleased at path
  unfold RVLegacyTagCall RVTagCallThrough
  apply RVReleasedThrough.advance path
  intro ptr w b x d u hx body done _
  obtain ⟨s, steps, entry⟩ := done.tag
  exact ⟨s, steps, hx, entry, entry.pc, entry.link, entry.writer.1, entry.writer.2,
    entry.value.1, entry.slot, entry.argument, hx, entry.writer.2.symm ▸ entry.ready.stream⟩

/-- Block membership and weight supply the same hash-type call. -/
theorem rvLegacyTagCall_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyTagCall tx i input hash signature key method (scriptCheck .none coins i tx) :=
  rvLegacyTagCall (TxLimits.of_weight weight member) ordered selected spent unlock locking
    size same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
