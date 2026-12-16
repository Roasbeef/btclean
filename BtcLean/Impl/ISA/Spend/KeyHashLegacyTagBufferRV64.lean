import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireTagReady
import BtcLean.Impl.ISA.Spend.KeyHashLegacyTagCallRV64

/-!
  # The method buffer on the RV64 legacy path

  Checked claims:
  * Both allocation bounds come from the linked UInt32 size computation.
  * Every private stack choice supplies the same measured four-byte destination.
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

/-- The same live binary writer provides every subsequent continuation. -/
theorem RVTagCallThrough.advance
    {P Q : Word → State → State → State → State → State → Prop}
    (path : RVTagCallThrough tx i input hash signature key method verdict P)
    (more : ∀ {ptr : Word} {w b x d s : State} {size : hash.length = 20},
      let body := LegacySigning.modified tx.body i
        (LegacyInputs.keyHashScript hash signature.data size) method.toUInt32
      TagEntry x.mem method (Codec.encode body) s →
      P ptr w b x d s → Q ptr w b x d s) :
    RVTagCallThrough tx i input hash signature key method verdict Q := by
  unfold RVTagCallThrough at path ⊢
  apply RVReleasedThrough.advance path
  intro ptr w b x d u size body done choice
  obtain ⟨s, steps, hx, state, rest⟩ := choice
  exact ⟨s, steps, hx, state, more state rest⟩

/-- The linked size computation and the submitted allocation belong
to the same invocation. Each allowed response retains the actual writer. -/
def RVTagBufferThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : Word → State → State → State → State → State → Prop) : Prop :=
  RVTagCallThrough tx i input hash signature key method verdict fun ptr w b x d s =>
    ∃ a, CheckedTrace permissions s a ∧ a.regs 11 = readLE s.mem (s.regs 14) 8 ∧
      ∃ size : hash.length = 20,
        let body := LegacySigning.modified tx.body i
          (LegacyInputs.keyHashScript hash signature.data size) method.toUInt32
        TagRequest x.mem method (Codec.encode body) a ∧ ∀ scratch, ∃ t, TagGrant scratch a t ∧
          TagReady x.mem method (Codec.encode body) t ∧ next ptr w b x d t

/-- BinaryWrite has a fresh zeroed four-byte slice at the original
return address, with the entire edited body still in the receiver. -/
def RVLegacyTagBuffer (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  RVTagBufferThrough tx i input hash signature key method verdict fun _ _ _ _ _ t =>
    t.pc = btcdRV64BinaryWriteBase + 98 ∧ t.regs 10 = tagPtr ∧
      readLE t.mem (t.regs 2 + 88) 8 = 4 ∧ (∀ j, j < 4 → t.mem (t.regs 10 + word j) = 0) ∧
      ∃ size : hash.length = 20,
        let body := LegacySigning.modified tx.body i
          (LegacyInputs.keyHashScript hash signature.data size) method.toUInt32
        ShaStream.At t.mem hashPtr (Codec.encode body)

/-- The checked size helper determines the request, whose guarded
runtime grant supplies the method buffer and its original caller. -/
theorem rvLegacyTagBuffer (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyTagBuffer tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have path := rvLegacyTagCall bounds ordered selected spent unlock locking size same
    passed last regular
  unfold RVLegacyTagCall at path
  unfold RVLegacyTagBuffer RVTagBufferThrough
  apply RVTagCallThrough.advance path
  intro ptr w b x d s hx body entry _
  obtain ⟨a, steps, call, size⟩ := entry.request
  refine ⟨a, steps, size, hx, call, ?_⟩
  intro scratch
  obtain ⟨t, grant⟩ := call.grant scratch
  have ready := grant.resumeAt call
  exact ⟨t, grant, ready, ready.pc, ready.ptr, by rw [ready.caller.1, ready.saved],
    by rw [ready.ptr]; exact grant.clear, hx, ready.ready.stream⟩

/-- The same method allocation follows under block membership and weight. -/
theorem rvLegacyTagBuffer_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyTagBuffer tx i input hash signature key method (scriptCheck .none coins i tx) :=
  rvLegacyTagBuffer (TxLimits.of_weight weight member) ordered selected spent unlock locking
    size same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
