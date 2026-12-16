import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireTagMethod
import BtcLean.Impl.ISA.Spend.KeyHashLegacyTagBufferRV64

/-!
  # The RV64 little-endian signing method call

  Checked claims:
  * Each allocation response reaches the measured PutUint32 entry.
  * The complete body stream, active four-byte slice and method are retained.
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

/-- Each allocator choice supplies its own actual writer and continuation. -/
theorem RVTagBufferThrough.advance
    {P Q : Word → State → State → State → State → State → Prop}
    (path : RVTagBufferThrough tx i input hash signature key method verdict P)
    (more : ∀ {ptr : Word} {w b x d t : State} {size : hash.length = 20},
      let body := LegacySigning.modified tx.body i
        (LegacyInputs.keyHashScript hash signature.data size) method.toUInt32
      TagReady x.mem method (Codec.encode body) t →
      P ptr w b x d t → Q ptr w b x d t) :
    RVTagBufferThrough tx i input hash signature key method verdict Q := by
  unfold RVTagBufferThrough at path ⊢
  apply RVTagCallThrough.advance path
  intro ptr w b x d s size body entry choice
  obtain ⟨a, path, measured, hx, req, grant⟩ := choice
  refine ⟨a, path, measured, hx, req, ?_⟩
  intro scratch
  obtain ⟨t, reply, ready, rest⟩ := grant scratch
  exact ⟨t, reply, ready, more ready rest⟩

/-- The encoder invokes its actual byte-order method under the
caller that obtained the measured four-byte grant. -/
def RVTagMethodThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : Word → State → State → State → State → State → Prop) : Prop :=
  RVTagBufferThrough tx i input hash signature key method verdict fun ptr w b x d t =>
    ∃ k, CheckedTrace permissions t k ∧ ∃ size : hash.length = 20,
      let body := LegacySigning.modified tx.body i
        (LegacyInputs.keyHashScript hash signature.data size) method.toUInt32
      TagMethod x.mem method (Codec.encode body) k ∧ next ptr w b x d k

/-- The checked call supplies the method word, linked entry and
allocated four-byte slice under the complete earlier body stream. -/
def RVLegacyTagMethod (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  RVTagMethodThrough tx i input hash signature key method verdict fun _ _ _ _ _ k =>
    k.pc = btcdRV64PutUint32Base ∧ k.regs 1 = btcdRV64BinaryFastBase + 1288 ∧
      k.regs 11 = tagPtr ∧ k.regs 12 = 4 ∧ k.regs 13 = 4 ∧
      (k.regs 14).truncate 32 = method.toUInt32.toBitVec ∧
      ∃ size : hash.length = 20,
        let body := LegacySigning.modified tx.body i
          (LegacyInputs.keyHashScript hash signature.data size) method.toUInt32
        ShaStream.At k.mem hashPtr (Codec.encode body)

/-- The actual UInt32 dispatcher invokes the pinned little-endian
method on the value loaded from the selected transaction's callback. -/
theorem rvLegacyTagMethod (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyTagMethod tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have path := rvLegacyTagBuffer bounds ordered selected spent unlock locking size same
    passed last regular
  unfold RVLegacyTagBuffer at path
  unfold RVLegacyTagMethod RVTagMethodThrough
  apply RVTagBufferThrough.advance path
  intro ptr w b x d t hx body ready _
  obtain ⟨k, steps, call⟩ := ready.invoke
  exact ⟨k, steps, hx, call, call.pc, call.link, call.slice.1, call.slice.2.1,
    call.slice.2.2, call.value, hx, call.live.held.ready.stream⟩

/-- Block weight and membership supply the same little-endian call. -/
theorem rvLegacyTagMethod_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyTagMethod tx i input hash signature key method (scriptCheck .none coins i tx) :=
  rvLegacyTagMethod (TxLimits.of_weight weight member) ordered selected spent unlock locking
    size same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
