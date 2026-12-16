import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireReleaseReturn
import BtcLean.Impl.ISA.Spend.KeyHashLegacyDeferRV64

/-!
  # The RV64 signing callback after the buffer return

  Checked claims:
  * The same private pool takes the measured buffer under the scoped send response.
  * The callback gets the two nil words, complete encoding and original signing method.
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

/-- The measured send request remains available under the same
choices of writer scratch and the actual channel handle. -/
theorem RVDeferThrough.advance
    {P Q : Word → State → State → State → State → State → Prop}
    (path : RVDeferThrough tx i input hash signature key method verdict P)
    (more : ∀ {ptr : Word} {w b x d s : State} {size : hash.length = 20},
      let body := LegacySigning.modified tx.body i
        (LegacyInputs.keyHashScript hash signature.data size) method.toUInt32
      ReleaseRequest x.mem method (Codec.encode body) s →
      P ptr w b x d s → Q ptr w b x d s) :
    RVDeferThrough tx i input hash signature key method verdict Q := by
  unfold RVDeferThrough at path ⊢
  apply RVBodyWrittenThrough.advance path
  intro ptr w b x d v done children
  obtain ⟨s, path, size, sent, rest⟩ := children
  exact ⟨s, path, size, sent, more sent rest⟩

/-- Every choice of send-private stack observes the same channel
transition and both checked returns to the original callback. -/
def RVReleasedThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : Word → State → State → State → State → State → Prop) : Prop :=
  RVDeferThrough tx i input hash signature key method verdict fun ptr w b x d s =>
    ∀ scratch, ∃ t u, Sent scratch s t ∧ CheckedTrace permissions t u ∧
      ∃ size : hash.length = 20,
        let body := LegacySigning.modified tx.body i
          (LegacyInputs.keyHashScript hash signature.data size) method.toUInt32
        EncoderReturned x.mem method (Codec.encode body) u ∧ next ptr w b x d u

/-- The callback sees the original method in its own frame, the exact
body stream and the encoder's nil interface in the return registers. -/
def RVLegacyReleased (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  RVReleasedThrough tx i input hash signature key method verdict fun _ _ _ _ _ u =>
    u.pc = btcdRV64CalcSignatureHashFuncBase + 60 ∧ u.regs 10 = 0 ∧ u.regs 11 = 0 ∧
    (readLE u.mem (u.regs 2 + 56) 4).truncate 32 = method.toUInt32.toBitVec ∧
    ∃ size : hash.length = 20,
      let body := LegacySigning.modified tx.body i
        (LegacyInputs.keyHashScript hash signature.data size) method.toUInt32
      ShaStream.At u.mem hashPtr (Codec.encode body)

/-- After the scoped nonblocking send, both actual returns deliver the
complete signing body and its original method to the callback. -/
theorem rvLegacyReleased (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyReleased tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have path := rvLegacyDefer bounds ordered selected spent unlock locking size same
    passed last regular
  unfold RVLegacyDefer at path
  unfold RVLegacyReleased RVReleasedThrough
  apply RVDeferThrough.advance path
  intro ptr w b x d s hx body req _ scratch
  obtain ⟨t, u, sent, steps, state⟩ := req.finish scratch
  exact ⟨t, u, sent, steps, hx, state, state.pc, state.result.1, state.result.2,
    by rw [state.caller.1, state.slots.tag], hx, state.ready.stream⟩

/-- Block membership and weight suffice for the same callback return. -/
theorem rvLegacyReleased_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyReleased tx i input hash signature key method (scriptCheck .none coins i tx) :=
  rvLegacyReleased (TxLimits.of_weight weight member) ordered selected spent unlock locking
    size same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
