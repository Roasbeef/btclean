import BtcLean.Impl.ISA.RV64.EngineWitnessFlagBody
import BtcLean.Impl.ISA.RV64.EngineWitnessSigningCompactInput
import BtcLean.Impl.ISA.RV64.EngineWitnessSigningCountAt
import BtcLean.Impl.ISA.RV64.EngineWitnessSigningStreamWritten
import BtcLean.Impl.ISA.RV64.EngineWitnessSigningVersionAt
import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireLockUpdate
import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireOutputEnd
import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireOutputSent
import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireOutputWalk
import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireWalk

/-!
  # The RV64 selected transaction serializer

  The counts and row walks follow the vector headers left by the
  checked mode edits. No particular transaction shape is required.

  Checked claims:
  * All selected inputs and outputs reach the byte writer.
  * The lock-time update returns to the encoder with the complete body.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory State Word readLE)
open Spend SpendImages Tokenizer
open RV64.NewEngine RV64.Execute
open KeyHash
open BtcLean.Script
open BtcLean.Serialize

set_option maxRecDepth 65536

variable {i : Nat} {signature : Script.Token} {method : UInt8} {flags : Script.Flags}
  {m : Memory} {a b j s t u v : State} {sig hash : List UInt8} {input : TxIn} {tx : Tx}

variable {x g p q : State} {stack : Memory}

/-- The serializer writes the version, both counts, every selected
record and the lock time. All service replies and per-row choices
remain universal. -/
def WireThrough (tx : Tx) (i : Nat) (hash : List UInt8) (signature : Token) (method : UInt8)
    (ptr : Word) (x q : State) (next : State → Prop) : Prop :=
  let version := Codec.encode tx.body.version
  ∃ d, VersionAt x.mem method tx.body.version q d ∧
    ShaWriteRequest (btcdRV64TxEncodeBodyBase + 136) [] version d ∧
    ∀ initial, ∃ l c, ShaWriteGrant initial (btcdRV64TxEncodeBodyBase + 136) [] version d l ∧
      VersionWritten x.mem method tx.body.version d l ∧
      InputCountCall (inputCount tx.body method) l c ∧
      WireBody x.mem tx i hash signature.data method ptr c.mem ∧
      WireWriter c.mem version ∧
      ∀ inputCountStack, ∃ y, CompactUpdate inputCountStack version inputCountSP
          (btcdRV64TxEncodeBodyBase + 258) (inputCount tx.body method) c y ∧
        WireBody x.mem tx i hash signature.data method ptr y.mem ∧
        WireWriter y.mem (countStream tx.body method) ∧
        ∃ a, RV64.CheckedTrace permissions y a ∧
          InputCursor x.mem tx i hash signature.data method ptr 0 a ∧
          ∀ inputs, ∃ b, InputWalk x.mem tx i hash signature.data method ptr inputs 0 a b ∧
            InputsComplete x.mem tx i hash signature.data method ptr b ∧
            ∀ outputCountStack, ∃ e f,
              OutputCountSent x.mem tx i hash signature.data method ptr outputCountStack b e ∧
              RV64.CheckedTrace permissions e f ∧
              OutputCursor x.mem tx i hash signature.data method ptr 0 f ∧
              ∀ outputs, ∃ h, OutputWalk x.mem tx i hash signature.data method ptr outputs 0 f h ∧
                OutputsComplete x.mem tx i hash signature.data method ptr h ∧
                ∀ last, ∃ z, BodyUpdate x.mem tx i hash signature.data method ptr last h z ∧
                  BodyReturned x.mem tx i hash signature.data method ptr z ∧ next z

/-- The linked serializer consumes the selected edited body through
its final lock-time write under every permitted writer reply. -/
theorem writeBody {ptr : Word}
    (body : SerializerBody x.mem tx i hash signature.data method ptr g q)
    (grant : ScratchGrant stack p g)
    (bounds : TxLimits tx.body)
    {next : State → Prop}
    (go : ∀ {z}, BodyReturned x.mem tx i hash signature.data method ptr z → next z) :
    WireThrough tx i hash signature method ptr x q next := by
  obtain ⟨d, request⟩ := body.version grant
  refine ⟨d, request, request.request, ?_⟩
  intro initial
  obtain ⟨l, reply, written⟩ := request.written initial
  have data := written.data body request bounds
  obtain ⟨c, count⟩ := written.countCall data
  have ready := count.ready written grant
  have ctx := count.context written body bounds data
  refine ⟨l, c, reply, written, count, ctx, ready, ?_⟩
  intro inputCountStack
  obtain ⟨y, update, after, live⟩ := count.transmit ctx bounds ready inputCountStack
  obtain ⟨a, start, cursor⟩ := update.startInputs after live
  refine ⟨y, update, after, live, a, start, cursor, ?_⟩
  intro inputs
  obtain ⟨b, inputWalk, consumed⟩ := cursor.walk (Nat.zero_le _) inputs
  refine ⟨b, inputWalk, consumed, ?_⟩
  intro outputCountStack
  obtain ⟨e, sent⟩ := consumed.transmit outputCountStack
  obtain ⟨f, step, output⟩ := sent.start
  refine ⟨e, f, sent, step, output, ?_⟩
  intro outputs
  obtain ⟨h, outputWalk, complete⟩ := output.walk (Nat.zero_le _) outputs
  refine ⟨h, outputWalk, complete, ?_⟩
  intro last
  obtain ⟨z, result, done⟩ := complete.transmit last
  exact ⟨z, result, done, go done⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
