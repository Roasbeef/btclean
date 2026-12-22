import BtcLean.Impl.ISA.RV64.EngineWitnessFlagWire
import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireMessage
import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireReleaseReturn
import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireTagMethod
import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireTagReady
import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireTagWriter
import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireDeferSent
import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireTagEntry

/-!
  # The RV64 release and final mode word

  The serializer returns before the original signing caller appends
  the full method, including the high bits.

  Checked claims:
  * The checked release keeps the previously serialized transaction.
  * The next write completes the selected legacy preimage.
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

variable {x z : State}

/-- The release and tag writes belong to the body that just finished.
The tag is the complete four-byte little-endian signing method. -/
def TagThrough (tx : Tx) (i : Nat) (hash : List UInt8) (signature : Token) (method : UInt8)
    (x z : State) (next : State → Prop) : Prop :=
  ∃ size : hash.length = 20,
    let body := LegacySigning.modified tx.body i
      (LegacyInputs.keyHashScript hash signature.data size) method.toUInt32
    let prior := Codec.encode body
    let link := btcdRV64BinaryWriteBase + 134
    ∃ s, RV64.CheckedTrace permissions z s ∧ ReleaseRequest x.mem method prior s ∧
      ∀ release, ∃ d e f k, Sent release s d ∧ RV64.CheckedTrace permissions d e ∧
        EncoderReturned x.mem method prior e ∧
        RV64.CheckedTrace permissions e f ∧ TagEntry x.mem method prior f ∧
        RV64.CheckedTrace permissions f k ∧ k.regs 11 = readLE f.mem (f.regs 14) 8 ∧
        TagRequest x.mem method prior k ∧
        ∀ stack, ∃ g h t, TagGrant stack k g ∧ TagReady x.mem method prior g ∧
          RV64.CheckedTrace permissions g h ∧ TagMethod x.mem method prior h ∧
          RV64.CheckedTrace permissions h t ∧ TagWriter x.mem method prior t ∧
          ShaWriteRequest link prior (Codec.encode method.toUInt32) t ∧
          ∀ scratch, ∃ p v, ShaWriteGrant scratch link prior (Codec.encode method.toUInt32) t p ∧
            RV64.CheckedTrace permissions p v ∧
            MessageReady x.mem (Sighash.legacyPreimage (keyHashCode hash signature.data)
              tx.body i method.toUInt32) v ∧ next v

/-- Releasing the serializer and writing the original mode produces
exactly the legacy preimage for the selected transaction. -/
theorem writeTag {ptr : Word}
    (done : BodyReturned x.mem tx i hash signature.data method ptr z)
    (bounds : TxLimits tx.body) (valid : i < tx.body.inputs.val.length)
    (size : hash.length = 20)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i))
    {next : State → Prop}
    (go : ∀ {v}, MessageReady x.mem (Sighash.legacyPreimage (keyHashCode hash signature.data)
      tx.body i method.toUInt32) v → next v) :
    TagThrough tx i hash signature method x z next := by
  obtain ⟨_, first, call⟩ := done.release
  obtain ⟨_, second, state⟩ := call.enter
  obtain ⟨s, last, req⟩ := state.request
  refine ⟨size, s, first.trans (second.trans last), req, ?_⟩
  intro release
  obtain ⟨d, e, sent, steps, returned⟩ := req.finish release
  obtain ⟨f, start, entry⟩ := returned.tag
  obtain ⟨k, send, ask, count⟩ := entry.request
  refine ⟨d, e, f, k, sent, steps, returned, start, entry, send, count, ask, ?_⟩
  intro stack
  obtain ⟨g, grant⟩ := ask.grant stack
  have ready := grant.resumeAt ask
  obtain ⟨h, run, invoke⟩ := ready.invoke
  obtain ⟨t, put, writer⟩ := invoke.emit
  have request := writer.request (signingMethodRoom bounds size)
  refine ⟨g, h, t, grant, ready, run, invoke, put, writer, request, ?_⟩
  intro scratch
  obtain ⟨p, reply⟩ := request.grant scratch
  obtain ⟨v, path, final⟩ := writer.message size valid regular reply
  exact ⟨p, v, reply, path, final, go final⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
