import BtcLean.Impl.ISA.X86.EngineWitnessFlagWire
import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireMessage
import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireReleaseReturn
import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireTagMethod
import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireTagReady
import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireTagWriter
import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireDeferRequest
import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireTagCall

/-!
  # The x86-64 release and final mode word

  The serializer returns before the original signing caller appends
  the full method, including the high bits.

  Checked claims:
  * The checked release keeps the previously serialized transaction.
  * The next write completes the selected legacy preimage.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE)
open Spend SpendImages Tokenizer
open RV64.EngineWitness (Segment live old window separate outside interval)
open X86.NewEngine X86.Execute
open KeyHash
open BtcLean.Script
open BtcLean.Serialize

set_option maxRecDepth 65536

variable {i : Nat} {signature : Script.Token} {method : UInt8} {flags : Script.Flags}
  {m : Memory} {a b j s t u v : State} {sig hash : List UInt8} {input : TxIn} {tx : Tx}

variable {q z : State}

/-- Both checked returns from the encoder lead to the measured type
query and the complete four-byte little-endian signing method. -/
def TagThrough (tx : Tx) (i : Nat) (hash : List UInt8) (signature : Token) (method : UInt8)
    (ptr : Word) (q z : State) (next : State → Prop) : Prop :=
  ∃ done : BodyReturned tx i hash signature.data method ptr q z,
    let access := hashAccess done.ctx.space.outputs.grant
    let prior := Codec.encode done.ctx.effective
    let link := btcdAMD64BinaryWriteBase + 215
    ∃ s k, X86.CheckedTrace access z s ∧ ReleaseEntry q.mem method prior s ∧
      X86.CheckedTrace access s k ∧ ReleaseRequest q.mem method prior k ∧ k.fsBase = z.fsBase ∧
      ∀ release, ∃ d e f h l m n a, Sent access release k d ∧ X86.Returns access d (· = e) ∧
        X86.Returns access e (· = f) ∧ EncoderReturned q.mem method prior f ∧
        f.fsBase = k.fsBase ∧ X86.CheckedTrace access f h ∧ TagEntry q.mem method prior h ∧
        h.fsBase = f.fsBase ∧ X86.CheckedTrace access h l ∧ TagSize q.mem method prior l ∧
        X86.CheckedTrace access l m ∧ X86.Returns access m (· = n) ∧
        TagMeasured q.mem method prior n ∧ X86.CheckedTrace access n a ∧
        TagRequest q.mem method prior a ∧ a.fsBase = h.fsBase ∧
        ∀ stack, ∃ b c g o p t, TagGrant access stack a b ∧ TagReady q.mem access method prior b ∧
          b.fsBase = a.fsBase ∧ X86.CheckedTrace access b c ∧
          TagMethod q.mem access method prior c ∧
          c.fsBase = b.fsBase ∧ X86.CheckedTrace access c g ∧ X86.Returns access g (· = o) ∧
          X86.Returns access o (· = p) ∧ X86.CheckedTrace access p t ∧
          TagWriter q.mem access method prior t ∧ t.fsBase = c.fsBase ∧
          ShaWriteRequest access link prior (Codec.encode method.toUInt32) t ∧
          ∀ scratch, ∃ y r v, ShaWriteGrant scratch link prior (Codec.encode method.toUInt32) t y ∧
            X86.Returns access y (· = r) ∧ X86.Returns access r (· = v) ∧
            MessageReady q.mem (Sighash.legacyPreimage (keyHashCode hash signature.data)
              tx.body i method.toUInt32) v ∧ v.fsBase = t.fsBase ∧ next v

/-- The checked release, type lookup and writer return produce exactly
the legacy preimage without changing the verifier's thread-local base. -/
theorem writeTag {ptr : Word}
    (done : BodyReturned tx i hash signature.data method ptr q z)
    (code : PatternCode q.mem) (frame : SignerFrame u q) (valid : i < tx.body.inputs.val.length)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i))
    {next : State → Prop}
    (go : ∀ {v}, MessageReady q.mem (Sighash.legacyPreimage (keyHashCode hash signature.data)
      tx.body i method.toUInt32) v → SignerFrame u v → next v) :
    TagThrough tx i hash signature method ptr q z next := by
  have space := done.ctx.space
  have prev := wirePrior space
  obtain ⟨s, path, entry, fs⟩ := done.enter code
  obtain ⟨_, start, active, seg⟩ := entry.start prev
  obtain ⟨k, call, sent, tls⟩ := active.request prev
  have fs0 := tls.trans (seg.trans fs)
  refine ⟨done, s, k, path, entry, start.trans call, sent, fs0, ?_⟩
  intro release
  obtain ⟨d, e, f, grant, back, ret, returned, fs1⟩ := sent.finish space release
  obtain ⟨h, load, tag, fs2⟩ := returned.tagCall prev
  obtain ⟨l, ask, query, low⟩ := tag.query space
  obtain ⟨m, n, jump, pop, measured, held⟩ := query.measure space
  obtain ⟨a, invoke, req, restored⟩ := measured.request space
  have fs3 := restored.trans (held.trans low)
  refine ⟨d, e, f, h, l, m, n, a, grant, back, ret, returned, fs1, load, tag, fs2, ask, query,
    jump, pop, measured, invoke, req, fs3, ?_⟩
  intro stack
  obtain ⟨b, buf⟩ := req.grant prev stack
  obtain ⟨ready, fs4⟩ := buf.resumeAt req
  obtain ⟨c, run, methodCall, fs5⟩ := ready.invoke space
  obtain ⟨g, o, p, t, put, leave, again, step, writer, fs6⟩ := methodCall.write space
  have request := writer.request space done.methodRoom
  refine ⟨b, c, g, o, p, t, buf, ready, fs4, run, methodCall, fs5, put, leave, again, step,
    writer, fs6, request, ?_⟩
  intro scratch
  obtain ⟨y, reply⟩ := request.grant scratch
  obtain ⟨r, v, exit, finish, final, fs7⟩ := writer.message done valid regular reply
  have same : v.fsBase = q.fsBase := by
    rw [fs7, fs6, fs5, fs4, fs3, fs2, fs1, fs0, done.caller.2.2.2.1]
  exact ⟨y, r, v, reply, exit, finish, final, fs7,
    go final (frame.during final.data.history (by decide) same)⟩

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
