import BtcLean.Impl.ISA.X86.EngineWitnessFlagEdits
import BtcLean.Impl.ISA.X86.EngineWitnessSigningWriter
import BtcLean.Impl.ISA.X86.EngineWitnessSigningHashState
import BtcLean.Impl.ISA.X86.EngineWitnessSigningResetReady
import BtcLean.Impl.ISA.X86.EngineWitnessSigningTableState
import BtcLean.Impl.ISA.X86.EngineWitnessSigningCallback
import BtcLean.Impl.ISA.X86.EngineWitnessSigningEncoder
import BtcLean.Impl.ISA.X86.EngineWitnessSigningPoolMethods
import BtcLean.Impl.ISA.X86.EngineWitnessSigningAssertion
import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireSignerFrame

/-!
  # The x86-64 hash writer and serializer callback

  The caller retains the actual legacy mode after each allocator return.
  The next proof can use the same writer, callback and encoder states.

  Checked claims:
  * The writer receives the selected signing bytes.
  * The hash reset and writer lookup lead to the linked encoder.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE)
open Spend SpendImages Tokenizer
open RV64.EngineWitness (Segment live old window separate outside interval)
open X86.NewEngine X86.Execute
open KeyHash
open BtcLean.Script

set_option maxRecDepth 65536

variable {i : Nat} {signature : Script.Token} {method : UInt8} {flags : Script.Flags}
  {m : Memory} {a b j s t u v : State} {sig hash : List UInt8} {input : TxIn} {tx : Tx}

variable {y z w : State} {first second third fourth : Memory}

/-- The result allocation, hash reset, writer lookup and callback are
linked to one signing call, including every permitted private stack. -/
def WriterThrough (tx : Tx) (i : Nat) (hash : List UInt8) (signature : Token) (method : UInt8)
    (u w : State) (next : State → State → State → Prop) : Prop :=
  ∃ k, SigningRequest w k ∧ ∀ result, ∃ g x, SigningGrant result k g ∧
    SigningHeld w.mem g.mem ∧ SigningPreimage tx i hash signature.data method g.mem ∧
    SigningWriter tx i hash signature.data method w g x ∧ SignerFrame u x ∧
    ∃ d, HashRequest x d ∧ ∀ stack, ∃ h l, HashGrant stack d h ∧ HashState x h ∧
      ResetReturn h l ∧ HashState x l ∧ readLE l.mem (driverSP + 96) 8 = hashPtr ∧
      ∃ p, WriterRequest l p ∧
        ∀ table, ∃ e c r, WriterGrant table p e ∧ TableState x e ∧
          SigningCallback tx i hash signature.data method x e c ∧
          SigningEncoder tx i hash signature.data method x c r ∧
          PoolImages r.mem ∧ next x c r

/-- The signing call reaches the linked encoder and its pool images
with the original caller frame for every result, hash and table reply. -/
theorem Edited.writer (edited : Edited tx i hash signature method u z w)
    (caller : ConstructorCaller m tx.body i input sig (payToPubKeyHashScript hash) segments)
    (site : LegacyHashAt m tx.body i hash signature.data method j s u)
    (cut : SigningCut u v 107) (f : Filtered tx i hash signature method u v t a b)
    (cloned : Cloned tx i hash signature method u a b y z first second third fourth)
    (size : hash.length = 20)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i))
    {next : State → State → State → Prop}
    (go : ∀ {k g x e c r result}, SigningGrant result k g →
      SigningWriter tx i hash signature.data method w g x →
      SignerFrame u x →
      SigningCallback tx i hash signature.data method x e c →
      SigningEncoder tx i hash signature.data method x c r → PoolImages r.mem → next x c r) :
    WriterThrough tx i hash signature method u w next := by
  have entry := f.entry
  have exit := f.exit
  have copy := cloned.copy
  have ready := edited.ready
  have layout := signingLayout caller
  have selected := caller.loader.selected
  have start := f.request
  have image := signingCode layout.digest (signingInstalledIn layout.verifier)
  have resources := image.after (site.kept.trans (entry.call.kept exit cut))
  obtain ⟨k, req⟩ := ready.request entry start copy resources
  have script := caller.loader.script
  subst sig
  refine ⟨k, req, ?_⟩
  intro result
  obtain ⟨g, grant⟩ := req.grant result
  have held := grant.held req
  have after := held.preimageOfLayout site cut exit entry start copy ready selected layout
    size regular
  obtain ⟨x, writer⟩ := grant.writerOfLayout site cut exit entry start copy ready selected
    layout size regular req
  have frame := writer.signer cut exit entry start copy ready req grant
  obtain ⟨d, ask⟩ := writer.askOfLayout site cut exit entry start copy ready layout
  refine ⟨g, x, grant, held, after, writer, frame, d, ask, ?_⟩
  intro stack
  obtain ⟨h, fresh⟩ := ask.grant stack
  have state := fresh.state writer ask
  obtain ⟨l, reset⟩ := fresh.resetReturn state
  obtain ⟨atReset, ptr⟩ := reset.ready state
  obtain ⟨p, request⟩ := reset.assertion atReset
  refine ⟨h, l, fresh, state, reset, atReset, ptr, p, request, ?_⟩
  intro table
  obtain ⟨e, reply⟩ := request.grant table
  have live := reply.state reset atReset ptr request
  obtain ⟨c, callback⟩ := reply.invokeOfLayout live writer site cut exit entry start copy ready
    selected layout size regular
  obtain ⟨r, enc⟩ := callback.encoderOfLayout writer site cut exit entry start copy ready
    selected layout size regular
  have pool := enc.imagesOfLayout writer site cut exit entry start copy ready layout
  exact ⟨e, c, r, reply, live, callback, enc, pool,
    go grant writer frame callback enc pool⟩

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
