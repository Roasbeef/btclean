import BtcLean.Impl.ISA.RV64.EngineWitnessFlagEdits
import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWriter
import BtcLean.Impl.ISA.RV64.EngineWitnessSigningHashState
import BtcLean.Impl.ISA.RV64.EngineWitnessSigningResetReady
import BtcLean.Impl.ISA.RV64.EngineWitnessSigningTableState
import BtcLean.Impl.ISA.RV64.EngineWitnessSigningCallback
import BtcLean.Impl.ISA.RV64.EngineWitnessSigningEncoder
import BtcLean.Impl.ISA.RV64.EngineWitnessSigningPoolMethods
import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireSignerUpper

/-!
  # The RV64 hash writer and serializer callback

  The caller retains the actual legacy mode after each allocator return.
  The next proof can use the same writer, callback and encoder states.

  Checked claims:
  * The writer receives the selected signing bytes.
  * The hash reset and writer lookup lead to the linked encoder.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory State Word readLE)
open Spend SpendImages Tokenizer
open RV64.NewEngine RV64.Execute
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
    SigningWriter tx i hash signature.data method w g x ∧ SigningUpper u.mem x.mem ∧
    Core.Heap.Preserved live old 296 u.mem x.mem ∧
    ∃ d, HashRequest x d ∧ ∀ stack, ∃ h l, HashGrant stack d h ∧ HashState x h ∧
      ResetReturn h l ∧ HashState x l ∧ readLE l.mem (driverSP + 96) 8 = hashPtr ∧
      ∃ p, WriterRequest permissions l p ∧ HashState x p ∧
        ∀ table, ∃ e c r, TableGrant table p e ∧ TableState x e ∧
          CallbackAt tx i hash signature.data method (u.regs 10) e c ∧
          EncoderAt tx i hash signature.data method (u.regs 10) x c r ∧
          PoolImages r.mem ∧ next x c r

/-- The signing call reaches the linked encoder and its pool images
with the original caller frame for every result, hash and table reply. -/
theorem Edited.writer (edited : Edited tx i hash signature method u z w)
    (caller : ConstructorCaller m tx.body i input sig (payToPubKeyHashScript hash) segments)
    (site : LegacyHashAt m tx.body i hash signature.data method j s u)
    (cut : SigningCut u v 116) (f : Filtered tx i hash signature method u v t a b)
    (cloned : Cloned tx i hash signature method u a b y z first second third fourth)
    (size : hash.length = 20)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i))
    {next : State → State → State → Prop}
    (go : ∀ {g x e c r}, SigningWriter tx i hash signature.data method w g x →
      SigningUpper u.mem x.mem → Core.Heap.Preserved live old 296 u.mem x.mem →
      CallbackAt tx i hash signature.data method (u.regs 10) e c →
      EncoderAt tx i hash signature.data method (u.regs 10) x c r → PoolImages r.mem → next x c r) :
    WriterThrough tx i hash signature method u w next := by
  have entry := f.entry
  have exit := f.exit
  have copy := cloned.copy
  have ready := edited.ready
  have layout := signingLayout caller
  have selected := caller.loader.selected
  obtain ⟨k, req⟩ := ready.request site cut exit entry copy
  refine ⟨k, req, ?_⟩
  intro result
  obtain ⟨g, grant⟩ := req.grant result
  have held := grant.held req
  have script := caller.loader.script
  have after := held.preimageOfLayout site cut exit entry copy ready selected script layout
    size regular
  obtain ⟨x, writer⟩ := grant.writerOfLayout site cut exit entry copy ready selected script
    layout size regular req
  have upper := writer.upper cut exit entry copy ready
  have kept := (ready.kept entry copy exit cut).trans writer.held.kept
  obtain ⟨d, ask⟩ := writer.askOfLayout site cut exit entry copy ready layout
  refine ⟨g, x, grant, held, after, writer, upper, kept, d, ask, ?_⟩
  intro stack
  obtain ⟨h, fresh⟩ := ask.grant stack
  have state := fresh.state writer ask
  obtain ⟨l, reset⟩ := fresh.resetReturn state (fresh.caller.1.trans ask.call.2.1)
  have ptr := (reset.slots state).2.2
  have atReset := reset.ready state
  obtain ⟨p, request⟩ := reset.assertion atReset
  have retained := atReset.requested request
  refine ⟨h, l, fresh, state, reset, atReset, ptr, p, request, retained, ?_⟩
  intro table
  obtain ⟨e, reply⟩ := retained.tableGrant request table
  have live := reply.state retained request (request.mem.symm ▸ reset.initial)
    (request.mem.symm ▸ ptr)
  obtain ⟨c, callback⟩ := live.callbackOfLayout reply writer site cut exit entry copy ready
    selected script layout size regular
  obtain ⟨r, enc⟩ := callback.encoderOfLayout live writer site cut exit entry copy ready
    selected script layout size regular
  have pool := enc.imagesOfLayout writer site cut exit entry copy ready layout
  exact ⟨e, c, r, reply, live, callback, enc, pool,
    go writer upper kept callback enc pool⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
