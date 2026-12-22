import BtcLean.Impl.ISA.X86.EngineWitnessFlagWriter
import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireSignerHistory
import BtcLean.Impl.ISA.X86.EngineWitnessSigningReceiveState
import BtcLean.Impl.ISA.X86.EngineWitnessSigningReceiveReady
import BtcLean.Impl.ISA.X86.EngineWitnessSigningBodyMessage

/-!
  # The x86-64 serializer body entry after the checked callback

  The serializer receives the selected transaction and mode byte.
  The caller supplies separate receive and allocation replies.

  Checked claims:
  * The linked serializer enters with the original operands.
  * The encoder returns each scratch reply to the same call.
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

/-- The pool receive and fallback allocation run before the call that
will serialize this edited transaction. The replies have independent
scratch memories. -/
def EncoderThrough (tx : Tx) (i : Nat) (hash : List UInt8) (signature : Token)
    (method : UInt8) (u x r : State) (next : State → State → State → Prop) : Prop :=
  ∃ k, ReceiveAt method r k ∧ ∀ receive, ∃ h p, Received receive k h ∧ ScratchCall h p ∧
    ∀ stack, ∃ g q, ScratchGrant stack p g ∧ ScratchAt method k g ∧
      SerializerAt tx i hash signature.data method (u.regs 0) x g q ∧
      TxCopy.Buffers permissions tx.body ∧ next x g q

/-- Both pool replies preserve the original signing call through
the linked body serializer on the same edited transaction. -/
theorem Edited.body (edited : Edited tx i hash signature method u z w)
    (caller : ConstructorCaller m tx.body i input sig (payToPubKeyHashScript hash) segments)
    (site : LegacyHashAt m tx.body i hash signature.data method j s u)
    (cut : SigningCut u v 107) (f : Filtered tx i hash signature method u v t a b)
    (cloned : Cloned tx i hash signature method u a b y z first second third fourth)
    (size : hash.length = 20)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i))
    {next : State → State → State → Prop}
    (go : ∀ {d out x g q result}, SigningGrant result d out → SignerFrame u q →
      SerializerAt tx i hash signature.data method (u.regs 0) x g q →
      TxCopy.Buffers permissions tx.body → next x g q) :
    WriterThrough tx i hash signature method u w fun x _ r =>
      EncoderThrough tx i hash signature method u x r next := by
  apply edited.writer caller site cut f cloned size regular
  intro d out x e c r result original writer frame callback enc pool
  have entry := f.entry
  have exit := f.exit
  have copy := cloned.copy
  have ready := edited.ready
  obtain ⟨k, invoke⟩ := enc.request
  have layout := signingLayout caller
  have script := caller.loader.script
  subst sig
  have images := invoke.codeOfLayout enc writer site cut exit entry f.request copy ready layout
  have ask := invoke.state enc pool images
  refine ⟨k, ask, ?_⟩
  intro receive
  obtain ⟨h, p, reply, call, replies⟩ := ask.allocate receive
  refine ⟨h, p, reply, call, ?_⟩
  intro stack
  obtain ⟨g, grant, state⟩ := replies stack
  obtain ⟨q, enter⟩ := state.invoke
  have saved := (enter.frame state ask).total enc.frame
  have data := saved.serializerDataOfLayout writer site cut exit entry f.request copy ready
    caller.loader.selected layout
  have body := enter.state state ask enc callback data
  have fs : q.fsBase = x.fsBase := by
    rw [body.call.caller.2.2.2.1, state.caller.2.2.2.1, ask.call.caller.2.2.2.1,
      enc.call.caller.2.2.2.1, callback.call.caller.2.2.2.1]
  exact ⟨g, q, grant, state, body, entry.space,
    go original (frame.during body.frame (by decide) fs) body entry.space⟩

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
