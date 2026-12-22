import BtcLean.Impl.ISA.RV64.EngineWitnessFlagWriter
import BtcLean.Impl.ISA.RV64.EngineWitnessSigningReceiveState
import BtcLean.Impl.ISA.RV64.EngineWitnessSigningScratchState
import BtcLean.Impl.ISA.RV64.EngineWitnessSigningBodyEntry

/-!
  # The RV64 serializer body entry after the checked callback

  The serializer receives the selected transaction and mode byte.
  The caller supplies separate receive and allocation replies.

  Checked claims:
  * The linked serializer enters with the original operands.
  * The encoder returns each scratch reply to the same call.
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

/-- The pool receive and fallback allocation run before the call that
will serialize this edited transaction. The replies have independent
scratch memories. -/
def EncoderThrough (tx : Tx) (i : Nat) (hash : List UInt8) (signature : Token)
    (method : UInt8) (u x r : State) (next : State → State → State → Prop) : Prop :=
  ∃ k, ReceiveAt method r k ∧ ∀ receive, ∃ h p, Received receive k h ∧ ScratchCall h p ∧
    ∀ stack, ∃ g q, ScratchGrant stack p g ∧ ScratchAt method k g ∧
      SerializerBody x.mem tx i hash signature.data method (u.regs 10) g q ∧
      next x g q

/-- Both pool replies preserve the original signing call through
the linked body serializer on the same edited transaction. -/
theorem Edited.body (edited : Edited tx i hash signature method u z w)
    (caller : ConstructorCaller m tx.body i input sig (payToPubKeyHashScript hash) segments)
    (site : LegacyHashAt m tx.body i hash signature.data method j s u)
    (cut : SigningCut u v 116) (f : Filtered tx i hash signature method u v t a b)
    (cloned : Cloned tx i hash signature method u a b y z first second third fourth)
    (size : hash.length = 20)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i))
    {next : State → State → State → Prop}
    (go : ∀ {x g q p stack},
      SigningUpper u.mem x.mem → Core.Heap.Preserved live old 296 u.mem x.mem →
      ScratchGrant stack p g →
      SerializerBody x.mem tx i hash signature.data method (u.regs 10) g q →
      next x g q) :
    WriterThrough tx i hash signature method u w fun x _ r =>
      EncoderThrough tx i hash signature method u x r next := by
  apply edited.writer caller site cut f cloned size regular
  intro out x e c r writer upper kept callback enc pool
  have entry := f.entry
  have exit := f.exit
  have copy := cloned.copy
  have ready := edited.ready
  obtain ⟨k, invoke⟩ := enc.request pool
  have tail := writer.held.kept.trans enc.state.frame.kept
  have support := entry.stack.after (copy.kept.kept.trans (ready.frame.kept.trans tail))
  have runtime := site.runtime.after ((ready.kept entry copy exit cut).trans tail)
  have ask := invoke.state enc pool support runtime
  refine ⟨k, ask, ?_⟩
  intro receive
  obtain ⟨h, p, reply, call, replies⟩ := ask.allocate receive
  refine ⟨h, p, reply, call, ?_⟩
  intro stack
  obtain ⟨g, grant, state⟩ := replies stack
  obtain ⟨q, body⟩ := state.enter enc ask entry.space site.extent.1
  exact ⟨g, q, grant, state, body, go upper kept grant body⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
