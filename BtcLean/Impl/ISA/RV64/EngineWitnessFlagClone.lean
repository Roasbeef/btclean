import BtcLean.Impl.ISA.RV64.EngineWitnessFlagStrip
import BtcLean.Impl.ISA.RV64.EngineWitnessCloneCopied
import BtcLean.Impl.ISA.RV64.EngineWitnessCloneProgress
import BtcLean.Impl.ISA.RV64.EngineWitnessCloneOutputProgress

/-!
  # The RV64 transaction clone after the script scan

  The caller provides the linked type descriptors and the transaction.
  Each of the four allocation calls has its own scratch choice.

  Checked claims:
  * All pointer and row copies use the selected transaction.
  * The return restores the same signing caller and transaction body.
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

variable {y z : State} {first second third fourth : Memory}

/-- The four replies build the two pointer arrays and the two row
arrays. The checked loops finish before the actual clone return. -/
structure Cloned (tx : Tx) (i : Nat) (hash : List UInt8) (signature : Token) (method : UInt8)
    (u a b y z : State) (first second third fourth : Memory) : Prop where
  /-- These allocations and checked loops connect the request to the return site. -/
  path : ∃ space : TxCopy.Buffers permissions tx.body,
    ∃ c d e g h k l w p r q j,
      CloneLaunch tx.body space first second third a b c d e g h k ∧
      CloneCursor tx.body k l ∧ CloneInput tx.body i a.mem 0 l ∧
      RV64.CheckedTrace space.inputs.grant l w ∧
      CloneInput tx.body i a.mem tx.body.inputs.val.length w 0 ∧
      CloneOutputs tx.body space fourth w p r ∧ CloneFrame a.mem r.mem ∧
      CloneLocal tx.body r.mem ∧
      TxCopy.Prefix a.mem (TxFixture.inputPtr i) TxCopy.inputTable TxCopy.inputRows 96
        tx.body.inputs.val.length r.mem ∧
      RV64.CheckedTrace permissions r q ∧ CloneOutput tx.body i a.mem 0 q ∧
      RV64.CheckedTrace space.outputs.grant q j ∧
      CloneOutput tx.body i a.mem tx.body.outputs.val.length j ∧
      RV64.CheckedTrace permissions j y ∧ y.pc = btcdRV64ShallowCopyTxBase + 628 ∧
      y.regs = j.regs ∧ y.mem = j.mem
  /-- The returned clone preserves the selected body, script and mode. -/
  copy : CloneCopied tx.body i method (u.regs 10) (keyHashCode hash signature.data) a y z

/-- Every combination of allocator scratch memories leads to the same
selected transaction records at the signing caller's return site. -/
theorem Filtered.clone (f : Filtered tx i hash signature method u v t a b)
    (caller : ConstructorCaller m tx.body i input sig (payToPubKeyHashScript hash) segments)
    (site : LegacyHashAt m tx.body i hash signature.data method j s u)
    (cut : SigningCut u v 116)
    (first second third fourth : Memory) :
    ∃ y z, Cloned tx i hash signature method u a b y z first second third fourth := by
  have entry := f.entry
  have layout := signingLayout caller
  obtain ⟨c, d, e, g, h, k, launch⟩ :=
    f.request.launch entry f.types.sizes first second third
  obtain ⟨l, cursor⟩ := launch.cursor entry
  have init := cursor.beginInputs entry launch
  obtain ⟨w, path, inputs⟩ := init.complete entry
  obtain ⟨p, r, outputs, frame, localTx, rows, _⟩ := inputs.finish entry f.types.sizes fourth
  obtain ⟨q, setup, start⟩ := outputs.start entry inputs
  obtain ⟨j, run, full⟩ := start.complete entry
  obtain ⟨y, step, pc, regs, mem⟩ := full.exit entry
  obtain ⟨z, copy⟩ := full.copiedOfLayout entry f.exit cut site caller.loader.selected
    caller.loader.script layout pc regs mem
  exact ⟨y, z, ⟨entry.space, c, d, e, g, h, k, l, w, p, r, q, j, launch, cursor, init,
    path, inputs, outputs, frame, localTx, rows, setup, start, run, full, step, pc, regs, mem⟩,
    copy⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
