import BtcLean.Impl.ISA.X86.EngineWitnessFlagStrip
import BtcLean.Impl.ISA.X86.EngineWitnessCloneInput
import BtcLean.Impl.ISA.X86.EngineWitnessCloneOrigin
import BtcLean.Impl.ISA.X86.EngineWitnessCloneRetained
import BtcLean.Impl.ISA.X86.EngineWitnessCloneOutputProgress

/-!
  # The x86-64 transaction clone after the script scan

  The caller provides the linked type descriptors and the transaction.
  Each of the four allocation calls has its own scratch choice.

  Checked claims:
  * All pointer and row copies use the selected transaction.
  * The return restores the same signing caller and transaction body.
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

variable {y z : State} {first second third fourth : Memory}

/-- The four replies build the two pointer arrays and the two row
arrays. The checked loops finish before the actual clone return. -/
structure Cloned (tx : Tx) (i : Nat) (hash : List UInt8) (signature : Token) (method : UInt8)
    (u a b y z : State) (first second third fourth : Memory) : Prop where
  /-- These allocations and checked loops connect the request to the return site. -/
  path : ∃ space : TxCopy.Buffers permissions tx.body,
    ∃ c d e g h k w p r q j,
      CloneLaunch tx.body space first second third b c d e g h ∧
      CloneCursor tx.body h k ∧ CloneInput tx.body i a b 0 k ∧
      X86.CheckedTrace space.inputs.grant k w ∧
      CloneInput tx.body i a b tx.body.inputs.val.length w ∧
      CloneOutputs tx.body space fourth w p r ∧ CloneFrame b.mem r.mem ∧
      CloneLocal tx.body r.mem ∧
      TxCopy.Prefix a.mem (TxFixture.inputPtr i) TxCopy.inputTable TxCopy.inputRows 96
        tx.body.inputs.val.length r.mem ∧
      X86.CheckedTrace permissions r q ∧ CloneOutput tx.body i a b 0 q ∧
      X86.CheckedTrace space.outputs.grant q j ∧
      CloneOutput tx.body i a b tx.body.outputs.val.length j ∧
      X86.CheckedTrace permissions j y ∧ y.pc = btcdAMD64ShallowCopyTxBase + 807 ∧
      y.regs = j.regs ∧ y.fsBase = j.fsBase ∧ y.mem = j.mem
  /-- The clone returns at the selected signing call. -/
  returned : CloneReturn tx.body y z
  /-- The returned clone preserves the selected script and mode. -/
  copy : CloneCopied tx.body i method (u.regs 0) (keyHashCode hash signature.data) a b z
  /-- The original body remains present when the clone returns. -/
  bodyAt : TxFixture.BodyAt z.mem (window 0 + 8) i tx.body

/-- Every combination of allocator scratch memories leads to the same
selected transaction records at the signing caller's return site. -/
theorem Filtered.clone (f : Filtered tx i hash signature method u v t a b)
    (caller : ConstructorCaller m tx.body i input sig (payToPubKeyHashScript hash) segments)
    (site : LegacyHashAt m tx.body i hash signature.data method j s u)
    (cut : SigningCut u v 107) (size : hash.length = 20)
    (first second third fourth : Memory) :
    ∃ y z, Cloned tx i hash signature method u a b y z first second third fourth := by
  have entry := f.entry
  have layout := signingLayout caller
  obtain ⟨c, inputs⟩ := f.request.answer entry f.types first
  obtain ⟨d, e, pair⟩ := inputs.pair entry f.types f.request second
  obtain ⟨g, h, launch⟩ := pair.launch entry f.types f.request third
  obtain ⟨k, cursor⟩ := launch.cursor entry f.request
  have init := cursor.beginInputs (i := i) f.request launch
  obtain ⟨w, path, prior⟩ := init.complete entry f.request
  obtain ⟨p, r, outputs⟩ := prior.outputs entry f.types f.request fourth
  obtain ⟨q, setup, start⟩ := outputs.start entry f.request prior
  obtain ⟨j, run, full⟩ := start.complete entry f.request
  obtain ⟨y, step, pc, regs, tls, mem⟩ := full.exit entry f.request
  obtain ⟨z, ret⟩ := full.deliver entry f.request pc regs mem
  have addr : 0x9000 ≤ (u.regs 0).toNat ∧
      (u.regs 0).toNat + (keyHashCode hash signature.data).length ≤ 0x4070000 := by
    rw [site.extent.1, keyHashCode_length size]
    split <;> decide
  have copy := ret.copied entry f.request full tls mem addr
  have original := copy.bodyAtOfLayout entry f.request f.exit cut site caller.loader.selected
    caller.loader.script layout
  exact ⟨y, z, ⟨entry.space, c, d, e, g, h, k, w, p, r, q, j, launch, cursor, init, path,
    prior, outputs, prior.kept.trans outputs.kept, outputs.fields prior.fields,
    outputs.prefix prior, setup, start, run, full, step, pc, regs, tls, mem⟩, ret, copy, original⟩

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
