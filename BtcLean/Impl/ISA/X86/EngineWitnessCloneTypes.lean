import BtcLean.Impl.ISA.X86.EngineWitnessCloneFrame
import BtcLean.Impl.ISA.TxTypeInfo

/-!
  # Four x86-64 transaction descriptors at the first request

  Checked claims:
  * All four width and pointer-prefix pairs follow from the
    linked descriptors, and the reached first request has a response.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

/-- The mapped input and output types and their pointer descriptors
give every element width and pointer prefix used by the allocator. -/
theorem CloneTypes.installed (images : RV64.EngineWitness.Segment.Installed m signingImages) :
    CloneTypes m := by
  have inp := TxTypeInfo.amd64Input (images.mapped (i := 6) rfl) (images.mapped (i := 2) rfl)
  have out := TxTypeInfo.amd64Output (images.mapped (i := 5) rfl) (images.mapped (i := 3) rfl)
  intro site
  cases site with
  | inPtrs => exact ⟨inp.pointerSize, inp.pointerPrefix⟩
  | outPtrs => exact ⟨out.pointerSize, out.pointerPrefix⟩
  | inputs => exact ⟨inp.size, inp.ptrs⟩
  | outputs => exact ⟨out.size, out.ptrs⟩

/-- The allocator observes the same stack guard after the frame
setup and any previously framed responses. -/
theorem CloneRequest.guard (entry : CloneAt body i method ptr code t a)
    (start : CloneRequest body a b) (frame : CloneFrame b.mem heap) :
    readLE heap (0x6000 + 16) 8 = 0x7000 :=
  (start.kept frame _ _ (RV64.EngineWitness.low (by decide))
    (separate (by decide) (by decide) (by decide))).trans entry.guard

/-- The input pointer table request uses this transaction's count
and the linked eight-byte pointer descriptor. -/
theorem CloneRequest.answer (entry : CloneAt body i method ptr code t a)
    (sizes : CloneTypes a.mem) (start : CloneRequest body a b) (scratch : Memory) :
    ∃ c, CloneReply .inPtrs body.inputs.val.length entry.space.inputPointers scratch b c :=
  answerClone start.ask ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩ entry.space.inputPointers
    entry.tx.limits.inputs (sizes.after (start.kept .initial)) (start.guard entry .initial) scratch

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
