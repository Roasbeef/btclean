import BtcLean.Impl.ISA.RV64.EngineWitnessCloneFrame

/-!
  # The four type-size reads at the transaction copy

  The response needs only the stride of each element. Keep this
  condition on the incoming memory separate from the argument and
  return-link proofs, which are supplied by the checked caller.

  Checked claims:
  * Protected reads carry the same four type sizes into each call.
  * The first site has a reply under the original permissions and
    its separate count bound, regardless of private scratch.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

/-- The four type descriptors in one transaction-copy invocation
give the exact strides for each table and each record array. -/
def CloneTypes (m : Memory) : Prop :=
  ∀ site : CloneArray, readLE m site.kind 8 = word site.width

/-- Live descriptor size words are disjoint from every helper frame. -/
theorem CloneTypes.after (sizes : CloneTypes m) (keep : Core.Heap.Preserved live old 296 m heap) :
    CloneTypes heap := by
  intro site
  exact (keep _ _ (high (by cases site <;> decide) (by cases site <;> decide))
    (separate (by decide) (by cases site <;> decide) (by cases site <;> decide))).trans (sizes site)

/-- The first allocation sees the input-pointer stride and the
original transaction's input count before installing its table. -/
theorem CloneReserve.answer (entry : CloneAt body i method ptr code t c)
    (sizes : CloneTypes c.mem) (first : CloneReserve body.inputs.val.length c a)
    (scratch : Memory) :
    ∃ b, CloneReply .inPtrs body.inputs.val.length entry.space.inputPointers scratch a b := by
  refine answerClone (site := .inPtrs) first.request ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩
    entry.space.inputPointers entry.tx.limits.inputs (sizes.after first.kept.kept _) ?_ scratch
  exact (first.frame _ _ (separate (by decide) (by decide) (by decide))).trans entry.guard

/-- The same protected guard applies at every later allocator site. -/
theorem CloneFrame.guard (frame : CloneFrame c.mem m) (entry : CloneAt body i method ptr code t c) :
    readLE m (0x6000 + 16) 8 = 0x7000 :=
  (frame.1 _ _ (readable (by decide))
    (separate (by decide) (by decide) (by decide))).trans entry.guard

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
