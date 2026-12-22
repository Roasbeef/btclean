import BtcLean.Impl.ISA.RV64.VerifyKeyHashEarlier
import BtcLean.Impl.ISA.RV64.VerifyVectorRelease

/-!
  # Framing the lower vectors

  Checked claims:
  * The first two headers and every nonempty byte range they own survive digest replacement.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifyWitness (sp away)
open VerifySequencePool (permissions)

set_option maxRecDepth 65536

open VerifySequenceFixture (live)
variable {signature key : List UInt8} {ptr address array fresh : Word} {x u t : State}
open BtcLean.Impl.ISA.TokenizerImages
variable {a out : State}
open Core.SequencePool (headers)
open BtcLean.Impl.ISA.SpendImages
open Core.StackItems (regionSpan)
open Core.StackItems (withItems restrictFresh Contents)

/-- The first two slots and any owned payloads survive both the
deallocation of the copied key and the replacement stores. -/
theorem Copied.vectorEarlier (run : Copied ptr address array fresh signature key out u)
    (back : Released u t) (done : VectorHashed signature key ptr address array fresh out) :
    Eval.Payload.Initial.Entries permissions live t.mem array 4 [(ptr, signature), (address,
      key)] := by
  obtain ⟨rfl, _, _⟩ := run.kept
  obtain ⟨_, _, _, _, _, _, _, _, stack⟩ := done
  let items := [(ptr, signature), (address, key)]
  obtain ⟨all, owned, slots⟩ := stack.contents
  have own := Core.StackItems.Backed.prefix (items := items) (rest := [(fresh, key)]) owned
  have space := restrictFresh slots (more := withItems live items)
    (fun x h => by
      change withItems live (items ++ [(fresh, key)]) x
      rw [Core.StackItems.withItems_append]
      exact .inl h)
  have holds : Contents out.mem (headers 4) items := by
    intro i hi
    have fit : i < (items ++ [(fresh, key)]).length := by simp; omega
    change Contents out.mem (headers 4) (items ++ [(fresh, key)]) at all
    have original := all i fit
    rw [List.getElem_append_left hi] at original
    exact original
  refine ⟨holds.after (Core.StackItems.headersOfReads ?_) ?_, own, space⟩
  · intro i k fit
    have arr : Span (retained ptr address (headers 4) signature key) (headers 4) 96 :=
      regionSpan _ (by decide)
    have past : DisjointRead (sp + 64) 8 (headers 4) 48 := away (by decide)
    have gap : DisjointRead (headers 4 + 48) 24 (headers 4) 48 := away (by decide)
    change i + k ≤ 48 at fit
    exact run.priorRead back (arr.field i k (by omega)) (past.field i k fit) (gap.field i k fit)
  apply own.protectedReads
  intro a n held apart
  have hp := (space.apart held).storeField 48 24 (by decide)
  exact run.priorRead back (held.mono fun x h => .inl
    (Core.StackItems.mono (fun _ hh => .inl hh) h))
    (apart _ _ (VerifySequenceFixture.kept (by decide))) hp

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
