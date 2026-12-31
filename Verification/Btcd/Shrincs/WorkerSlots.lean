import Shrincs.Parallel

/-!
  # Ownership of the worker pool's output row

  The pool gives each job the array at its index and takes it back after
  the callback writes that array.

  Checked claims:
  * `workerSlots` partitions the new row and rejoins it with its final values.
-/

namespace Perennial.ShrincsGo
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd.shrincs
open TxscriptCrypto (ofU8)
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

private theorem indexedSlots (s : GoSlice) (m : Nat) (f : Nat → node) :
    arrayElems (GF := GF) s.ptr ((List.range m).map f) (DFrac.own 1) =
      iprop([∗list] i ∈ List.range m, sliceIndexRef node ((i : Nat) : Int) s ↦ f i) := by
  rw [arrayElems, BigSepL.bigSepL_map]
  apply BigSepL.bigSepL_eq
  intro j i hi
  obtain ⟨h, rfl⟩ := List.getElem?_eq_some_iff.mp hi
  simp only [List.getElem_range, sliceIndexRef]

/-- A freshly allocated row supplies one writable slot per job.
Returning those slots with the results recovers the corresponding row. -/
theorem workerSlots (s : GoSlice) (m : Nat) (N : Nat → List UInt8) :
    (s ↦* List.replicate m (zero_val node) : IProp GF) ⊢
      iprop(([∗list] i ∈ List.range m, sliceIndexRef node ((i : Nat) : Int) s ↦ zero_val node) ∗
        (([∗list] i ∈ List.range m,
            sliceIndexRef node ((i : Nat) : Int) s ↦ (array.mk 16 (ofU8 (N i)) : node)) -∗
          s ↦* nodeRow m N)) := by
  by_cases hm : m = 0
  · subst m
    rw [List.range_zero, List.replicate_zero, show nodeRow 0 N = [] by simp [nodeRow]]
    iintro H
    isplitl []
    · iapply BigSepL.bigSepL_nil.2; iempintro
    iintro -
    iexact H
  rw [ownSlice_unseal]
  unfold ownSliceDef
  iintro (%h | ⟨H, %hcap⟩)
  · have := congrArg List.length h.2
    simp at this
    omega
  icases typedPointsto_not_null_dup _ _ _ $$ H with ⟨H, %hnn⟩
  icases typedPointsto_split _ _ _ $$ H with H
  simp only [TypedPointsto.typedPointstoDef]
  icases H with ⟨%hlen, H⟩
  rw [show List.replicate m (zero_val node) =
      (List.range m).map (fun _ => zero_val node) by simp,
    indexedSlots]
  iframe
  iintro H
  iright
  isplitr []
  swap
  · ipureintro; exact hcap
  iapply typedPointsto_combine _ _ _ hnn
  simp only [TypedPointsto.typedPointstoDef, nodeRow, indexedSlots]
  iframe
  ipureintro
  simp at hlen
  simp [hlen]

end Perennial.ShrincsGo
