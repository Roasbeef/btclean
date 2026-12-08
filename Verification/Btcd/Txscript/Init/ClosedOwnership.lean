import Txscript.Init.SpendPath
import Iris.Instances.IProp.Instance

/-!
  # Closed entailments of owned state are false

  A closed entailment `⊢ P` says that `P` holds at every resource, the unit
  resource included. Ghost ownership `iOwn γ v` holds at a resource only when
  that resource includes the singleton at `γ`, which the unit does not, so
  `⊢ iOwn γ v` is false (`iOwn_closed_false`). A heap points-to, read-only or
  not, is such an ownership, and so is every package fact that mentions one.

  Before this module, the top-level Go-source theorems took the package
  state as a closed hypothesis: `ExecHyps.globals : ⊢ SpendPathGlobals GF
  state`. `spendPathGlobals_closed_false` shows that no value of that type
  exists, so `ExecHyps` was empty and every theorem assuming it held
  vacuously (finding 42 in `Verification/Btcd/findings.md`). The same shape
  was in `SigDeps.globals`, `TapSigDeps.globals`, `SigDepsResidual.globals`,
  the package-state fields of the cryptographic hypotheses and about thirty
  theorem hypotheses.

  The rule that replaces it: a fact about package state is a precondition of
  the triples that read it (a package fact, `Init/PkgFact.lean`), and the
  top-level theorems take `SpendPathGlobals GF S` in their precondition,
  which `wpSpendPathInit` establishes. A closed hypothesis is only allowed
  for a pure fact, a Hoare triple, or a proposition with no ownership in it
  (the read-only points-to of a variable of a field-less struct type, such
  as `binary.LittleEndian`, is the pure fact that its address is not null).
  This module keeps the refutation checked as lemmas a reviewer can cite
  when a closed hypothesis about owned state is proposed again. The
  regression check is `ClosedOwnershipCheck.lean` at the top of
  `Verification/Btcd/`: `lake build GoProof` fails if a declaration of the Go
  proofs takes such a hypothesis outside its allowlist.

  Checked claims:
  * `iOwn_closed_false`: a closed entailment of a ghost ownership `iOwn γ v`
    gives `False`.
  * `iface_typed_heap`: an interface value's read-only points-to entails
    the heap points-to, an `iOwn`.
  * `spendPathGlobals_closed_false`: a closed entailment of
    `SpendPathGlobals GF S` gives `False`.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode OFE CMRA UCMRA
open github_com.btcsuite.btcd github_com.btcsuite.btcd.txscript.v2.internal

namespace TxscriptInit

section
variable {GF : BundledGFunctors} {F} [RFunctorContractive F] [E : ElemG GF F]

/-- No ghost ownership `iOwn γ v` holds as a closed entailment: at the unit resource the
singleton at `γ` would have to be included in the empty map. -/
theorem iOwn_closed_false {γ : GName} {v : F.ap (IProp GF)}
    (h : ⊢ iOwn (GF := GF) γ v) : False := by
  have hx := h 0 ⟨UCMRA.unit, unit_validN⟩ trivial
  obtain ⟨c, hc⟩ := hx
  have h2 := hc E.τ γ
  simp [iSingleton, CMRA.op, optionOp, UCMRA.unit, GenMap.singleton_map_in] at h2
  rw [GenMap.empty_map_lookup] at h2
  split at h2 <;> first | exact h2 | simp at h2 | simp_all

end

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [errors.errorString.TypeAssumptions]

/-- An interface value's read-only points-to at `l` entails the heap points-to of its value at
`l`, read-only. -/
theorem iface_typed_heap (l : Loc) (w : GoInterface) :
    (l ↦□ w : IProp GF) ⊢ naHeapPointsto l DFrac.discard #w := by
  rw [typedPointsto_unseal_eq]
  have e : ∀ dq, typedPointstoDef (GF := GF) l w dq = heapPointsto l dq #w := fun _ => rfl
  rw [e]
  unfold heapPointsto
  iintro ⟨⟨-, H⟩, -⟩
  iexact H

variable [txscript.v2.opcode.TypeAssumptions]

/-- **`SpendPathGlobals` never holds as a closed entailment**: a closed entailment of
`SpendPathGlobals GF S` gives `False`. -/
theorem spendPathGlobals_closed_false (S : SpendPathState)
    (hS : ⊢ SpendPathGlobals GF S) : False := by
  have h1 : ⊢ naHeapPointsto (globalAddr txscript.v2.errECDSAParse) DFrac.discard
      #(errOf S.ecdsa) := by
    refine hS.trans ?_
    unfold SpendPathGlobals
    iintro ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, HE, -⟩
    iapply iface_typed_heap $$ HE
  exact iOwn_closed_false h1

end
end TxscriptInit
end Perennial
