import BtcLean.Impl.ISA.RV64.Chain.Go.OwnRun
import BtcLean.Impl.ISA.RV64.Chain.Go.Tactic

/-!
  # The rest of a run with more inputs

  A Go function fills in new objects and then only reads them. The rest of its run is a
  run of its own, and the objects are inputs of this run. The tactic `go_settle` gives the
  memory behind the last stores a name first.

  Checked claims:
  * `leads_settled`: a run can go on from a memory that has a name.
  * `leads_frozen`: a proof about the rest of the run gives one about the whole run.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Symbolic
open Lean
open Wide

variable {G : Program} {S : Given} {sp pc : Word} {depth k k' cost : Nat} {m m₀ : Memory}
  {w l n rs w' : List (Word × Nat)} {r q : Nat → Word} {at_ : Word}
  {out : (Nat → Word) → Memory → Prop}

/-- The memory behind some stores gets a name. The stores change only the ranges `K`. -/
theorem leads_settled {A : Activation} {m' : Memory} {post : State → Prop}
    (K : List (Word × Nat)) (now : Now G S A sp depth w l n k m) (changes : Changes K m m')
    (cover : Covered K w)
    (next : ∀ heap, heap = m' → Changes K m heap → Now G S A sp depth w l n k heap →
      Leads G.p G.lib ⟨at_, q, heap⟩ post) : Leads G.p G.lib ⟨at_, q, m'⟩ post := by
  refine next m' rfl changes (now.stores fun x off => changes x (outside_iff.mpr ?_))
  intro r mem hit
  obtain ⟨s, one, part⟩ := cover r mem
  exact outside_iff.mp off s one (part x hit)

/-- Give the current memory a name. Since the last call, the run has changed only the
ranges `K`. The listed facts are about this memory. -/
macro (name := goSettleTactic) "go_settle " heap:ident ppSpace K:term:max " with "
    facts:ident,* : tactic => do
  let facts := facts.getElems
  `(tactic|
    (refine leads_settled $K $(mkIdent `now) (by region) (by region) ?_
     intro $heap settled $(mkIdent `changes) $(mkIdent `now)
     rw [← settled] at $[$facts:ident]*
     clear settled
     have $(mkIdent `still) := ($(mkIdent `now)).world.still))

/-- From here on, no function changes the ranges `K`. The rest of the run writes the ranges
`w'` and costs `k'`. -/
theorem leads_frozen (K w' : List (Word × Nat)) (k' : Nat)
    (now : Now G S ⟨r 2, rs, cost, m₀⟩ sp depth w l n k m) (last : ∀ s ∈ K, Lasting G m s)
    (cover : Covered w' w) (use : Covered w' l) (away : ∀ s ∈ w', Away s K) (le : k' ≤ k)
    (run : Extends S (S.keep m K) →
      Now G (S.keep m K) ⟨r 2, w', k', m⟩ sp depth w' w' [] k' m →
      Leads G.p G.lib ⟨at_, q, m⟩ (Returned G ⟨pc, r, m⟩ w' k' out)) :
    Leads G.p G.lib ⟨at_, q, m⟩ (Returned G ⟨pc, r, m₀⟩ rs cost out) :=
  (run (extends_keep now.world.still) ((now.cheaper le).keep last cover use away)).mono
    fun _ back => (now.cheaper le).onward cover back id

end BtcLean.Impl.ISA.RV64.Go
