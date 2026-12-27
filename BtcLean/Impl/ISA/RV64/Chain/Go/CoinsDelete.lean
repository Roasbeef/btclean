import BtcLean.Impl.ISA.RV64.Chain.Go.CoinsAt

/-!
  # Removing an entry from btcd's coin cache

  Checked claims:
  * `CoinsAt.delete`: one outpoint has no entry any more.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {m heap : Memory} {p : Word}
  {ms ms' es : List (Word × Nat)} {f : List (BitVec 8) → Option Word} {t : CoinTable} {n : Nat}
  {o : OutPoint}

/-- One outpoint has no entry any more. The storage of the map may be new. -/
theorem CoinsAt.delete (h : CoinsAt G S V m p ms es f t n)
    (map : V.holds heap p ms' (Function.update f (spendKey o) none) n)
    (same : ∀ s ∈ es, Same s m heap) (far : ∀ s ∈ ms', Away s es) :
    CoinsAt G S V heap p ms' es (Function.update f (spendKey o) none)
      (Function.update t o none) n := by
  have key {x : OutPoint} (ne : x ≠ o) :
      Function.update f (spendKey o) none (spendKey x) = f (spendKey x) :=
    Function.update_of_ne (fun eq => ne (spendKey_injective eq)) _ _
  have other {x : OutPoint} {b : Word}
      (look : Function.update f (spendKey o) none (spendKey x) = some b) : x ≠ o := by
    rintro rfl
    rw [Function.update_self] at look
    cases look
  refine ⟨map, fun x => ?_, fun x => ?_, fun x b look some => ?_, fun x y b one two some => ?_,
    h.apart, far⟩
  · by_cases eq : x = o
    · subst eq; simp
    · rw [key eq, Function.update_of_ne eq]; exact h.keys x
  · by_cases eq : x = o
    · subst eq; simp
    · rw [key eq, Function.update_of_ne eq]; exact h.nils x
  · have ne := other look
    rw [key ne] at look
    obtain ⟨one, e, entry, here⟩ := h.entries x b look some
    exact ⟨one, e, by rwa [Function.update_of_ne ne], here.same (same _ one)⟩
  · have ne := other one
    have ne' := other two
    rw [key ne] at one
    rw [key ne'] at two
    exact h.alone x y b one two some

end BtcLean.Impl.ISA.RV64.Go
