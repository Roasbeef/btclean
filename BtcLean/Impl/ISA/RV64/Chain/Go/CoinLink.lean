import BtcLean.Impl.ISA.RV64.Chain.Go.CoinCache

/-!
  # A loaded entry in a coin view of btcd

  Checked claims:
  * `CoinsAt.link`: the map has a pointer to an entry or a nil pointer for one more outpoint.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {m heap : Memory} {p a : Word}
  {ms ms' es vs : List (Word × Nat)} {f : List (BitVec 8) → Option Word} {t : CoinTable} {n : Nat}
  {o : OutPoint} {e : Option CoinEntry}

/-- The pointer `a` is nil, or it points to this entry, which is the only range of `vs`. -/
def EntryIn (G : Program) (S : Given) (m : Memory) (a : Word) (vs : List (Word × Nat))
    (e : Option CoinEntry) : Prop :=
  match e with
  | none => a = 0#64 ∧ vs = []
  | some e => CoinEntryAt G S m a e ∧ vs = [(a, 40)]

/-- The entry stays while its memory does. -/
theorem EntryIn.same (h : EntryIn G S m a vs e) (same : ∀ s ∈ vs, Same s m heap) :
    EntryIn G S heap a vs e := by
  cases e with
  | none => exact h
  | some e =>
    obtain ⟨here, rfl⟩ := h
    exact ⟨here.same (same _ (.head _)), rfl⟩

/-- One outpoint has a nil pointer. -/
theorem CoinsAt.addNil (h : CoinsAt G S V m p ms es f t n) (same : ∀ s ∈ es, Same s m heap)
    (map : V.holds heap p ms' (Function.update f (spendKey o) (some 0#64)) (n + 1))
    (far : ∀ s ∈ ms', Away s es) :
    CoinsAt G S V heap p ms' es (Function.update f (spendKey o) (some 0#64))
      (Function.update t o (some none)) (n + 1) := by
  have key {x : OutPoint} (ne : x ≠ o) :
      Function.update f (spendKey o) (some 0#64) (spendKey x) = f (spendKey x) :=
    Function.update_of_ne (fun eq => ne (spendKey_injective eq)) _ _
  refine ⟨map, fun x => ?_, fun x => ?_, fun x b look some => ?_, fun x y b one two some => ?_,
    h.apart, far⟩
  · by_cases eq : x = o
    · subst eq; simp
    · rw [key eq, Function.update_of_ne eq]; exact h.keys x
  · by_cases eq : x = o
    · subst eq; simp
    · rw [key eq, Function.update_of_ne eq]; exact h.nils x
  · by_cases eq : x = o
    · subst eq
      rw [Function.update_self] at look
      exact absurd (Option.some.inj look).symm some
    · rw [key eq] at look
      obtain ⟨one, e', entry, here⟩ := h.entries x b look some
      exact ⟨one, e', by rwa [Function.update_of_ne eq], here.same (same _ one)⟩
  · have ne {z : OutPoint} (at_ : Function.update f (spendKey o) (Option.some 0#64) (spendKey z) =
        Option.some b) : z ≠ o := fun eq => by
      subst eq
      rw [Function.update_self] at at_
      exact some (Option.some.inj at_).symm
    rw [key (ne one)] at one
    rw [key (ne two)] at two
    exact h.alone x y b one two some

/-- The map has a pointer for one more outpoint. -/
theorem CoinsAt.link (h : CoinsAt G S V m p ms es f t n) (same : ∀ s ∈ es, Same s m heap)
    (map : V.holds heap p ms' (Function.update f (spendKey o) (some a)) (n + 1))
    (new : EntryIn G S heap a vs e) (away : ∀ s ∈ vs, Away s es)
    (far : ∀ s ∈ ms', Away s (vs ++ es)) :
    CoinsAt G S V heap p ms' (vs ++ es) (Function.update f (spendKey o) (some a))
      (Function.update t o (some e)) (n + 1) := by
  cases e with
  | none =>
    obtain ⟨rfl, rfl⟩ := new
    exact h.addNil same map far
  | some e =>
    obtain ⟨here, rfl⟩ := new
    exact h.add same map here (away _ (.head _)) far

end BtcLean.Impl.ISA.RV64.Go
