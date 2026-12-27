import BtcLean.Impl.ISA.RV64.Chain.Go.Freeze
import BtcLean.Impl.ISA.RV64.Chain.Go.PoolCall

/-!
  # The rest of a function as a run of its own

  A function has made new objects that never change again. For the rest of the
  function they are inputs like all others.

  Checked claims:
  * `Ready.still`: a function that has returned has not changed the inputs.
  * `Now.own_run`, `Now.own_run_more`: the rest is a run with more inputs. Its return is a
    return of the whole function.
  * `Fresh.chain`, `Fresh.trace`: what is new for a later run is new for the whole
    function.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {G : Program} {S : Given} {sp pc : Word} {depth k cost : Nat}
  {w l n N w' l' rs hs old old' : List (Word × Nat)} {m m₀ m' : Memory} {r : Nat → Word}
  {s : Word × Nat}

/-- A function that has returned has not changed the inputs. -/
theorem Ready.still {out : (Nat → Word) → Memory → Prop} {t : State}
    (h : Ready G S r m rs l depth cost) (back : Returned G ⟨pc, r, m⟩ rs cost out t) :
    Still S.I S.start t.mem := fun x own =>
  (back.kept x ⟨h.world.live x own, h.world.plain x own,
    (h.world.off x own).imp_right h.stack.high.trans⟩
    (outside_iff.mpr fun s mem hit => (h.able s mem x hit).2.2 own)).trans (h.world.still x own)

/-- The rest of a run may cost less. -/
theorem Now.cheaper {A : Activation} (h : Now G S A sp depth w l n k m) {k' : Nat} (le : k' ≤ k) :
    Now G S A sp depth w l n k' m :=
  { h with room := by have := h.room; omega }

/-- The rest of the function is a run with the inputs `N`. It owns the ranges `w'`
and `hs`, and it knows the ranges `l'`. -/
theorem Now.own_run_more (now : Now G S ⟨r 2, rs, cost, m₀⟩ sp depth w l n k m)
    (pool : Pool G S ⟨r 2, rs, cost, m₀⟩ sp l hs m) (last : ∀ s ∈ N, Lasting G m s)
    (sub : Covered w' w) (inner : Covered w' l') (use : Covered l' l) (far : ∀ s ∈ w', Away s N)
    (far' : ∀ s ∈ hs, Away s N) :
    Now G (S.keep m N) ⟨r 2, w' ++ hs, k, m⟩ sp depth w' l' [] k m ∧
      Pool G (S.keep m N) ⟨r 2, w' ++ hs, k, m⟩ sp l' hs m ∧
      (∀ s ∈ w' ++ hs, Fresh G m m (w' ++ hs) s) ∧
      ∀ out t, Returned G ⟨pc, r, m⟩ (w' ++ hs) k out t →
        Returned G ⟨pc, r, m₀⟩ rs cost out t := by
  have both := now.with_pool pool
  have wide {v v' : List (Word × Nat)} (h : Covered v' v) : Covered (v' ++ hs) (v ++ hs) :=
    fun s mem => by
      rcases List.mem_append.mp mem with mem | mem
      · obtain ⟨q, one, part⟩ := h s mem
        exact ⟨q, List.mem_append_left _ one, part⟩
      · exact ⟨s, List.mem_append_right _ mem, .refl⟩
  have own := both.keep last (wide sub) (wide use)
    fun s mem => (List.mem_append.mp mem).elim (far s) (far' s)
  refine ⟨own.drop_pool, own.pool (pool.less use).away, fun s mem x hit => ?_, fun out t back =>
    both.onward (wide sub) back id⟩
  obtain ⟨one, two, _⟩ := own.able s mem x hit
  obtain ⟨q, mem', part⟩ := wide inner s mem
  exact ⟨one, two, (own.held q mem' x (part x hit)).live, fun _ => ⟨s, mem, hit⟩⟩

/-- The rest of the function is a run with the inputs `N`. It owns the ranges `w'`
and `hs`. -/
theorem Now.own_run (now : Now G S ⟨r 2, rs, cost, m₀⟩ sp depth w l n k m)
    (pool : Pool G S ⟨r 2, rs, cost, m₀⟩ sp l hs m) (last : ∀ s ∈ N, Lasting G m s)
    (sub : Covered w' w) (use : Covered w' l) (far : ∀ s ∈ w', Away s N)
    (far' : ∀ s ∈ hs, Away s N) :
    Now G (S.keep m N) ⟨r 2, w' ++ hs, k, m⟩ sp depth w' w' [] k m ∧
      Pool G (S.keep m N) ⟨r 2, w' ++ hs, k, m⟩ sp w' hs m ∧
      (∀ s ∈ w' ++ hs, Fresh G m m (w' ++ hs) s) ∧
      ∀ out t, Returned G ⟨pc, r, m⟩ (w' ++ hs) k out t →
        Returned G ⟨pc, r, m₀⟩ rs cost out t :=
  now.own_run_more pool last sub (fun s mem => ⟨s, mem, .refl⟩) use far far'

/-- What is new for a later run is new for the whole function. -/
theorem Fresh.chain (h : Fresh G m m' old s) (first : ∀ o ∈ old, Fresh G m₀ m old' o)
    (live : ∀ x, G.heap.live m₀ x → G.heap.live m x) : Fresh G m₀ m' old' s := fun x hit => by
  obtain ⟨one, two, three, four⟩ := h x hit
  refine ⟨one, two, three, fun use => ?_⟩
  obtain ⟨o, mem, other⟩ := four (live x use)
  exact (first o mem x other).2.2.2 use

/-- What reuses storage of the run is new for the caller up to the old storage. -/
theorem Fresh.trace (h : Fresh G m₀ m' old s) (first : ∀ o ∈ old, Fresh G m₀ m old' o) :
    Fresh G m₀ m' old' s := fun x hit => by
  obtain ⟨one, two, three, four⟩ := h x hit
  refine ⟨one, two, three, fun use => ?_⟩
  obtain ⟨o, mem, other⟩ := four use
  exact (first o mem x other).2.2.2 use

end BtcLean.Impl.ISA.RV64.Go
