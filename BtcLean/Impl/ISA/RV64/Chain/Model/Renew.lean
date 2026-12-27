import BtcLean.Impl.ISA.RV64.Chain.Model.IndexMaps

/-!
  # A new array for a view, and an empty set of changed nodes

  The simple functions that connect or remove a block allocate a new array for the view. They
  remove all nodes from the set of changed nodes.

  Checked claims:
  * `renew_grows`: this is a step of the library.
  * `renew_view`: the view has the new array.
  * `renew_old`: all other bytes in use are the same.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Symbolic
open Go Wide

/-- The view at `v` gets a new array with `n` words. The set at `d` is empty. -/
def renew (m : Memory) (v d : Word) (n : Nat) (f : Nat → BitVec 8) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 (take m (8 * n) f) (v + 8#64) (next m))
    (v + 16#64) (BitVec.ofNat 64 n)) (v + 24#64) (BitVec.ofNat 64 n)) d 0#64

/-- The view and the set are in use, and the program may write them. They do not meet. -/
structure Renewable (m : Memory) (v d : Word) (n : Nat) : Prop where
  /-- The heap has room for the array. -/
  room : 8 * n ≤ heap.room m
  /-- The view. -/
  view : ∀ x, Hits (v, 32) x → heap.live m x ∧ ¬heap.records x ∧ access.writable x
  /-- The set. -/
  set : ∀ x, Hits (d, 8) x → heap.live m x ∧ ¬heap.records x ∧ access.writable x
  /-- They do not meet. -/
  apart : Apart (v, 32) (d, 8)

variable {serve : Word → State → State} {m : Memory} {v d x sp : Word} {n i : Nat}
  {f : Nat → BitVec 8} {rs old : List (Word × Nat)}

/-- The heap has room for all words. -/
theorem Renewable.whole (h : Renewable m v d n) : 8 * ((8 * n + 7) / 8) ≤ heap.room m := by
  have := h.room
  omega

private theorem renew_changes : Changes [(v + 8#64, 24), (d, 8)] (take m (8 * n) f)
    (renew m v d n f) :=
  changes_store (changes_store (changes_store (changes_store .refl (first_part (by decide))
    (.head _) _) (by region) (.head _) _) (by region) (.head _) _) (fun _ => id)
    (.tail _ (.head _)) _

private theorem inner : Part (v + 8#64, 24) (v, 32) := by region

private theorem renew_able (h : Renewable m v d n) : ∀ r ∈ [(v + 8#64, 24), (d, 8)], ∀ x,
    Hits r x → access.writable x ∧ ¬heap.records x := by
  intro r mem x hit
  rcases List.mem_cons.mp mem with rfl | mem
  · exact ⟨(h.view x (inner x hit)).2.2, (h.view x (inner x hit)).2.1⟩
  · obtain rfl := List.mem_singleton.mp mem
    exact ⟨(h.set x hit).2.2, (h.set x hit).2.1⟩

/-- This is a step of the library. -/
theorem renew_grows (h : Renewable m v d n) (view : ∃ s ∈ rs, Part (v, 32) s)
    (set : ∃ s ∈ rs, Part (d, 8) s) : Grows sp rs (8 * n) m (renew m v d n f) := by
  refine Grows.le (d := 8 * n) ((take_grows h.whole).trans (d := 0) (.writes renew_changes
    (renew_able h) fun r mem x hit _ off => ?_)) (by omega)
  rcases List.mem_cons.mp mem with rfl | mem
  · obtain ⟨s, own, part⟩ := view
    exact outside_iff.mp off s own (part x (inner x hit))
  · obtain rfl := List.mem_singleton.mp mem
    obtain ⟨s, own, part⟩ := set
    exact outside_iff.mp off s own (part x hit)

/-- All other bytes in use are the same. -/
theorem renew_old (h : Renewable m v d n) (live : heap.live m x) (plain : ¬heap.records x)
    (one : ¬Hits (v + 8#64, 24) x) (two : ¬Hits (d, 8) x) : renew m v d n f x = m x := by
  refine (renew_changes x (outside_iff.mpr fun r mem hit => ?_)).trans
    ((take_grows (sp := x) (rs := []) h.whole).kept x ⟨live, plain, .inr le_rfl⟩ fun _ mem => by
      cases mem)
  rcases List.mem_cons.mp mem with rfl | mem
  · exact one hit
  · obtain rfl := List.mem_singleton.mp mem
    exact two hit

/-- The array is new. -/
theorem renew_fresh (h : Renewable m v d n) :
    Fresh (program serve) m (renew m v d n f) old (next m, 8 * n) := fun x hit => by
  have := take_fresh (serve := serve) (f := f) (old := old) h.whole x hit
  refine ⟨this.1, this.2.1, ?_, this.2.2.2⟩
  change heap.live _ x
  rw [(view_changes renew_changes fun r mem x hit => (renew_able h r mem x hit).2).1]
  exact this.2.2.1

/-- The array does not meet objects in use. -/
theorem next_apart {s : Word × Nat} (h : Renewable m v d n)
    (live : ∀ x, Hits s x → heap.live m x) : Apart (next m, 8 * n) s := fun x hit other => by
  obtain ⟨_, mem, _⟩ := (renew_fresh (serve := fun _ => id) (f := fun _ => 0) (old := []) h x
    hit).2.2.2 (live x other)
  cases mem

/-- The bytes of the array. -/
theorem renew_byte (h : Renewable m v d n) (lt : i < 8 * n) :
    renew m v d n f (next m + BitVec.ofNat 64 i) = f i := by
  refine (renew_changes _ (outside_iff.mpr fun r mem hit => ?_)).trans (take_byte h.whole lt)
  rcases List.mem_cons.mp mem with rfl | mem
  · exact next_apart h (fun x hit => (h.view x hit).1) _ (hits_offset lt) (inner _ hit)
  · obtain rfl := List.mem_singleton.mp mem
    exact next_apart h (fun x hit => (h.set x hit).1) _ (hits_offset lt) hit

/-- The view has the new array, and the set is empty. -/
theorem renew_view (h : Renewable m v d n) :
    readLE (renew m v d n f) (v + 8#64) 8 = next m ∧
      readLE (renew m v d n f) (v + 16#64) 8 = BitVec.ofNat 64 n ∧
      readLE (renew m v d n f) (v + 24#64) 8 = BitVec.ofNat 64 n ∧
      readLE (renew m v d n f) d 8 = 0#64 := by
  have apart := h.apart
  unfold renew
  refine ⟨?_, ?_, ?_, read_eight _ _ _⟩
  all_goals simp only [readMemory]

end BtcLean.Impl.ISA.RV64.Chain.Model
