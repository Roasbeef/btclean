import BtcLean.Impl.ISA.GoOwned
import BtcLean.Impl.ISA.SegwitFields

/-!
  # A Go routine between two calls

  Between two calls a Go routine relies on the words that it saved in its
  frame. It has changed its frame and objects that it allocated, and nothing
  else that its caller can see. One structure collects these facts for a frame
  of any size.

  Checked claims:
  * A store to the frame, a write to an object that was free at the entry and
    the effect of a callee keep these facts.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Fields Holds Avoid)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The routine between two calls. The ranges `area` are those parts of the
frame that it may change, and `l` lists the known words. -/
structure GoLocals (C : GoAssert) (p : Permissions) (H : GoHeap) (a : StackArea) (g : Word)
    (I : Word → Prop) (start first : Memory) (area : List (Nat × Nat)) (l : Fields) (cost : Nat)
    (m : Memory) : Prop where
  /-- The frame is available, and the inputs are unchanged. -/
  frame : GoFrame p H a g I start m
  /-- The changes since the entry. -/
  effect : GoEffect p C H a.sp (area.map fun r => (a.sp + word r.1, r.2)) cost first m
  /-- The known words of the frame. -/
  holds : Holds m a.sp l
  /-- The known words lie in the frame. -/
  inside : ∀ q ∈ l, q.1 + q.2.1 ≤ a.top
  /-- The caches of the assertion are valid. -/
  cached : C.Cached p H m

/-- Every range lies inside one range of the area. -/
def Within (rs area : List (Nat × Nat)) : Prop :=
  ∀ r ∈ rs, ∃ q ∈ area, q.1 ≤ r.1 ∧ r.1 + r.2 ≤ q.1 + q.2

instance instDecidableWithin (rs area : List (Nat × Nat)) : Decidable (Within rs area) :=
  inferInstanceAs (Decidable (∀ r ∈ rs, ∃ q ∈ area, _ ∧ _))

namespace GoLocals

variable {C : GoAssert} {p : Permissions} {H : GoHeap} {a : StackArea} {g w x o : Word}
  {cost more off k n : Nat} {I : Word → Prop} {start first m heap : Memory} {l l' : Fields}
  {rs area : List (Nat × Nat)} {os : List (Word × Nat)}

/-- The parts of the frame at these offsets. -/
abbrev parts (a : StackArea) (rs : List (Nat × Nat)) : List (Word × Nat) :=
  rs.map fun r => (a.sp + word r.1, r.2)

/-- The objects are owned by the routine and were free at its entry. -/
def Fresh (p : Permissions) (H : GoHeap) (a : StackArea) (I : Word → Prop) (first m : Memory)
    (os : List (Word × Nat)) : Prop :=
  ∀ r ∈ os, GoOwned p H a I r.1 r.2 m ∧ ∀ i, i < r.2 → ¬H.live first (r.1 + word i)

/-- An effect on parts of the frame and on fresh objects. -/
theorem step (h : GoLocals C p H a g I start first area l cost m)
    (e : GoEffect p C H a.sp (os ++ parts a rs) more m heap) (own : Fresh p H a I first m os)
    (avoid : Avoid l rs a.top) (fits : Within rs area) (inner : ∀ r ∈ rs, r.1 + r.2 ≤ a.top) :
    GoLocals C p H a g I start first area l (cost + more) heap where
  frame := h.frame.after e fun y mem r one => by
    rcases List.mem_append.mp one with one | one
    · exact (own r one).1.apart y mem
    obtain ⟨q, mem', rfl⟩ := List.mem_map.mp one
    exact h.frame.spare (inner q mem') y mem
  effect := by
    refine ⟨h.effect.grown.trans e.grown, fun y safe off => ?_,
      fun tab t => e.tables tab (h.effect.tables tab t), fun c => e.cached (h.effect.cached c)⟩
    refine (e.kept y (safe.grown h.effect.grown) fun r one => ?_).trans (h.effect.kept y safe off)
    rcases List.mem_append.mp one with one | one
    · by_contra! bad
      have free := (own r one).2 _ bad
      rw [word, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
        at free
      exact free safe.live
    obtain ⟨q, mem', rfl⟩ := List.mem_map.mp one
    obtain ⟨b, inb, low, high⟩ := fits q mem'
    refine Inside.outside (q := (a.sp + word b.1, b.2)) ⟨q.1 - b.1, ?_, by dsimp only; omega⟩
      (off _ (List.mem_map_of_mem inb))
    dsimp only
    rw [BitVec.add_assoc]
    refine congrArg (a.sp + ·) ((BitVec.ofNat_add b.1 (q.1 - b.1)).symm.trans ?_).symm
    exact congrArg (BitVec.ofNat 64) (by omega)
  holds q mem := (e.read (h.frame.slot (h.inside q mem)) fun r one => by
    rcases List.mem_append.mp one with one | one
    · exact ((own r one).1.frame h.frame (h.inside q mem)).flip
    obtain ⟨r, mem', rfl⟩ := List.mem_map.mp one
    exact h.frame.clear ((avoid q mem).2 r mem').2 (h.inside q mem) (inner r mem')).trans
      (h.holds q mem)
  inside := h.inside
  cached := e.cached h.cached

/-- Some known words are no longer needed. -/
theorem forget (h : GoLocals C p H a g I start first area l cost m) (sub : ∀ q ∈ l', q ∈ l) :
    GoLocals C p H a g I start first area l' cost m :=
  { h with
    holds := fun q mem => h.holds q (sub q mem)
    inside := fun q mem => h.inside q (sub q mem) }

/-- A larger cost is also a bound. -/
theorem weaken (h : GoLocals C p H a g I start first area l cost m) (le : cost ≤ more) :
    GoLocals C p H a g I start first area l more m := { h with effect := h.effect.weaken le }

/-- The effect of one store to the frame. -/
theorem stored (h : GoLocals C p H a g I start first area l cost m) (off k : Nat) (w : Word)
    (inner : off + k ≤ a.top) :
    GoEffect p C H a.sp ([] ++ parts a [(off, k)]) 0 m (storeLE k m (a.sp + word off) w) :=
  h.frame.own (rs := [(a.sp + word off, k)]) inner ⟨_, List.mem_singleton_self _, .refl _⟩
    (.store (off := 0) (List.mem_singleton_self _) (by omega) (BitVec.add_zero _).symm _ _)

/-- One store to the frame. -/
theorem save (h : GoLocals C p H a g I start first area l cost m) (off k : Nat)
    (avoid : Avoid l [(off, k)] a.top) (fits : Within [(off, k)] area) (inner : off + k ≤ a.top)
    (value : readLE (storeLE k m (a.sp + word off) w) (a.sp + word off) k = x) :
    GoLocals C p H a g I start first area ((off, k, x) :: l) cost
      (storeLE k m (a.sp + word off) w) := by
  have next := h.step (h.stored off k w inner) (fun _ no => by cases no) avoid fits
    (by simpa using inner)
  exact { next with
    holds := next.holds.cons (q := (off, k, x)) value
    inside := fun q mem => by
      rcases List.mem_cons.mp mem with rfl | mem
      · exact inner
      exact h.inside q mem }

/-- One write to a fresh object. -/
theorem object (h : GoLocals C p H a g I start first area l cost m)
    (own : Fresh p H a I first m [(o, n)]) (writes : Changes [(o, n)] m heap) :
    GoLocals C p H a g I start first area l cost heap :=
  h.step (os := [(o, n)]) (rs := []) (more := 0)
    ((own _ (List.mem_singleton_self _)).1.own (List.mem_singleton_self _) writes) own
    (fun q mem => ⟨h.inside q mem, fun _ no => by cases no⟩) (fun _ no => by cases no)
    fun _ no => by cases no

end GoLocals

end BtcLean.Impl.ISA
