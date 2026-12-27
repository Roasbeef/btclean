import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheRenew
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheRing

/-!
# A coin cache with another coin in one entry

The entry `x` gets another coin or loses its coin. The flags stay the same, so the ring of the
changed entries does too. The step may also work on the coin object while it is lent.

Checked claims:

* `CacheAt.swapped`: the cache is complete with the new coin.
* `CacheAt.swapped_here`: the same for a memory that does not change.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)} {v z : Word} {s : CacheShape} {x y : Entry}
  {xs ys : List Entry} {q : Word × Nat} {F T : List (Word × Nat)} {R : Memory → Nat → Prop}
  {k : Nat} {m heap : Memory}

/-- A range that a new coin of the entry `x` may change: ranges outside the cache, the state of
the growth policy, the counter of the memory and the coin object. -/
def SwapRange (v : Word) (s : CacheShape) (x : Entry) (q : Word × Nat) : Prop :=
  (∀ f ∈ s.ranges v, Apart q f) ∨ Part q (v + 432#64, 8) ∨ Part q (v + 448#64, 8) ∨
    Part q (x.node + 72#64, 48)

/-- Such a range is a range of a new version of the entry. -/
theorem SwapRange.renew (range : SwapRange v s x q) : RenewRange v s x q :=
  range.imp id (Or.imp id (Or.imp id fun here => .inl (here.trans (by region))))

/-- The pointers of the ring do not change. -/
theorem CacheAt.swap_member (h : CacheAt p H v s m) (range : SwapRange v s x q)
    (at_ : x ∈ s.entries) (mem : z ∈ (v + 256#64) :: s.ring) : Apart q (z + 40#64, 16) := by
  rcases range with off | here | here | here
  · exact h.member_off mem off
  · refine Apart.mono ?_ here
    rcases h.member_part mem with eq | ⟨d, inside, -, eq⟩ <;> rw [eq]
    · region
    · exact ((h.node_object inside).mono (part_slice (o := 432) (by omega))).mono_right
        (part_slice (o := 48) (by omega))
  · refine Apart.mono ?_ here
    rcases h.member_part mem with eq | ⟨d, inside, -, eq⟩ <;> rw [eq]
    · region
    · exact ((h.node_object inside).mono (part_slice (o := 448) (by omega))).mono_right
        (part_slice (o := 48) (by omega))
  · refine Apart.mono ?_ here
    rcases h.member_part mem with eq | ⟨d, inside, -, eq⟩ <;> rw [eq]
    · exact ((h.node_object at_).symm.mono (part_slice (o := 72) (by omega))).mono_right
        (part_slice (o := 296) (by omega))
    · by_cases same : x.node = d.node
      · rw [same]
        region
      · exact ((h.entries_apart at_ inside same).mono
          (part_slice (o := 72) (by omega))).mono_right (part_slice (o := 48) (by omega))

/-- The cache with the entry `y` in the place of the entry `x`. The entries differ in their
coins only. -/
theorem CacheAt.swapped (h : CacheAt p H v s m) (order : s.entries = xs ++ x :: ys)
    (step : Through H R F T k m heap) (left : ∀ q ∈ F, ∀ f ∈ s.ranges v, Apart q f)
    (range : ∀ q ∈ T, SwapRange v s x q) (node : y.node = x.node) (key : y.key = x.key)
    (dirty : y.dirty = x.dirty) (fresh : y.fresh = x.fresh) (coin : EntryCoin p H y heap)
    (away : ∀ b ∈ y.blocks, ∀ f ∈ (s.renewed (xs ++ ys) s.ring).ranges v, Apart f b) :
    CacheAt p H v (s.renewed (xs ++ y :: ys) s.ring) heap := by
  have at_ : x ∈ s.entries := order ▸ by simp
  have both : ∀ q ∈ F ++ T, SwapRange v s x q :=
    List.forall_mem_append.mpr ⟨fun q mem => .inl (left q mem), range⟩
  have member (z : Word) (mem : z ∈ (v + 256#64) :: s.ring) (c : Word × Nat)
      (part : Part c (z + 40#64, 16)) : Copy m heap c.1 c.1 c.2 := by
    have taken : H.Owned m (z + 40#64) 16 := by
      rcases h.member_part mem with eq | ⟨d, inside, -, eq⟩
      · exact (Prod.mk.inj eq).1 ▸ taken_part h.taken (part_slice (o := 296) (by omega))
      · exact (Prod.mk.inj eq).1 ▸ taken_part (h.entries d inside).taken
          (part_slice (o := 48) (by omega))
    exact step.copy (taken_part taken part) fun q inside =>
      (h.swap_member (both q inside) at_ mem).mono_right part
  have flags : readLE heap (x.node + 64#64) 1 = y.flags := by
    have old := (h.entries x at_).flags
    rw [Entry.flags, dirty, fresh, ← Entry.flags, ← old]
    refine read_copied (step.copy (taken_part (h.entries x at_).taken
      (part_slice (o := 64) (by omega))) fun q mem => ?_)
    have part : Part (x.node + 64#64, 1) x.range := part_slice (o := 64) (by omega)
    have object := (h.node_object at_).mono_right part
    rcases both q mem with off | here | here | here
    · exact (h.node_off at_ off).mono_right part
    · exact object.mono (here.trans (part_slice (o := 432) (by omega)))
    · exact object.mono (here.trans (part_slice (o := 448) (by omega)))
    · exact Apart.mono (by region) here
  refine h.renewed order step left (fun q mem => (range q mem).renew) node key flags coin away ?_
    h.once fun q => ?_
  · refine h.ring.same (fun z mem => read_copied (member z ?_ (z + 48#64, 8) (by region)))
      fun z mem => read_copied (member z ?_ (z + 40#64, 8) (.head (by omega)))
    · exact mem
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
      exact mem.symm
  · rw [h.ringed, order]
    simp only [List.mem_append, List.mem_cons, or_and_right, exists_or, exists_eq_left, node,
      dirty, fresh]

/-- The same for a memory that does not change. -/
theorem CacheAt.swapped_here (h : CacheAt p H v s m) (order : s.entries = xs ++ x :: ys)
    (node : y.node = x.node) (key : y.key = x.key) (dirty : y.dirty = x.dirty)
    (fresh : y.fresh = x.fresh) (coin : EntryCoin p H y m)
    (away : ∀ b ∈ y.blocks, ∀ f ∈ (s.renewed (xs ++ ys) s.ring).ranges v, Apart f b) :
    CacheAt p H v (s.renewed (xs ++ y :: ys) s.ring) m :=
  h.swapped (F := []) (T := []) order Since.refl.plain (by simp) (by simp) node key dirty fresh
    coin away

end BtcLean.Impl.ISA.RV64.Chain
