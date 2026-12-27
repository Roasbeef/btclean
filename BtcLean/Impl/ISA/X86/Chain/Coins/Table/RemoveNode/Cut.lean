import BtcLean.Impl.ISA.X86.Chain.Coins.Table.RemoveNode.Open

/-!
# The hash table without the entry on x86-64

Checked claims:

* `removeCut_of`: the table after the writes to the link and to the array of the buckets.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (CacheAt CacheShape Entry RowAt bucketCell bucketWord
  changes_copy changes_frozen frontOf last_near part_slice)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- The entry `x` is not in the hash table any more. Its node and the ring are the same. -/
structure RemoveCut (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs v : Word)
    (s : CacheShape) (xs : List Entry) (x : Entry) (ys : List Entry) (r : Nat → Word)
    (m : Memory) (u : Nat → Word) (out : Memory) : Prop where
  /-- The frame. -/
  frame : RemoveFrame p lib H fs v x r u m out
  /-- What has changed. -/
  changes : Changes [(r 4 - 120#64, 120), (frontOf v xs, 8), (s.array, 8 * s.count)] m out
  /-- The list and the buckets. -/
  row : ∃ slot, RowAt out s.array (v + 408#64) s.count slot ((xs ++ ys).map Entry.node) ∧
    ∀ d ∈ xs ++ ys, slot d.node = s.bucketOf d.key
  /-- The next node. -/
  u5 : u 5 = (ys.map Entry.node).headD 0#64

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {v fs : Word} {s : CacheShape}
  {xs ys : List Entry} {x : Entry} {r u w : Nat → Word} {m heap out : Memory}
  {S : List (Word × Nat)}

/-- The table after the writes of the function. -/
theorem removeCut_of (site : RemoveNodeSite p lib H v s xs x ys fs r m)
    (now : RemoveOpened p lib H fs v s xs x ys r m u heap)
    (changes : Changes S heap out)
    (off : ∀ q ∈ S, q = (frontOf v xs, 8) ∨ q = (r 4 - 120#64, 48) ∨
      (q = bucketCell s.array (s.bucketOf x.key) ∧
        bucketWord m s.array (s.bucketOf x.key) = frontOf v xs ∧
        ∀ y ∈ ys.head?, s.bucketOf y.key ≠ s.bucketOf x.key) ∨
      ∃ y ∈ ys.head?, s.bucketOf y.key ≠ s.bucketOf x.key ∧
        q = bucketCell s.array (s.bucketOf y.key))
    (link : readLE out (frontOf v xs) 8 = (ys.map Entry.node).headD 0#64)
    (next : ∀ y ∈ ys.head?, s.bucketOf y.key ≠ s.bucketOf x.key →
      bucketWord out s.array (s.bucketOf y.key) = frontOf v xs)
    (gone : bucketWord m s.array (s.bucketOf x.key) = frontOf v xs →
      (∀ y ∈ ys.head?, s.bucketOf y.key ≠ s.bucketOf x.key) →
        bucketWord out s.array (s.bucketOf x.key) = 0#64)
    (kept : Keeps [3, 4, 14] w u) (df : Forward w) (w5 : w 5 = (ys.map Entry.node).headD 0#64) :
    RemoveCut p lib H fs v s xs x ys r m w out := by
  have held := now.frame
  have before := now.before
  have wide : Changes [(r 4 - 120#64, 128)] m heap :=
    before.parts (List.forall_mem_singleton.mpr ⟨_, .head _, .head (by omega)⟩)
  have cache := site.cache
  have stack := site.stack
  have zone := site.near
  have few := cache.few
  have lt (o : OutPoint) : s.bucketOf o < s.count := CacheShape.bucket_lt cache.some o
  have bucket (o : OutPoint) : Part (bucketCell s.array (s.bucketOf o)) (s.array, 8 * s.count) :=
    part_slice (by have := lt o; omega)
  have low : Part (r 4 - 120#64, 48) (r 4 - 120#64, 128) := .head (by omega)
  have under : Part (r 4 - 120#64, 48) (r 4 - 120#64, 120) := .head (by omega)
  obtain ⟨name, named⟩ := cache.named
  obtain ⟨slot, row, place⟩ := cache.row
  have front : frontOf v xs ∈
      (v + 408#64) :: (xs.map Entry.node ++ x.node :: ys.map Entry.node) := by
    have := last_near (v + 408#64) (xs.map Entry.node)
    simp only [List.mem_cons, List.mem_append] at this ⊢
    tauto
  have all : Changes [(r 4 - 120#64, 120), (frontOf v xs, 8), (s.array, 8 * s.count)] m out := by
    refine (before.mono (by simp)).trans (changes.parts fun q mem => ?_)
    rcases off q mem with rfl | rfl | ⟨rfl, -⟩ | ⟨y, -, -, rfl⟩
    · exact ⟨_, .tail _ (.head _), .refl⟩
    · exact ⟨_, .head _, under⟩
    · exact ⟨_, .tail _ (.tail _ (.head _)), bucket _⟩
    · exact ⟨_, .tail _ (.tail _ (.head _)), bucket _⟩
  have offB (o : OutPoint) : Apart (r 4 - 120#64, 128) (bucketCell s.array (s.bucketOf o)) :=
    (cache.array_off site.off).mono_right (bucket o)
  have offL (y : Word) (mem : y ∈ (v + 408#64) :: (xs.map Entry.node ++
      x.node :: ys.map Entry.node)) : Apart (r 4 - 120#64, 128) (y, 8) := by
    rcases List.mem_cons.mp mem with rfl | mem
    · exact (site.off _ (.head _)).mono_right (part_slice (o := 408) (by omega))
    · rw [← site.nodes] at mem
      obtain ⟨d, at_, rfl⟩ := List.mem_map.mp mem
      exact (cache.node_off at_ site.off).mono_right (.head (by omega))
  have old (o : OutPoint) : bucketWord heap s.array (s.bucketOf o) =
      bucketWord m s.array (s.bucketOf o) :=
    read_copied (changes_copy wide (List.forall_mem_singleton.mpr (offB o)))
  have frame : Copy heap out (r 4 - 64#64) (r 4 - 64#64) 72 := by
    refine changes_copy changes fun q mem => ?_
    rcases off q mem with rfl | rfl | ⟨rfl, -⟩ | ⟨y, -, -, rfl⟩
    · exact (offL _ front).symm.mono_right (by region)
    · region
    · exact (offB _).symm.mono_right (by region)
    · exact (offB _).symm.mono_right (by region)
  have still : Frozen (user p) heap out := by
    refine changes_frozen (p := user p) changes fun q mem => ?_
    rcases off q mem with rfl | rfl | ⟨rfl, -⟩ | ⟨y, -, -, rfl⟩
    · exact (zone.own _ front).write
    · change RV64.Span (writes p) (r 4 - 120#64) 48
      have := site.stack
      region
    · exact (zone.place (lt _)).write
    · exact (zone.place (lt _)).write
  refine ⟨held.copied still frame kept df, all, ⟨fun y => s.bucketOf (name y), ?_,
    fun d mem => congrArg _ (named d ?_)⟩, w5⟩
  · have mine (d : Entry) (mem : d ∈ s.entries) : s.bucketOf (name d.node) = s.bucketOf d.key :=
      congrArg _ (named d mem)
    have mineX := mine x site.mem
    have mineY (y : Entry) (mem : y ∈ ys.head?) : s.bucketOf (name y.node) = s.bucketOf y.key :=
      mine y (by
        rw [site.order]
        simp [List.mem_of_mem_head? mem])
    have tops (P : Word → Prop) (all : ∀ y ∈ ys.head?, P y.node) :
        ∀ y ∈ (ys.map Entry.node).head?, P y := by
      intro y mem
      rw [List.head?_map] at mem
      obtain ⟨d, at_, rfl⟩ := Option.mem_map.mp mem
      exact all d at_
    have downs (P : Word → Prop) (all : ∀ y ∈ (ys.map Entry.node).head?, P y) :
        ∀ y ∈ ys.head?, P y.node := fun y mem =>
      all _ (by rw [List.head?_map]; exact Option.mem_map_of_mem _ mem)
    have start : RowAt heap s.array (v + 408#64) s.count (fun y => s.bucketOf (name y))
        (xs.map Entry.node ++ x.node :: ys.map Entry.node) := by
      rw [← site.nodes]
      have same : ∀ y ∈ s.nodes, slot y = s.bucketOf (name y) := fun y mem => by
        obtain ⟨d, at_, rfl⟩ := List.mem_map.mp mem
        exact (place d at_).trans (mine d at_).symm
      refine (row.sameSlots same).copied (changes_copy wide (List.forall_mem_singleton.mpr
        (offL _ (.head _)))) (fun y mem => changes_copy wide (List.forall_mem_singleton.mpr
          (offL _ (.tail _ (site.nodes ▸ mem))))) (changes_copy wide
            (List.forall_mem_singleton.mpr (cache.array_off site.off))) fun y _ => lt _
    rw [List.map_append]
    refine start.removed zone (fun y => lt _) rfl changes (fun q mem => ?_) (link.trans ?_)
      (tops _ fun y mem ne => ?_) fun word other => ?_
    · rcases off q mem with rfl | rfl | ⟨rfl, word, other⟩ | ⟨y, top, ne, rfl⟩
      · exact .inl rfl
      · exact .inr (.inl ⟨fun y mem => (offL y mem).mono low, (cache.array_off site.off).mono low⟩)
      · refine .inr (.inr (.inl ⟨by rw [mineX], ?_, tops _ fun y mem => ?_⟩))
        · rw [mineX, old, word]
        · rw [mineX, mineY y mem]
          exact other y mem
      · refine .inr (.inr (.inr ⟨y.node, ?_, ?_, ?_⟩))
        · rw [List.head?_map]
          exact Option.mem_map_of_mem _ top
        · rw [mineX, mineY y top]
          exact ne
        · rw [mineY y top]
    · exact ((read_copied (changes_copy wide (List.forall_mem_singleton.mpr
        (offL _ (by simp))))).trans (cache.next site.order).2).symm
    · rw [mineX, mineY y mem] at ne
      rw [mineY y mem]
      exact next y mem ne
    · rw [mineX] at word ⊢
      refine gone ((old _).symm.trans word) fun y mem => ?_
      have := downs _ other y mem
      rwa [mineX, mineY y mem] at this
  · rw [site.order]
    simp only [List.mem_append, List.mem_cons] at mem ⊢
    tauto

end BtcLean.Impl.ISA.X86.Chain
