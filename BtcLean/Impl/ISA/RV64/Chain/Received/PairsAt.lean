import BtcLean.Impl.ISA.RV64.Chain.Shape
import BtcLean.Impl.ISA.RV64.Chain.Since
import BtcLean.Impl.ISA.RV64.Chain.TreeLibrary.Movable

/-!
  # A `std::multimap` of pointers in the memory of Core on RV64

  A `std::multimap` whose keys and values have eight bytes is a tree of blocks with 48 bytes. The
  first 32 bytes of a block are its links. The key and the value follow. The header of the tree
  is followed by the number of nodes.

  Checked claims:
  * `PairsAt.since`: the nodes survive a step that changes or returns other memory in use.
  * `PairsAt.movable`: the functions for red-black trees may change the links.
  * `PairsAt.counted`: the nodes survive a change of their number.
  * `PairsAt.freed`: the program has taken a node out of the tree and returned its block.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The memory of a map with the header `h` and the nodes `xs`. -/
def pairParts (h : Word) (xs : List Word) : List (Word × Nat) := (h, 40) :: xs.map fun x => (x, 48)

/-- The map with the header `h`. Its nodes form the tree `t`. The node `x` has the key `key x`
and the value `val x`. -/
structure PairsAt (p : Permissions) {ok : Word → Prop} (H : Heap ok) (h : Word) (t : Shape)
    (key val : Word → Word) (m : Memory) : Prop where
  /-- The program may use the header and the number of nodes. -/
  object : Owned p.readable p.writable 8 (h, 40)
  /-- They are in use. -/
  taken : H.Owned m h 40
  /-- The links. -/
  tree : SetHeader m h t
  /-- The program may use the nodes. -/
  own : ∀ x ∈ t.list, Owned p.readable p.writable 8 (x, 48)
  /-- Each node is a block. -/
  live : ∀ x ∈ t.list, H.block m x 48
  /-- The parts do not overlap. -/
  apart : (pairParts h t.list).Pairwise Apart
  /-- The keys. -/
  keys : ∀ x ∈ t.list, readLE m (x + 32#64) 8 = key x
  /-- The values. -/
  values : ∀ x ∈ t.list, readLE m (x + 40#64) 8 = val x
  /-- The nodes are in the order of their keys. -/
  sorted : t.list.Pairwise fun x y => (key x).toNat ≤ (key y).toNat

variable {p : Permissions} {ok : Word → Prop} {H : Heap ok} {h x s : Word} {t t' : Shape}
  {key val : Word → Word} {m mid heap : Memory} {l : Nat} {xs ys : List Word}

/-- A node is a part of the map. -/
theorem pair_part {xs : List Word} (mem : x ∈ xs) : (x, 48) ∈ pairParts h xs :=
  .tail _ (List.mem_map_of_mem (f := fun x => (x, 48)) mem)

/-- Every part of the map is in use. -/
theorem PairsAt.used (set : PairsAt p H h t key val m) :
    ∀ q ∈ pairParts h t.list, H.Owned m q.1 q.2 := by
  intro q mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact set.taken
  · obtain ⟨y, inside, rfl⟩ := List.mem_map.mp mem
    exact H.inside _ _ _ (set.live y inside)

/-- The key and the value of a node survive a step that keeps them. -/
private theorem pair_copied {x : Word} (same : Copy m heap (x + 32#64) (x + 32#64) 16) :
    readLE heap (x + 32#64) 8 = readLE m (x + 32#64) 8 ∧
      readLE heap (x + 40#64) 8 = readLE m (x + 40#64) 8 := by
  refine ⟨read_copied (copy_head same (by decide)), ?_⟩
  have := copy_slice (o := 8) (k := 8) same (by decide)
  rw [BitVec.add_assoc] at this
  exact read_copied this

/-- The nodes survive a step that changes or returns other memory in use. -/
theorem PairsAt.since {gone S : List (Word × Nat)} {c : Nat} (set : PairsAt p H h t key val m)
    (step : Since H gone S c m heap) (some : ∀ q ∈ gone, 0 < q.2)
    (gap : ∀ q ∈ gone ++ S, ∀ s ∈ pairParts h t.list, Apart q s) :
    PairsAt p H h t key val heap := by
  have part (q : Word × Nat) (mem : q ∈ pairParts h t.list) : Copy m heap q.1 q.1 q.2 :=
    fun _ lt => step.keeps.byte (set.used q mem) (fun a inside => (gap a inside q mem).reads) lt
  have node (x : Word) (mem : x ∈ t.list) : Copy m heap x x 48 := part (x, 48) (pair_part mem)
  have both (x : Word) (mem : x ∈ t.list) :=
    pair_copied (copy_slice (o := 32) (k := 16) (node x mem) (by decide))
  exact { set with
    taken := fun i lt => step.used _ (set.taken i lt) (outside_iff.mpr fun q mem hit =>
      gap q (List.mem_append_left _ mem) (h, 40) (.head _) _ hit (hits_offset lt))
    tree := set.tree.copied (copy_head (k := 32) (part (h, 40) (.head _)) (by decide : 32 ≤ 40))
      fun x mem => copy_head (node x mem) (by decide)
    live := fun x mem => step.blocks x 48 (by decide) (set.tree.tree.nonzero x mem)
      (set.live x mem) fun q inside eq => gap q (List.mem_append_left _ inside) (x, 48)
        (pair_part mem) x (by rw [Hits, eq, BitVec.sub_self]; exact some q inside) (by simp [Hits])
    keys := fun x mem => (both x mem).1.trans (set.keys x mem)
    values := fun x mem => (both x mem).2.trans (set.values x mem) }

/-- The tree functions with the stack `q` may change the links. -/
theorem PairsAt.movable {q : Word × Nat} (set : PairsAt p H h t key val m)
    (gap : ∀ s ∈ pairParts h t.list, Apart q s) : Movable p q (h :: t.list) := by
  have object := set.object
  have inside (x : Word) (mem : x ∈ h :: t.list) : Owned p.readable p.writable 8 (links x) ∧
      ∃ size, 32 ≤ size ∧ (x, size) ∈ pairParts h t.list := by
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨by region, 40, by decide, .head _⟩
    · have own := set.own x mem
      exact ⟨by region, 48, by decide, pair_part mem⟩
  have part (x : Word) {size : Nat} (le : 32 ≤ size) : Part (links x) (x, size) := .head le
  refine ⟨fun x mem => (inside x mem).1, fun x mem => ?_, ?_⟩
  · obtain ⟨size, le, mem⟩ := (inside x mem).2
    exact (gap _ mem).mono_right (part x le)
  · have all : ((h, 40) :: t.list.map fun x => (x, 48)).Pairwise Apart := set.apart
    have ⟨first, rest⟩ := List.pairwise_cons.mp all
    refine List.pairwise_cons.mpr ⟨fun y mem => ?_, (List.pairwise_map.mp rest).imp fun gap =>
      (gap.mono (part _ (by decide))).mono_right (part _ (by decide))⟩
    exact ((first _ (List.mem_map_of_mem (f := fun x => (x, 48)) mem)).mono
      (part _ (by decide))).mono_right (part _ (by decide))

/-- The number of nodes is a part of the header. -/
private theorem number_part : Part (h + 32#64, 8) (h, 40) :=
  .at_ (s := (h, 40)) 32#64 8 (Nat.le_of_ble_eq_true rfl)

/-- The nodes stay in memory if only their number has changed. -/
theorem PairsAt.counted (set : PairsAt p H h t key val m)
    (stores : Changes [(h + 32#64, 8)] m heap) :
    PairsAt p H h t key val heap ∧ Since H [] [(h, 40)] 0 m heap := by
  have since : Since H [] [(h, 40)] 0 m heap := .changes
    (stores.parts (List.forall_mem_singleton.mpr ⟨_, .head _, number_part⟩))
    (List.forall_mem_singleton.mpr set.taken)
  have node (x : Word) (mem : x ∈ t.list) : Copy m heap x x 48 := changes_copy stores (by
    simpa using ((List.pairwise_cons.mp set.apart).1 (x, 48)
      (List.mem_map_of_mem (f := fun x => (x, 48)) mem)).mono number_part)
  have both (x : Word) (mem : x ∈ t.list) :=
    pair_copied (copy_slice (o := 32) (k := 16) (node x mem) (by decide))
  exact ⟨{ set with
    taken := since.owned set.taken
    tree := set.tree.copied (changes_copy stores (by simpa using by region)) fun x mem =>
      copy_head (node x mem) (by decide)
    live := fun x mem => since.blocks x 48 (by decide) (set.tree.tree.nonzero x mem)
      (set.live x mem) (by simp)
    keys := fun x mem => (both x mem).1.trans (set.keys x mem)
    values := fun x mem => (both x mem).2.trans (set.values x mem) }, since⟩

/-- The program has taken the node `x` out of the tree and returned its block. -/
theorem PairsAt.freed (set : PairsAt p H h t key val m)
    (linked : Changes ((s, l) :: (h :: t.list).map links) m mid) (tree : SetHeader mid h t')
    (order : t.list = xs ++ x :: ys) (order' : t'.list = xs ++ ys) (stack : H.Owned m s l)
    (gap : ∀ q ∈ pairParts h t.list, Apart (s, l) q) (gone : H.Release [(s, l)] mid heap x 48) :
    PairsAt p H h t' key val heap ∧ Since H [(x, 48)] ((s, l) :: pairParts h t.list) 0 m heap ∧
      Copy m heap (h + 32#64) (h + 32#64) 8 := by
  have sub : t'.list.Sublist t.list := by
    rw [order', order]
    exact List.Sublist.append_left (List.sublist_cons_self x ys) xs
  have mem : x ∈ t.list := by simp [order]
  have wide : Changes ((s, l) :: pairParts h t.list) m mid := linked.parts (by
    refine List.forall_mem_cons.mpr ⟨⟨_, .head _, .refl⟩, List.forall_mem_map.mpr fun y mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨_, .tail _ (.head _), .head (by decide)⟩
    · exact ⟨_, .tail _ (pair_part mem), .head (by decide)⟩)
  have first : Since H [] ((s, l) :: pairParts h t.list) 0 m mid :=
    .changes wide (List.forall_mem_cons.mpr ⟨stack, set.used⟩)
  have parts (q : Word × Nat) (inside : q ∈ pairParts h t'.list) : q ∈ pairParts h t.list :=
    ((sub.map fun x => (x, 48)).cons_cons (h, 40)).mem inside
  have few : (pairParts h t'.list).Pairwise Apart :=
    set.apart.sublist ((sub.map fun x => (x, 48)).cons_cons (h, 40))
  have nodes : t.list.Nodup := by
    refine (List.pairwise_map.mp (List.pairwise_cons.mp set.apart).2).imp fun {a b} gap same => ?_
    subst same
    have hit : Hits (a, 48) a := by
      have := hits_offset (a := a) (n := 48) (i := 0) (by decide)
      rwa [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero a] at this
    exact gap _ hit hit
  have out : x ∉ t'.list := by
    rw [order, List.nodup_middle] at nodes
    rw [order']
    exact (List.nodup_cons.mp nodes).1
  have alone (q : Word × Nat) (inside : q ∈ pairParts h t'.list) : Apart (x, 48) q := by
    have turn : Std.Symm Apart := ⟨fun _ _ gap => gap.symm⟩
    refine set.apart.forall (pair_part mem) (parts q inside) ?_
    rintro rfl
    rcases List.mem_cons.mp inside with same | inside
    · exact absurd (Prod.mk.inj same).2 (by decide)
    · obtain ⟨y, inside, same⟩ := List.mem_map.mp inside
      exact out ((Prod.mk.inj same).1 ▸ inside)
  have node (y : Word) (inside : y ∈ t'.list) : Copy m mid (y + 32#64) (y + 32#64) 16 := by
    have mine := sub.mem inside
    have slice : Part (y + 32#64, 16) (y, 48) :=
      .at_ (s := (y, 48)) 32#64 16 (Nat.le_of_ble_eq_true rfl)
    refine changes_copy linked fun q touched => ?_
    simp only [List.map_cons, List.mem_cons, List.mem_map] at touched
    rcases touched with rfl | rfl | ⟨z, other, rfl⟩
    · exact (gap _ (pair_part mine)).mono_right slice
    · exact (((List.pairwise_cons.mp set.apart).1 (y, 48)
        (List.mem_map_of_mem (f := fun x => (x, 48)) mine)).mono (.head (by decide))).mono_right
          slice
    · by_cases same : z = y
      · subst same
        region
      · have turn : Std.Symm Apart := ⟨fun _ _ gap => gap.symm⟩
        exact ((set.apart.forall (pair_part other) (pair_part mine)
          (fun eq => same (Prod.mk.inj eq).1)).mono (.head (by decide))).mono_right slice
  have middle : PairsAt p H h t' key val mid :=
    { object := set.object
      taken := first.owned set.taken
      tree := tree
      own := fun y inside => set.own y (sub.mem inside)
      live := fun y inside => first.blocks y 48 (by decide) (set.tree.tree.nonzero y
        (sub.mem inside)) (set.live y (sub.mem inside)) (by simp)
      apart := few
      keys := fun y inside => (pair_copied (node y inside)).1.trans (set.keys y (sub.mem inside))
      values := fun y inside =>
        (pair_copied (node y inside)).2.trans (set.values y (sub.mem inside))
      sorted := set.sorted.sublist sub }
  have second : Since H [(x, 48)] [(s, l)] 0 mid heap := .release gone
  have count : Copy m mid (h + 32#64) (h + 32#64) 8 := by
    refine changes_copy linked fun q touched => ?_
    simp only [List.map_cons, List.mem_cons, List.mem_map] at touched
    rcases touched with rfl | rfl | ⟨y, inside, rfl⟩
    · exact (gap _ (.head _)).mono_right number_part
    · region
    · exact (((List.pairwise_cons.mp set.apart).1 (y, 48)
        (List.mem_map_of_mem (f := fun x => (x, 48)) inside)).symm.mono
          (.head (by decide))).mono_right number_part
  refine ⟨middle.since second (by simp) (List.forall_mem_cons.mpr
    ⟨alone, List.forall_mem_singleton.mpr fun q inside => gap q (parts q inside)⟩),
    first.before second (List.forall_mem_singleton.mpr ⟨_, .head _, .refl⟩), ?_⟩
  have same : Copy mid heap h h 40 := fun _ lt => gone.keeps.byte middle.taken
    (fun a inside => ((List.forall_mem_cons.mpr ⟨alone _ (.head _),
      List.forall_mem_singleton.mpr (gap _ (.head _))⟩ :
        ∀ r ∈ [(x, 48), (s, l)], Apart r (h, 40)) a inside).reads) lt
  exact fun i lt => (copy_slice (o := 32) (k := 8) same (by decide) i lt).trans (count i lt)

end BtcLean.Impl.ISA.RV64.Chain
