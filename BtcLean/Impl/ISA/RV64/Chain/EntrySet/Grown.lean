import BtcLean.Impl.ISA.RV64.Chain.EntrySet.Extended
import BtcLean.Impl.ISA.RV64.Chain.EntrySet.PointersAt
import BtcLean.Impl.ISA.RV64.Chain.SetGrow

/-!
  # A new address in the set of changed entries on RV64

  Checked claims:
  * `NodesAt.grown`: the memory with the new node holds the nodes of the larger tree.
  * `sorted_grown`: the nodes stay in order.
  * `PointersAt.grown`: the memory with the new node holds the set with the new address. Only
    the stack and the nodes of the set have changed.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)} {h a k s : Word} {t t' : Shape}
  {key : Word → Word} {heap out mid fin e : Memory} {xs ys : List Word} {l : Nat}

/-- A link belongs to its node. -/
private theorem link_node {q : Word × Nat} (mem : q ∈ (s, l) :: (a :: h :: t.list).map links) :
    ∃ b ∈ (a, 40) :: (s, l) :: setParts h t.list, Part q b ∧
      (b.2 = l ∨ q = (b.1, 32)) := by
  simp only [List.map_cons, List.mem_cons, List.mem_map] at mem
  rcases mem with rfl | rfl | rfl | ⟨y, mem, rfl⟩
  · exact ⟨_, .tail _ (.head _), .refl, .inl rfl⟩
  · exact ⟨_, .head _, .head (by decide), .inr rfl⟩
  · exact ⟨(h, 40), by simp [setParts], .head (by decide), .inr rfl⟩
  · exact ⟨(y, 40), by simp [setParts, mem], .head (by decide), .inr rfl⟩

/-- The set with the new node `a` for the address `k`. The two functions of the library use
`l` bytes of the stack. -/
theorem NodesAt.grown (set : NodesAt p H h t key heap) (order : t.list = xs ++ ys)
    (grant : H.Grant [(s, l)] heap out 40 a) (stores : Changes [(a + 32#64, 8)] out mid)
    (value : readLE mid (a + 32#64) 8 = k)
    (linked : Changes ((s, l) :: (a :: h :: t.list).map links) mid fin)
    (counted : Changes [(h + 32#64, 8)] fin e) (tree : SetHeader fin h t')
    (order' : t'.list = xs ++ a :: ys) (stack : H.Owned heap s l)
    (gap : ∀ q ∈ setParts h t.list, Apart (s, l) q) (wide : 40 < l := by decide) :
    NodesAt p H h t' (Function.update key a k) e ∧
      Since H [] ((s, l) :: setParts h t.list) 1 heap e ∧
        Extended H heap t key k t' (Function.update key a k) ∧
          ∀ y ∈ t.list, Function.update key a k y = key y := by
  have since : Since H [] [(s, l)] 1 heap out := .grant grant
  have all : Changes ((a, 40) :: (s, l) :: setParts h t.list) out e := by
    refine ((stores.parts fun q mem => ?_).trans (linked.parts fun q mem => ?_)).trans
      (counted.parts fun q mem => ?_)
    · obtain rfl := List.mem_singleton.mp mem
      exact ⟨_, .head _, .at_ (s := (a, 40)) 32#64 8 (Nat.le_of_ble_eq_true rfl)⟩
    · obtain ⟨b, inside, part, _⟩ := link_node mem
      exact ⟨b, inside, part⟩
    · obtain rfl := List.mem_singleton.mp mem
      exact ⟨(h, 40), by simp [setParts], .at_ (s := (h, 40)) 32#64 8 (Nat.le_of_ble_eq_true rfl)⟩
  have taken : ∀ q ∈ (a, 40) :: (s, l) :: setParts h t.list, H.Owned out q.1 q.2 := by
    intro q mem
    simp only [List.mem_cons] at mem
    rcases mem with rfl | rfl | mem
    · exact H.inside _ _ _ grant.live
    · exact since.owned stack
    · exact since.owned (set.used q mem)
  have total : Since H [] ((s, l) :: setParts h t.list) 1 heap e :=
    (since.parts fun q mem => ⟨q, by simp_all, .refl⟩).trans (.changes all taken) (by simp)
      fun q mem => (List.mem_cons.mp mem).elim (fun same => .inr (same ▸ unused_grant grant))
        fun mem => .inl ⟨q, mem, .refl⟩
  have fresh := unused_grant grant
  have old (q : Word × Nat) (mem : q ∈ setParts h t.list) : Apart (a, 40) q :=
    fresh.apart (set.used q mem)
  have mem (y : Word) : y ∈ t'.list ↔ y = a ∨ y ∈ t.list := by
    rw [order, order']
    simp only [List.mem_append, List.mem_cons]
    tauto
  have nodeHead (z : Word) (mine : z = a ∨ z ∈ t.list) : Apart (h, 40) (z, 40) := by
    rcases mine with rfl | mine
    · exact (old (h, 40) (.head _)).symm
    · exact (List.pairwise_cons.mp set.apart).1 (z, 40) (List.mem_map_of_mem mine)
  have parts : ((a, 40) :: (s, l) :: setParts h t.list).Pairwise Apart :=
    List.pairwise_cons.mpr ⟨fun q mem => (List.mem_cons.mp mem).elim
      (fun same => same ▸ fresh.apart stack) (old q), List.pairwise_cons.mpr ⟨gap, set.apart⟩⟩
  have turn : Std.Symm Apart := ⟨fun _ _ gap => gap.symm⟩
  have slice (z : Word) : Part (z + 32#64, 8) (z, 40) :=
    .at_ (s := (z, 40)) 32#64 8 (Nat.le_of_ble_eq_true rfl)
  have last (z : Word) (mine : z = a ∨ z ∈ t.list) : Copy mid e (z + 32#64) (z + 32#64) 8 := by
    have inside : (z, 40) ∈ (a, 40) :: (s, l) :: setParts h t.list := by
      rcases mine with rfl | mine
      · exact .head _
      · simp [setParts, mine]
    refine copy_keep (changes_copy linked fun q mem => ?_) counted (by
      simpa using ((nodeHead z mine).mono (slice h)).mono_right (slice z))
    obtain ⟨b, within, part, kind⟩ := link_node mem
    by_cases same : b = (z, 40)
    · subst same
      rcases kind with wrong | rfl
      · exact absurd wrong wide.ne
      · region
    · exact ((parts.forall within inside same).mono part).mono_right (slice z)
  have links (z : Word) (part : Part (z, 32) (z, 40)) (gap : Apart (h, 40) (z, 40)) :
      Copy fin e z z 32 := changes_copy counted (by
    simpa using (gap.mono (slice h)).mono_right part)
  have inXs (y : Word) (inside : y ∈ xs) : y ∈ t.list := by simp [order, inside]
  have inYs (y : Word) (inside : y ∈ ys) : y ∈ t.list := by simp [order, inside]
  have other (y : Word) (inside : y ∈ t.list) : Function.update key a k y = key y :=
    Function.update_of_ne (fun same => by
      subst same
      exact absurd rfl (apart_ne (old (y, 40) (by simp [setParts, inside])) (by decide)
        (by decide))) _ _
  have mine : Function.update key a k a = k := Function.update_self ..
  have blocks := (Heap.same all taken).2.1
  refine ⟨⟨set.object, total.owned set.taken, tree.copied ?_ ?_, ?_, ?_, ?_, ?_⟩, total, ?_, other⟩
  · exact changes_copy counted (by
      simpa using (show Apart (h + 32#64, 8) (h, 32) by region))
  · exact fun y inside => links y (.head (by decide)) (nodeHead y ((mem y).mp inside))
  · intro y inside
    rcases (mem y).mp inside with rfl | inside
    · have := granted_own grant
      region
    · exact set.own y inside
  · intro y inside
    rcases (mem y).mp inside with rfl | inside
    · exact blocks ▸ grant.live
    · exact total.blocks y 40 (by decide) (set.tree.tree.nonzero y inside) (set.live y inside)
        (by simp)
  · obtain ⟨_, before⟩ := List.pairwise_cons.mp set.apart
    rw [order, List.map_append] at before
    obtain ⟨one, two, cross⟩ := List.pairwise_append.mp before
    refine List.pairwise_cons.mpr ⟨fun q inside => ?_, ?_⟩
    · obtain ⟨y, within, rfl⟩ := List.mem_map.mp inside
      exact nodeHead y ((mem y).mp within)
    rw [order', List.map_append, List.map_cons]
    refine List.pairwise_append.mpr ⟨one, List.pairwise_cons.mpr ⟨fun q inside => ?_, two⟩,
      fun q first b second => ?_⟩
    · obtain ⟨y, within, rfl⟩ := List.mem_map.mp inside
      exact old _ (by simp [setParts, inYs y within])
    · rcases List.mem_cons.mp second with rfl | second
      · obtain ⟨y, inside, rfl⟩ := List.mem_map.mp first
        exact (old _ (by simp [setParts, inXs y inside])).symm
      · exact cross q first b second
  · intro y inside
    have same := last y ((mem y).mp inside)
    rcases (mem y).mp inside with rfl | inside
    · rw [mine, ← value]
      rv_fact
    · have own : (y, 40) ∈ setParts h t.list := by simp [setParts, inside]
      have first : Copy heap out (y + 32#64) (y + 32#64) 8 :=
        since.copy (used_part (set.used _ own) (slice y)) (by
          simpa using (gap _ own).mono_right (slice y))
      have second : Copy out mid (y + 32#64) (y + 32#64) 8 := changes_copy stores (by
        simpa using ((old _ own).mono (slice a)).mono_right (slice y))
      rw [other y inside, ← set.holds y inside]
      rv_fact
  · refine ⟨?_, a, by rw [order, order']; exact List.perm_middle, fresh⟩
    rw [order, order', List.map_append, List.map_cons, mine,
      List.map_congr_left fun y inside => other y (inXs y inside),
      List.map_congr_left fun y inside => other y (inYs y inside), List.map_append]
    exact List.perm_middle

/-- The nodes stay in the order `S` if the element of the new node is between the elements of `xs`
and of `ys`. -/
theorem sorted_grown {S : Word → Word → Prop}
    (sorted : (xs ++ ys).Pairwise fun x y => S (key x) (key y)) (low : ∀ x ∈ xs, S (key x) k)
    (high : ∀ x ∈ ys, S k (key x)) (other : ∀ y ∈ xs ++ ys, Function.update key a k y = key y) :
    (xs ++ a :: ys).Pairwise fun x y =>
      S (Function.update key a k x) (Function.update key a k y) := by
  have mine : Function.update key a k a = k := Function.update_self ..
  have inXs (y : Word) (inside : y ∈ xs) := other y (List.mem_append_left _ inside)
  have inYs (y : Word) (inside : y ∈ ys) := other y (List.mem_append_right _ inside)
  obtain ⟨one, two, cross⟩ := List.pairwise_append.mp sorted
  refine List.pairwise_append.mpr ⟨?_, List.pairwise_cons.mpr ⟨fun y inside => ?_, ?_⟩, ?_⟩
  · exact one.imp_of_mem fun {a b} left right less => by rwa [inXs a left, inXs b right]
  · rw [mine, inYs y inside]
    exact high y inside
  · exact two.imp_of_mem fun {a b} left right less => by rwa [inYs a left, inYs b right]
  · intro y first z second
    rw [inXs y first]
    rcases List.mem_cons.mp second with rfl | second
    · rw [mine]
      exact low y first
    · rw [inYs z second]
      exact cross y first z second

/-- The set stays in order if the new address is between the addresses in `xs` and in `ys`. -/
theorem PointersAt.grown (set : PointersAt p H h t key heap) (order : t.list = xs ++ ys)
    (low : ∀ x ∈ xs, (key x).toNat < k.toNat) (high : ∀ x ∈ ys, k.toNat < (key x).toNat)
    (grant : H.Grant [(s, l)] heap out 40 a) (stores : Changes [(a + 32#64, 8)] out mid)
    (value : readLE mid (a + 32#64) 8 = k)
    (linked : Changes ((s, l) :: (a :: h :: t.list).map links) mid fin)
    (counted : Changes [(h + 32#64, 8)] fin e) (tree : SetHeader fin h t')
    (order' : t'.list = xs ++ a :: ys) (stack : H.Owned heap s l)
    (gap : ∀ q ∈ setParts h t.list, Apart (s, l) q) (wide : 40 < l := by decide) :
    PointersAt p H h t' (Function.update key a k) e ∧
      Since H [] ((s, l) :: setParts h t.list) 1 heap e ∧
        Extended H heap t key k t' (Function.update key a k) := by
  obtain ⟨nodes, total, perm, other⟩ := set.toNodesAt.grown order grant stores value linked
    counted tree order' stack gap wide
  refine ⟨⟨nodes, ?_⟩, total, perm⟩
  rw [order']
  exact sorted_grown (S := fun x y => x.toNat < y.toNat) (order ▸ set.sorted) low high
    (order ▸ other)

end BtcLean.Impl.ISA.RV64.Chain
