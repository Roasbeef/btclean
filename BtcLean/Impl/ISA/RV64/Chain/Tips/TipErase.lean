import BtcLean.Impl.ISA.RV64.Chain.EntrySet.Shrunk
import BtcLean.Impl.ISA.RV64.Chain.SinceAfter
import BtcLean.Impl.ISA.RV64.Chain.Tips.Dropped
import BtcLean.Impl.ISA.RV64.Chain.Tips.TipClear
import BtcLean.Impl.ISA.RV64.Chain.Tips.TipCover
import BtcLean.Impl.ISA.RV64.Chain.Tips.TipRange

/-!
  # The removal of a candidate tip in Core on RV64

  Checked claims:
  * `leads_tipErase`: `erase` removes the entry from the set. If the set does not have the entry,
    it stays as it is.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {h cell k x : Word} {t : Shape}
  {key : Word → Word} {R : Ranks} {m heap : Memory} {r u : Nat → Word} {xs ys : List Word}

/-- What the function may change. -/
abbrev tipEraseParts (h : Word) (t : Shape) (r : Nat → Word) : List (Word × Nat) :=
  (r 2 - 4288#64, 4288) :: setParts h t.list

/-- The set without the entry `k`. -/
def TipErased (p : Permissions) (H : Heap (Data p)) (h : Word) (t : Shape) (key : Word → Word)
    (k : Word) (S : List (Word × Nat)) (m fin : Memory) : Prop :=
  ∃ t' gone, Dropped t key k t' gone ∧ NodesAt p H h t' key fin ∧
    readLE fin (h + 32#64) 8 = BitVec.ofNat 64 t'.list.length ∧ Since H gone S 0 m fin

/-- The saved registers. -/
private def EraseSaved (p : Permissions) (lib : Library) (cell : Word) (r : Nat → Word)
    (heap : Memory) : Prop :=
  Host p lib cell heap ∧ ChainCode p heap ∧
    readLE heap (r 2 - 8#64) 8 = r 1 ∧ readLE heap (r 2 - 16#64) 8 = r 8 ∧
    readLE heap (r 2 - 24#64) 8 = r 9 ∧ readLE heap (r 2 - 32#64) 8 = r 18 ∧
    readLE heap (r 2 - 40#64) 8 = r 19 ∧ readLE heap (r 2 - 48#64) 8 = r 20 ∧
    readLE heap (r 2 - 56#64) 8 = readLE heap cell 8

/-- They survive a step that keeps the frame. -/
private theorem EraseSaved.copied (saved : EraseSaved p lib cell r m) (same : Frozen p m heap)
    (frame : Copy m heap (r 2 - 80#64) (r 2 - 80#64) 80) : EraseSaved p lib cell r heap := by
  obtain ⟨host, code, s1, s8, s9, s18, s19, s20, sg⟩ := saved
  have guard : Copy m heap cell cell 8 := fixed_copy same host.guardFixed
  exact ⟨host.frozen same, code.frozen same, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
    by rv_fact, by rv_fact, by rv_fact⟩

set_option maxRecDepth 65536 in
/-- The return of the function. -/
private theorem erase_exit (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4288#64, 4288))
    (saved : EraseSaved p lib cell r heap) (u2 : u 2 = r 2 - 80#64) (u20 : u 20 = cell)
    (kept : Keeps [3, 4, 21, 22, 23, 24, 25, 26, 27] u r)
    (keeps : H.Keeps (tipEraseParts h t r) m heap)
    (erased : TipErased p H h t key k (tipEraseParts h t r) m heap) :
    Leads p lib ⟨coreRV64TipEraseBase + 102#64, u, heap⟩
      (Handed H ⟨coreRV64TipEraseBase, r, m⟩ (tipEraseParts h t r) fun _ fin =>
        TipErased p H h t key k (tipEraseParts h t r) m fin) := by
  obtain ⟨host, code, s1, s8, s9, s18, s19, s20, sg⟩ := saved
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
  have code' := code.chain .tipErase
  rv_run code'
  rv_run code'
  exact handed_back link rfl (by rv_fact) (by rv_keeps) keeps erased

set_option maxRecDepth 65536 in
/-- The function takes the node `x` out of the tree. -/
private theorem erase_one (cover : TipCover p lib H) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4288#64, 4288))
    (stackTaken : H.Owned heap (r 2 - 4288#64) 4288) (saved : EraseSaved p lib cell r heap)
    (first : Since H [] [(r 2 - 4288#64, 4288)] 0 m heap) (nodes : NodesAt p H h t key heap)
    (gap : ∀ q ∈ setParts h t.list, Apart (r 2 - 4288#64, 4288) q)
    (count : readLE heap (h + 32#64) 8 = BitVec.ofNat 64 t.list.length)
    (order : t.list = xs ++ x :: ys) (here : key x = k) (others : ∀ y ∈ xs ++ ys, key y ≠ k)
    (object : h = r 10 + 8#64) (u2 : u 2 = r 2 - 80#64) (u8 : u 8 = x) (u9 : u 9 = r 10)
    (u18 : u 18 = ys.headD h) (u19 : u 19 = h) (u20 : u 20 = cell)
    (kept : Keeps [3, 4, 21, 22, 23, 24, 25, 26, 27] u r) :
    Leads p lib ⟨coreRV64TipEraseBase + 54#64, u, heap⟩
      (Handed H ⟨coreRV64TipEraseBase, r, m⟩ (tipEraseParts h t r) fun _ fin =>
        TipErased p H h t key k (tipEraseParts h t r) m fin) := by
  subst object
  have place : r 10 + 8#64 + 32#64 = r 10 + 40#64 := by rw [BitVec.add_assoc]; rfl
  rw [place] at count
  have ⟨host, code, s1, s8, s9, s18, s19, s20, sg⟩ := saved
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
  have own := nodes.object
  have code' := code.chain .tipErase
  have live : r 10 + 8#64 ≠ 0#64 := host.live (by region)
  rv_run code'
  rv_call (leads_treeNext (t := t) (h := r 10 + 8#64) (xs := xs) (x := x) (ys := ys) code.index
    (tree := nodes.tree) (nodup := nodes.nodup) (shown := nodes.shown) (live := live)
    (split := order)) with v heap1 changes1 v10
  obtain rfl : heap = heap1 := .symm <| funext fun a => changes1 a fun _ mem => nomatch mem
  have low : Part (r 2 - 80#64 - 4096#64, 4096) (r 2 - 4288#64, 4288) := by region
  have clear := fun q mem => (gap q mem).mono low
  have movable (w : Nat → Word) (w2 : w 2 = r 2 - 80#64) :
      Movable p (w 2 - 4096#64, 4096) ((r 10 + 8#64) :: t.list) := by
    rw [w2]
    exact nodes.movable clear
  have code' := code.chain .tipErase
  rv_run code'
  rv_call (leads_treeUnlink (t := t) (h := r 10 + 8#64) (xs := xs) (x := x) (ys := ys) cover.unlink
    (tree := nodes.tree) (own := movable _ ?_) (order := order)) with w heap2 linked result
  obtain ⟨w10, t', tree, order'⟩ := result
  have sub : t'.list.Sublist t.list := by
    rw [order', order]
    exact List.Sublist.append_left (List.sublist_cons_self x ys) xs
  obtain ⟨nodes2, second⟩ := nodes.relinked linked tree sub (used_part stackTaken low) clear
  have mem : x ∈ t.list := by simp [order]
  have real := nodes.tree.tree.nonzero x mem
  have block : H.block heap2 x 40 :=
    second.blocks x 40 (by decide) real (nodes.live x mem) (by simp)
  have code' := code.chain .tipErase
  rv_run code'
  rv_heap (leads_delete (H := H) (n := 40) cover.heaps) with q heap3 after others3 gone
  have turn : Std.Symm Apart := ⟨fun _ _ gap => gap.symm⟩
  have nodup : t.list.Nodup := (List.nodup_cons.mp nodes.nodup).2
  have out : x ∉ t'.list := by
    rw [order, List.nodup_middle] at nodup
    rw [order']
    exact (List.nodup_cons.mp nodup).1
  have parts (q : Word × Nat) (inside : q ∈ setParts (r 10 + 8#64) t'.list) :
      q ∈ setParts (r 10 + 8#64) t.list :=
    ((sub.map fun x => (x, 40)).cons_cons (r 10 + 8#64, 40)).mem inside
  have alone (q : Word × Nat) (inside : q ∈ setParts (r 10 + 8#64) t'.list) : Apart (x, 40) q := by
    refine nodes.apart.forall (node_part mem) (parts q inside) ?_
    rintro rfl
    rcases List.mem_cons.mp inside with same | inside
    · exact (List.nodup_cons.mp nodes.nodup).1 ((Prod.mk.inj same).1 ▸ mem)
    · obtain ⟨y, inside, same⟩ := List.mem_map.mp inside
      exact out ((Prod.mk.inj same).1 ▸ inside)
  have third : Since H [(x, 40)] [(r 2 - 80#64 - 4096#64, 4096)] 0 heap2 heap3 := .release gone
  have nodes3 := nodes2.across third (by simp) (List.forall_mem_cons.mpr
    ⟨alone, List.forall_mem_singleton.mpr fun q inside => clear q (parts q inside)⟩)
  have slice : Part (r 10 + 40#64, 8) (r 10 + 8#64, 40) := by region
  have count2 : readLE heap2 (r 10 + 40#64) 8 = BitVec.ofNat 64 t.list.length := by
    have same : Copy heap heap2 (r 10 + 40#64) (r 10 + 40#64) 8 := by
      refine changes_copy linked fun q inside => ?_
      simp only [List.map_cons, List.mem_cons, List.mem_map] at inside
      rcases inside with rfl | rfl | ⟨y, inside, rfl⟩
      · exact (clear _ (.head _)).mono_right slice
      · region
      · exact (((List.pairwise_cons.mp nodes.apart).1 (y, 40)
          (List.mem_map_of_mem (f := fun x => (x, 40)) inside)).symm.mono
            (.head (by decide))).mono_right slice
    rv_fact
  have count3 : readLE heap3 (r 10 + 40#64) 8 = BitVec.ofNat 64 t.list.length := by
    have same : Copy heap2 heap3 (r 10 + 8#64) (r 10 + 8#64) 40 :=
      keeps_copy others3 nodes2.taken (List.forall_mem_cons.mpr
        ⟨alone _ (.head _), List.forall_mem_singleton.mpr (clear _ (.head _))⟩)
    rv_fact
  have code' := code.chain .tipErase
  rv_run code' 54 102
  have fewer : BitVec.ofNat 64 t.list.length + 18446744073709551615#64 =
      BitVec.ofNat 64 t'.list.length := by
    have : t.list.length = t'.list.length + 1 := by
      rw [order, order', List.length_append, List.length_append, List.length_cons]
      omega
    rw [this, BitVec.ofNat_add, BitVec.add_assoc]
    exact BitVec.add_zero _
  have frame : Part (r 2 - 80#64, 80) (r 2 - 4288#64, 4288) := by region
  have far := fun q inside => (gap q inside).symm.mono_right frame
  have saved3 : EraseSaved p lib cell r heap3 := by
    refine (saved.copied (changes_frozen linked ?_) (changes_copy linked ?_)).copied after
      (keeps_copy others3 (second.owned (used_part stackTaken frame)) (List.forall_mem_cons.mpr
        ⟨far _ (node_part mem), List.forall_mem_singleton.mpr (by region)⟩))
    · have mine : Span p.writable (r 2 - 80#64 - 4096#64) 4096 := by region
      refine List.forall_mem_cons.mpr ⟨mine, fun q inside => ?_⟩
      obtain ⟨y, one, rfl⟩ := List.mem_map.mp inside
      exact ((movable u u2).own y one).write
    · refine List.forall_mem_cons.mpr ⟨by region, fun q inside => ?_⟩
      obtain ⟨y, one, rfl⟩ := List.mem_map.mp inside
      exact (far (y, 40) (List.mem_map_of_mem (f := fun x => (x, 40)) one)).mono
        (.head (by decide))
  rw [fewer]
  refine leads_pause (known := fun fin => Changes [(r 10 + 40#64, 8)] heap3 fin ∧
    readLE fin (r 10 + 40#64) 8 = BitVec.ofNat 64 t'.list.length) ⟨by region, by rv_fact⟩ ?_
  rintro fin ⟨stores, count4⟩
  obtain ⟨nodes4, fourth⟩ := nodes3.counted (by rwa [place])
  have mine : Span p.writable (r 10 + 40#64) 8 := by region
  have saved4 : EraseSaved p lib cell r fin := saved3.copied
    (changes_frozen stores (List.forall_mem_singleton.mpr mine))
    (changes_copy stores (List.forall_mem_singleton.mpr ((far _ (.head _)).mono slice)))
  have total : Since H [(x, 40)] (tipEraseParts (r 10 + 8#64) t r) 0 m fin := by
    refine ((((first.parts (List.forall_mem_singleton.mpr ⟨_, .head _, .refl⟩)).trans second
      (by simp) ?_).before third ?_).after fourth ?_)
    · exact List.forall_mem_cons.mpr ⟨.inl ⟨_, .head _, low⟩, fun q inside =>
        .inl ⟨q, .tail _ inside, .refl⟩⟩
    · exact List.forall_mem_singleton.mpr ⟨_, .head _, low⟩
    · exact List.forall_mem_singleton.mpr (.inl ⟨_, .tail _ (.head _), .refl⟩)
  refine erase_exit link stack saved4 (by rv_fact) (by rv_fact) (by rv_keeps)
    (total.keeps.parts ?_) ⟨t', _, .inr ⟨xs, x, ys, order, here, others, order', rfl⟩, nodes4,
      by rwa [place], total⟩
  exact List.forall_mem_cons.mpr ⟨⟨_, .tail _ (node_part mem), .refl⟩, fun q inside =>
    ⟨q, inside, .refl⟩⟩

set_option maxRecDepth 65536 in
/-- The function removes the only node, or finds that the set is empty already. -/
private theorem erase_all (cover : TipCover p lib H) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4288#64, 4288))
    (stackTaken : H.Owned heap (r 2 - 4288#64) 4288) (saved : EraseSaved p lib cell r heap)
    (first : Since H [] [(r 2 - 4288#64, 4288)] 0 m heap)
    (nodes : NodesAt p H (r 10 + 8#64) t key heap)
    (gap : ∀ q ∈ setParts (r 10 + 8#64) t.list, Apart (r 2 - 4288#64, 4288) q)
    (only : t.list = [] ∨ t.list = [x] ∧ key x = k) (u2 : u 2 = r 2 - 80#64) (u9 : u 9 = r 10)
    (u18 : u 18 = r 10 + 8#64) (u20 : u 20 = cell)
    (kept : Keeps [3, 4, 21, 22, 23, 24, 25, 26, 27] u r) :
    Leads p lib ⟨coreRV64TipEraseBase + 138#64, u, heap⟩
      (Handed H ⟨coreRV64TipEraseBase, r, m⟩ (tipEraseParts (r 10 + 8#64) t r) fun _ fin =>
        TipErased p H (r 10 + 8#64) t key k (tipEraseParts (r 10 + 8#64) t r) m fin) := by
  have ⟨host, code, s1, s8, s9, s18, s19, s20, sg⟩ := saved
  have own := nodes.object
  have low : Part (r 2 - 80#64 - 4208#64, 4208) (r 2 - 4288#64, 4288) := by region
  have clear := fun q mem => (gap q mem).mono low
  have owns := nodes.own
  have blocks := nodes.live
  have apart (y : Word) (mem : y ∈ t.list) : Apart (r 2 - 80#64 - 4208#64, 4208) (y, 40) :=
    clear _ (node_part mem)
  have keep := host.keep
  have taken := used_part stackTaken low
  have tree := nodes.tree.tree
  rw [BitVec.add_assoc, show 8#64 + 8#64 = 16#64 from rfl] at tree
  have small : t.list.length ≤ 1 := by rcases only with only | ⟨only, _⟩ <;> simp [only]
  have code' := code.chain .tipErase
  rv_run code'
  rv_heap (leads_tipClear (t := t) (q := r 10 + 8#64) host code cover.heaps (small := small))
    with v heap1 after others gone
  have code' := code.chain .tipErase
  have head : Copy heap heap1 (r 10 + 8#64) (r 10 + 8#64) 40 := by
    refine keeps_copy others nodes.taken fun q inside => ?_
    rcases List.mem_append.mp inside with inside | inside
    · obtain ⟨y, mem, rfl⟩ := List.mem_map.mp inside
      exact ((List.pairwise_cons.mp nodes.apart).1 (y, 40)
        (List.mem_map_of_mem (f := fun x => (x, 40)) mem)).symm
    · rw [List.mem_singleton.mp inside]
      exact clear _ (.head _)
  have red := nodes.tree.color
  rv_run code' 102
  refine leads_pause (known := fun fin => Changes [(r 10 + 8#64, 40)] heap1 fin ∧
    readLE fin (r 10 + 8#64) 4 = 0#64 ∧ readLE fin (r 10 + 16#64) 8 = 0#64 ∧
    readLE fin (r 10 + 24#64) 8 = r 10 + 8#64 ∧ readLE fin (r 10 + 32#64) 8 = r 10 + 8#64 ∧
    readLE fin (r 10 + 40#64) 8 = 0#64) ⟨by region, by rv_fact, by rv_fact, by rv_fact,
      by rv_fact, by rv_fact⟩ ?_
  rintro fin ⟨stores, color, root, front, back, count⟩
  have second : Since H (smallNodes t.list) [(r 2 - 80#64 - 4208#64, 4208)] 0 heap heap1 := gone
  have held : H.Owned heap1 (r 10 + 8#64) 40 := fun i lt =>
    second.used _ (nodes.taken i lt) (outside_iff.mpr fun q inside hit => by
      obtain ⟨y, mem, rfl⟩ := List.mem_map.mp inside
      exact (List.pairwise_cons.mp nodes.apart).1 (y, 40)
        (List.mem_map_of_mem (f := fun x => (x, 40)) mem) _ (hits_offset lt) hit)
  have third : Since H [] [(r 10 + 8#64, 40)] 0 heap1 fin := .changes stores
    (List.forall_mem_singleton.mpr held)
  have total : Since H (smallNodes t.list) (tipEraseParts (r 10 + 8#64) t r) 0 m fin :=
    ((first.parts (T := tipEraseParts (r 10 + 8#64) t r)
      (List.forall_mem_singleton.mpr ⟨_, .head _, .refl⟩)).before second
        (List.forall_mem_singleton.mpr ⟨_, .head _, low⟩)).after third
          (List.forall_mem_singleton.mpr (.inl ⟨_, .tail _ (.head _), .refl⟩))
  have empty : NodesAt p H (r 10 + 8#64) .leaf key fin := by
    refine ⟨own, third.owned held, ⟨color, ?_, ?_, ?_, rfl, 0, rfl⟩,
      by simp [Shape.list], by simp [Shape.list], by simp [setParts, Shape.list],
      by simp [Shape.list]⟩
    · rw [BitVec.add_assoc]
      exact root
    · rw [BitVec.add_assoc]
      exact front
    · rw [BitVec.add_assoc]
      exact back
  have frame : Part (r 2 - 80#64, 80) (r 2 - 4288#64, 4288) := by region
  have far := fun q inside => (gap q inside).symm.mono_right frame
  have mine : Span p.writable (r 10 + 8#64) 40 := by region
  have saved2 : EraseSaved p lib cell r fin := by
    refine (saved.copied after (keeps_copy others (used_part stackTaken frame) ?_)).copied
      (changes_frozen stores (List.forall_mem_singleton.mpr mine))
      (changes_copy stores (List.forall_mem_singleton.mpr (far _ (.head _))))
    intro q inside
    rcases List.mem_append.mp inside with inside | inside
    · obtain ⟨y, mem, rfl⟩ := List.mem_map.mp inside
      exact far _ (node_part mem)
    · rw [List.mem_singleton.mp inside]
      region
  refine erase_exit link stack saved2 (by rv_fact) (by rv_fact) (by rv_keeps)
    (total.keeps.parts ?_) ⟨.leaf, _, ?_, empty, by rw [BitVec.add_assoc]; exact count, total⟩
  · intro q inside
    refine ⟨q, ?_, .refl⟩
    rcases List.mem_append.mp inside with inside | inside
    · exact .tail _ (.tail _ inside)
    · exact inside
  · rcases only with only | ⟨only, same⟩
    · exact .inl ⟨by simp [only], by rw [only]; rfl, by rw [only]; rfl⟩
    · exact .inr ⟨[], x, [], only, same, by simp, rfl, by rw [only]; rfl⟩

/-- Only a list without nodes begins with the header. -/
private theorem headed {l : List Word} (out : h ∉ l) (same : l.headD h = h) : l = [] := by
  cases l with
  | nil => rfl
  | cons y ys => exact absurd (.head _) ((show y = h from same) ▸ out)

set_option maxRecDepth 65536 in
/-- `erase` removes the entry with its address at A1 from the set at A0. -/
theorem leads_tipErase (host : Host p lib cell m) (code : ChainCode p m) (cover : TipCover p lib H)
    (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4288#64, 4288))
    (site : TipSearch p H (r 2 - 4288#64, 4288) (r 10 + 8#64) t key R k (r 11) m)
    (sorted : t.list.Pairwise fun x y => R.Less (key x) (key y))
    (count : readLE m (r 10 + 40#64) 8 = BitVec.ofNat 64 t.list.length) :
    Leads p lib ⟨coreRV64TipEraseBase, r, m⟩
      (Handed H ⟨coreRV64TipEraseBase, r, m⟩ (tipEraseParts (r 10 + 8#64) t r) fun _ fin =>
        TipErased p H (r 10 + 8#64) t key k (tipEraseParts (r 10 + 8#64) t r) m fin) := by
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
  have code' := code.chain .tipErase
  have object := site.nodes.object
  rv_run code'
  refine leads_pause (known := fun heap => Changes [(r 2 - 80#64, 80)] m heap ∧
    EraseSaved p lib cell r heap) ⟨by region, host, code, by rv_fact, by rv_fact, by rv_fact,
      by rv_fact, by rv_fact, by rv_fact, by rv_fact⟩ ?_
  rintro heap ⟨step, saved⟩
  have ⟨host, code, s1, s8, s9, s18, s19, s20, sg⟩ := saved
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
  have low : Part (r 2 - 80#64 - 192#64, 192) (r 2 - 4288#64, 4288) := by region
  have frame : Part (r 2 - 80#64, 80) (r 2 - 4288#64, 4288) := by region
  have wide : Changes [(r 2 - 4288#64, 4288)] m heap :=
    step.parts (List.forall_mem_singleton.mpr ⟨_, .head _, frame⟩)
  have site1 := site.changed wide
  rv_call (leads_tipRange host code (site := site1.part low) (sorted := sorted)) with v heap1
    step1 found
  have wide1 : Changes [(r 2 - 4288#64, 4288)] heap heap1 :=
    step1.parts (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩)
  have same1 : Frozen p heap heap1 := changes_frozen wide1 (List.forall_mem_singleton.mpr
    stack.write)
  replace saved : EraseSaved p lib cell r heap1 := saved.copied same1 (changes_copy step1
    (List.forall_mem_singleton.mpr (by region)))
  have site2 := site1.changed wide1
  have nodes := site2.nodes
  have first : Since H [] [(r 2 - 4288#64, 4288)] 0 m heap1 :=
    .changes (wide.trans wide1) (List.forall_mem_singleton.mpr site.taken)
  have front : readLE heap1 (r 10 + 24#64) 8 = t.list.headD (r 10 + 8#64) := by
    have := nodes.tree.first
    rwa [BitVec.add_assoc] at this
  have gap := site.gap
  have count1 : readLE heap1 (r 10 + 8#64 + 32#64) 8 = BitVec.ofNat 64 t.list.length := by
    have head : Copy m heap1 (r 10 + 8#64) (r 10 + 8#64) 40 :=
      first.copy site.nodes.taken (List.forall_mem_singleton.mpr (gap _ (.head _)))
    rw [BitVec.add_assoc]
    rv_fact
  obtain ⟨out, nodup⟩ := List.nodup_cons.mp nodes.nodup
  obtain ⟨a, v10⟩ : ∃ a, v 10 = a := ⟨_, rfl⟩
  obtain ⟨b, v11⟩ : ∃ b, v 11 = b := ⟨_, rfl⟩
  rw [v10, v11] at found
  obtain ⟨xs, zs, ys, order, one, two, less, more, kind⟩ := found
  have code' := code.chain .tipErase
  have away : ∀ y ∈ xs ++ ys, key y ≠ k := fun y mem same => by
    rcases List.mem_append.mp mem with mem | mem
    · exact R.less_irrefl (same ▸ less y mem)
    · exact R.less_irrefl (same ▸ more y mem)
  have next (w : Nat → Word) (w2 : w 2 = r 2 - 80#64) (w8 : w 8 = a) (w10 : w 10 = a)
      (w9 : w 9 = r 10) (w18 : w 18 = b) (w20 : w 20 = cell)
      (kept : Keeps [3, 4, 21, 22, 23, 24, 25, 26, 27] w r) :
      Leads p lib ⟨coreRV64TipEraseBase + 46#64, w, heap1⟩
        (Handed H ⟨coreRV64TipEraseBase, r, m⟩ (tipEraseParts (r 10 + 8#64) t r) fun _ fin =>
          TipErased p H (r 10 + 8#64) t key k (tipEraseParts (r 10 + 8#64) t r) m fin) := by
    have total : Since H [] (tipEraseParts (r 10 + 8#64) t r) 0 m heap1 :=
      first.parts (List.forall_mem_singleton.mpr ⟨_, .head _, .refl⟩)
    rcases kind with rfl | ⟨rfl, here⟩
    · have same : a = b := one.trans two.symm
      rv_run code' 102
      rw [ite_eq_left same]
      refine erase_exit link stack saved (by rv_fact) (by rv_fact) (by rv_keeps) total.keeps
        ⟨t, [], .inl ⟨fun y mem => away y ?_, rfl, rfl⟩, nodes, count1, total⟩
      rwa [order] at mem
    · have differs : a ≠ b := fun same => by
        rw [order, List.singleton_append, List.nodup_middle] at nodup
        have mem : a ∈ t.list := by simp [order]
        cases ys with
        | nil =>
          rw [show a = r 10 + 8#64 from same.trans two] at mem
          exact out mem
        | cons y ys =>
          have : a = y := same.trans two
          exact (List.nodup_cons.mp nodup).1 (this ▸ List.mem_append_right _ (.head _))
      rv_run code' 54 102
      rw [ite_eq_right differs]
      exact erase_one (x := a) (xs := xs) (ys := ys) cover link stack
        (first.owned site.taken) saved first nodes gap count1 order here away rfl (by rv_fact)
        (by rv_fact) (by rv_fact) (Eq.trans (b := b) (by rv_fact) two) (by rv_fact) (by rv_fact)
        (by rv_keeps)
  rv_run code' 46 130
  refine leads_branch (fun same => ?_) fun _ => ?_
  · rv_run code' 46 138
    refine leads_branch (fun last => ?_) fun _ => ?_
    · refine erase_all (x := a) cover link stack (first.owned site.taken) saved first nodes gap
        ?_ (by rv_fact) (by rv_fact) (Eq.trans (b := b) (by rv_fact) last) (by rv_fact)
        (by rv_keeps)
      obtain rfl := headed (fun mem => out (by simp [order, mem])) (two.symm.trans last)
      rcases kind with rfl | ⟨rfl, here⟩
      · exact .inl (headed out (same.symm.trans one))
      · refine .inr ⟨?_, here⟩
        have first : a = t.list.headD (r 10 + 8#64) := same
        cases xs with
        | nil => exact order
        | cons y xs =>
          rw [order] at first nodup
          have : a = y := first
          refine absurd ?_ (List.nodup_cons.mp nodup).1
          simp [← this]
    · exact next _ (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact)
        (by rv_keeps)
  · exact next _ (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact)
      (by rv_keeps)

end BtcLean.Impl.ISA.RV64.Chain
