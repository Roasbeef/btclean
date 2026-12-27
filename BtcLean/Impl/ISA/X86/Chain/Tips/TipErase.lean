import BtcLean.Impl.ISA.RV64.Chain.EntrySet.Removed
import BtcLean.Impl.ISA.RV64.Chain.SinceAfter
import BtcLean.Impl.ISA.RV64.Chain.Tips.TipErase
import BtcLean.Impl.ISA.X86.Chain.Tips.TipClear
import BtcLean.Impl.ISA.X86.Chain.Tips.TipCover
import BtcLean.Impl.ISA.X86.Chain.Tips.TipRange
import BtcLean.Impl.ISA.X86.Chain.TreeNext

/-!
  # The removal of a candidate tip in Core on x86-64

  Checked claims:
  * `leads_tipErase`: `erase` removes the entry from the set. If the set does not have the entry,
    it stays as it is.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (NodesAt Ranks SetHeader Shape Since TipErased TipSearch
  changes_copy changes_frozen copy_trans fixed_copy keeps_copy links node_part setParts smallNodes
  used_part Movable)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {h fs k x : Word} {t : Shape}
  {key : Word → Word} {R : Ranks} {m mid heap : Memory} {r u : Nat → Word} {f g : Flags}
  {xs ys : List Word} {b : Word × Nat}

/-- What the function may change. -/
abbrev tipEraseParts (h : Word) (t : Shape) (r : Nat → Word) : List (Word × Nat) :=
  (r 4 - 4280#64, 4280) :: setParts h t.list

/-- The part of the stack below the frame of the function. -/
private abbrev below (r : Nat → Word) : Word × Nat := (r 4 - 4280#64, 4224)

/-- The saved registers. -/
private def EraseSaved (p : Permissions) (fs : Word) (r : Nat → Word) (m heap : Memory) : Prop :=
  ChainCode p heap ∧ readLE heap (r 4) 8 = readLE m (r 4) 8 ∧
    readLE heap (r 4 - 8#64) 8 = r 14 ∧ readLE heap (r 4 - 16#64) 8 = r 13 ∧
    readLE heap (r 4 - 24#64) 8 = r 12 ∧ readLE heap (r 4 - 32#64) 8 = r 5 ∧
    readLE heap (r 4 - 40#64) 8 = r 3 ∧
    readLE heap (r 4 - 48#64) 8 = readLE heap (fs + 40#64) 8

/-- They survive a step that keeps the frame. -/
private theorem EraseSaved.copied (saved : EraseSaved p fs r m mid) (host : Host p lib fs)
    (same : Frozen (user p) mid heap) (frame : Copy mid heap (r 4 - 48#64) (r 4 - 48#64) 56) :
    EraseSaved p fs r m heap := by
  obtain ⟨code, back, s14, s13, s12, s5, s3, sg⟩ := saved
  have guard := fixed_copy (p := user p) same host.guardFixed
  exact ⟨code.frozen same, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact,
    by x_fact⟩

/-- The memory before the function removes a node. -/
private def EraseState (p : Permissions) (H : Heap (UserData p)) (fs h : Word) (t : Shape)
    (key : Word → Word) (r : Nat → Word) (m heap : Memory) : Prop :=
  EraseSaved p fs r m heap ∧ Since H [] [(r 4 - 4280#64, 4280)] 0 m heap ∧
    NodesAt (user p) H h t key heap ∧
      readLE heap (h + 32#64) 8 = BitVec.ofNat 64 t.list.length

/-- The caller's stack is in use, and the set is not on it. -/
private def EraseSite (p : Permissions) (H : Heap (UserData p)) (h : Word) (t : Shape)
    (r : Nat → Word) (m : Memory) : Prop :=
  Canonical (readLE m (r 4) 8) ∧ Owned (reads p) (writes p) 16 (r 4 - 4280#64, 4280) ∧
    Shown (reads p) 8 (r 4, 8) ∧ H.Owned m (r 4 - 4280#64) 4288 ∧
      ∀ q ∈ setParts h t.list, Apart (r 4 - 4280#64, 4288) q

/-- A step that changes only the stack below the frame. -/
private theorem EraseState.step (state : EraseState p H fs h t key r m mid)
    (host : Host p lib fs) (site : EraseSite p H h t r m) (step : Changes [b] mid heap)
    (inner : Part b (below r)) : EraseState p H fs h t key r m heap := by
  obtain ⟨saved, first, nodes, count⟩ := state
  obtain ⟨_, stack, _, taken, gap⟩ := site
  replace step : Changes [below r] mid heap :=
    step.parts (List.forall_mem_singleton.mpr ⟨_, .head _, inner⟩)
  have part : Part (below r) (r 4 - 4280#64, 4288) := .head (by decide)
  have second : Since H [] [below r] 0 mid heap :=
    .changes step (List.forall_mem_singleton.mpr (used_part (first.owned taken) part))
  have away := List.forall_mem_singleton (p := fun q => ∀ s ∈ setParts h t.list, Apart q s).mpr
    fun q mem => (gap q mem).mono part
  refine ⟨saved.copied host (changes_frozen (p := user p) step (by simpa using by region))
    (changes_copy step (by simpa using by region)), first.trans second (by simp)
      (List.forall_mem_singleton.mpr (.inl ⟨_, .head _, .head (by decide)⟩)),
        nodes.since second away, ?_⟩
  have copy : Copy mid heap (h + 32#64) (h + 32#64) 8 := changes_copy step
    (List.forall_mem_singleton.mpr ((away _ (.head _) _ (.head _)).mono_right (by region)))
  rw [← count]
  x_fact

/-- A return of a block may use more of the stack. -/
private theorem release_wider {S T : List (Word × Nat)} {n : Nat} {a : Word}
    (gone : H.Release S m heap a n) (wide : ∀ q ∈ S, ∃ s ∈ T, Part q s) :
    H.Release T m heap a n :=
  { gone with
    kept := fun x taken off => gone.kept x taken (outside_iff.mpr fun q mem hit => by
      rcases List.mem_cons.mp mem with rfl | mem
      · exact outside_iff.mp off _ (.head _) hit
      · obtain ⟨s, inside, part⟩ := wide q mem
        exact outside_iff.mp off s (.tail _ inside) (part x hit)) }

set_option maxRecDepth 65536 in
/-- The return of the function. -/
private theorem erase_exit (host : Host p lib fs) (site : EraseSite p H h t r m)
    (saved : EraseSaved p fs r m heap) (u4 : u 4 = r 4 - 56#64) (df : Forward u)
    (kept : Keeps [15] u r) (keeps : H.Keeps (tipEraseParts h t r) m heap)
    (erased : TipErased (user p) H h t key k (tipEraseParts h t r) m heap) :
    Leads p lib ⟨coreAMD64TipEraseBase + 112#64, u, g, heap, fs⟩
      (Handed H ⟨coreAMD64TipEraseBase, r, f, m, fs⟩ (tipEraseParts h t r) fun _ fin =>
        TipErased (user p) H h t key k (tipEraseParts h t r) m fin) := by
  obtain ⟨code, back, s14, s13, s12, s5, s3, sg⟩ := saved
  obtain ⟨link, stack, top, _⟩ := site
  have ⟨guard, guardFixed, keep, bytes, null⟩ := host
  have code' := code.chain .tipErase
  x_run code'
  x_run code'
  exact handed_back (by x_fact) (by x_fact) (by x_keeps) (by x_fact) keeps erased

set_option maxRecDepth 65536 in
/-- The function takes the node `x` out of the tree. -/
private theorem erase_one (host : Host p lib fs) (cover : TipCover p lib H)
    (site : EraseSite p H h t r m) (state : EraseState p H fs h t key r m heap)
    (order : t.list = xs ++ x :: ys) (here : key x = k) (others : ∀ y ∈ xs ++ ys, key y ≠ k)
    (object : h = r 7 + 8#64) (u4 : u 4 = r 4 - 56#64) (u3 : u 3 = x) (u14 : u 14 = r 7)
    (u5 : u 5 = ys.headD h) (u12 : u 12 = h) (df : Forward u) (kept : Keeps [15] u r) :
    Leads p lib ⟨coreAMD64TipEraseBase + 64#64, u, g, heap, fs⟩
      (Handed H ⟨coreAMD64TipEraseBase, r, f, m, fs⟩ (tipEraseParts h t r) fun _ fin =>
        TipErased (user p) H h t key k (tipEraseParts h t r) m fin) := by
  subst object
  have place : r 7 + 8#64 + 32#64 = r 7 + 40#64 := by rw [BitVec.add_assoc]; rfl
  have ⟨link, stack, top, taken, gap⟩ := site
  have ⟨guard, guardFixed, keep, bytes, null⟩ := host
  have code := state.1.1
  have code' := code.chain .tipErase
  x_run code'
  refine leads_pause (known := fun e => Changes [(r 4 - 64#64, 8)] heap e ∧
    readLE e (r 4 - 64#64) 8 = 4142955#64) ⟨by region, by x_fact⟩ ?_
  clear code code'
  rintro e ⟨push, ret⟩
  replace state := state.step host site push (by region)
  clear push
  have nodes := state.2.2.1
  have code := state.1.1
  have own : Owned (reads p) (writes p) 8 (r 7 + 8#64, 40) := nodes.object
  have live : r 7 + 8#64 ≠ 0#64 := host.live (by region)
  x_call (leads_treeNext (t := t) (h := r 7 + 8#64) (xs := xs) (x := x) (ys := ys) code.index
    (tree := nodes.tree) (nodup := nodes.nodup) (shown := nodes.shown) (live := live)
    (split := order)) with v e1 changes v0
  obtain rfl : e = e1 := .symm <| funext fun a => changes a fun _ mem => nomatch mem
  have code' := code.chain .tipErase
  x_run code'
  refine leads_pause (known := fun e1 => Changes [(r 4 - 64#64, 8)] e e1 ∧
    readLE e1 (r 4 - 64#64) 8 = 4142969#64) ⟨by region, by x_fact⟩ ?_
  clear code code' changes nodes ret
  rintro e1 ⟨push, ret⟩
  replace state := state.step host site push (by region)
  clear push
  have ⟨saved, first, nodes, count⟩ := state
  rw [place] at count
  have code := saved.1
  have inner : Part (below r) (r 4 - 4280#64, 4288) := .head (by decide)
  have away (q : Word × Nat) (mem : q ∈ setParts (r 7 + 8#64) t.list) : Apart (below r) q :=
    (gap q mem).mono inner
  have used : H.Owned e1 (r 4 - 4280#64) 4224 := used_part (first.owned taken) inner
  have low : Part (r 4 + 18446744073709551552#64 - 4096#64, 4104) (below r) := by region
  have movable : Movable (user p) (r 4 + 18446744073709551552#64 - 4096#64, 4104)
      ((r 7 + 8#64) :: t.list) := nodes.movable fun q mem => (away q mem).mono low
  x_call (leads_treeUnlink (t := t) (h := r 7 + 8#64) (xs := xs) (x := x) (ys := ys) cover.unlink
    (tree := nodes.tree) (order := order)) with w e2 linked result
  obtain ⟨w0, t', tree, order'⟩ := result
  have mem : x ∈ t.list := by simp [order]
  replace linked : Changes (below r :: ((r 7 + 8#64) :: t.list).map links) e1 e2 :=
    linked.parts (List.forall_mem_cons.mpr ⟨⟨_, .head _, by region⟩,
      fun q mem => ⟨q, .tail _ mem, .refl⟩⟩)
  have code' := code.chain .tipErase
  x_run code'
  refine leads_pause (known := fun e3 => Changes [(r 4 - 64#64, 8)] e2 e3 ∧
    readLE e3 (r 4 - 64#64) 8 = 4142982#64 ∧ ChainCode p e3) ⟨by region, by x_fact, code⟩ ?_
  clear code code' ret
  rintro e3 ⟨push, ret, code⟩
  have still (b : Word) (mem : b ∈ (r 7 + 8#64) :: t.list) : Copy e2 e3 b b 32 := by
    refine changes_copy push (List.forall_mem_singleton.mpr
      (((away (b, 40) ?_).mono (by region)).mono_right (.head (by decide))))
    rcases List.mem_cons.mp mem with rfl | mem
    · exact .head _
    · exact node_part mem
  replace tree := tree.copied (still _ (.head _)) fun y mem => still y (.tail _ (by
    rw [order'] at mem
    exact order ▸ (List.Sublist.append_left (List.sublist_cons_self x ys) xs).mem mem))
  replace linked := linked.trans (push.parts (List.forall_mem_singleton.mpr
    ⟨_, .head _, by region⟩))
  obtain ⟨_, second, block, _⟩ := nodes.unlinked linked tree order order' used away
  x_heap (leads_delete (H := H) (n := 40) cover.heaps) with q e4 after others3 gone
  replace gone : H.Release [below r] e3 e4 x 40 :=
    release_wider gone (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩)
  obtain ⟨nodes4, third, same⟩ := nodes.freed linked tree order order' used away gone
  rw [place] at same
  have count4 : readLE e4 (r 7 + 40#64) 8 = BitVec.ofNat 64 t.list.length := by x_fact
  have fewer : BitVec.ofNat 64 t.list.length + 18446744073709551615#64 =
      BitVec.ofNat 64 t'.list.length := by
    have : t.list.length = t'.list.length + 1 := by
      rw [order, order', List.length_append, List.length_append, List.length_cons]
      omega
    rw [this, BitVec.ofNat_add, BitVec.add_assoc]
    exact BitVec.add_zero _
  have frame : Part (r 4 - 48#64, 56) (r 4 - 4280#64, 4288) := by region
  have far := fun q inside => (gap q inside).symm.mono_right frame
  have mine : RV64.Span (writes p) (r 4 - 4280#64) 4224 := by region
  have saved4 : EraseSaved p fs r m e4 := by
    refine (saved.copied host (changes_frozen (p := user p) linked ?_)
      (changes_copy linked ?_)).copied host after (keeps_copy others3 (second.owned
        (used_part (first.owned taken) frame)) (List.forall_mem_cons.mpr
          ⟨far _ (node_part mem), List.forall_mem_singleton.mpr (by region)⟩))
    · refine List.forall_mem_cons.mpr ⟨mine, fun q inside => ?_⟩
      obtain ⟨y, one, rfl⟩ := List.mem_map.mp inside
      exact (movable.own y one).write
    · refine List.forall_mem_cons.mpr ⟨by region, fun q inside => ?_⟩
      obtain ⟨y, one, rfl⟩ := List.mem_map.mp inside
      exact (far (y, 40) (List.mem_map_of_mem (f := fun x => (x, 40)) one)).mono
        (.head (by decide))
  have code' := saved4.1.chain .tipErase
  x_run code' 64 112
  refine leads_pause (known := fun fin => Changes [(r 7 + 40#64, 8)] e4 fin ∧
    readLE fin (r 7 + 40#64) 8 = BitVec.ofNat 64 t'.list.length) ⟨by region, ?_⟩ ?_
  · rw [← fewer]
    x_fact
  rintro fin ⟨stores, count5⟩
  obtain ⟨nodes5, fourth⟩ := nodes4.counted (by rwa [place])
  have slice : Part (r 7 + 40#64, 8) (r 7 + 8#64, 40) := by region
  have mine : RV64.Span (writes p) (r 7 + 40#64) 8 := by region
  have saved5 : EraseSaved p fs r m fin := saved4.copied host
    (changes_frozen (p := user p) stores (List.forall_mem_singleton.mpr mine))
    (changes_copy stores (List.forall_mem_singleton.mpr ((far _ (.head _)).mono slice)))
  have total : Since H [(x, 40)] (tipEraseParts (r 7 + 8#64) t r) 0 m fin := by
    refine ((first.parts (List.forall_mem_singleton.mpr ⟨_, .head _, .refl⟩)).before third
      ?_).after fourth ?_
    · exact List.forall_mem_cons.mpr ⟨⟨_, .head _, .head (by decide)⟩, fun q inside =>
        ⟨q, .tail _ inside, .refl⟩⟩
    · exact List.forall_mem_singleton.mpr (.inl ⟨_, .tail _ (.head _), .refl⟩)
  refine erase_exit host site saved5 (by x_fact) (by x_fact) (by x_keeps)
    (total.keeps.parts ?_) ⟨t', _, .inr ⟨xs, x, ys, order, here, others, order', rfl⟩, nodes5,
      by rwa [place], total⟩
  exact List.forall_mem_cons.mpr ⟨⟨_, .tail _ (node_part mem), .refl⟩, fun q inside =>
    ⟨q, inside, .refl⟩⟩

set_option maxRecDepth 65536 in
/-- The function removes the only node, or finds that the set is empty already. -/
private theorem erase_all (host : Host p lib fs) (cover : TipCover p lib H)
    (site : EraseSite p H (r 7 + 8#64) t r m)
    (state : EraseState p H fs (r 7 + 8#64) t key r m heap)
    (only : t.list = [] ∨ t.list = [x] ∧ key x = k) (u4 : u 4 = r 4 - 56#64) (u14 : u 14 = r 7)
    (u5 : u 5 = r 7 + 8#64) (df : Forward u) (kept : Keeps [15] u r) :
    Leads p lib ⟨coreAMD64TipEraseBase + 153#64, u, g, heap, fs⟩
      (Handed H ⟨coreAMD64TipEraseBase, r, f, m, fs⟩ (tipEraseParts (r 7 + 8#64) t r) fun _ fin =>
        TipErased (user p) H (r 7 + 8#64) t key k (tipEraseParts (r 7 + 8#64) t r) m fin) := by
  have ⟨link, stack, top, taken, gap⟩ := site
  have ⟨guard, guardFixed, keep, bytes, null⟩ := host
  have code := state.1.1
  have off := gap _ (.head _)
  have own : Owned (reads p) (writes p) 8 (r 7 + 8#64, 40) := state.2.2.1.object
  have code' := code.chain .tipErase
  have small : t.list.length ≤ 1 := by rcases only with only | ⟨only, _⟩ <;> simp [only]
  x_run code'
  refine leads_pause (known := fun e => Changes [(r 4 - 64#64, 8)] heap e ∧
    readLE e (r 4 - 64#64) 8 = 4143042#64 ∧
      readLE e (r 7 + 16#64) 8 = readLE heap (r 7 + 16#64) 8) ⟨by region, by x_fact, by x_fact⟩ ?_
  clear code code'
  rintro e ⟨push, ret, root⟩
  replace state := state.step host site push (by region)
  clear push
  have ⟨saved, first, nodes, _⟩ := state
  have code := saved.1
  have inner : Part (below r) (r 4 - 4280#64, 4288) := .head (by decide)
  have away (q : Word × Nat) (mem : q ∈ setParts (r 7 + 8#64) t.list) : Apart (below r) q :=
    (gap q mem).mono inner
  have low : Part (r 4 + 18446744073709551552#64 - 4216#64, 4224) (below r) := by region
  have used : H.Owned e (r 4 + 18446744073709551552#64 - 4216#64) 4224 :=
    used_part (used_part (first.owned taken) inner) low
  have owns : ∀ y ∈ t.list, Owned (reads p) (writes p) 8 (y, 40) := nodes.own
  have blocks := nodes.live
  have apart (y : Word) (mem : y ∈ t.list) :
      Apart (r 4 + 18446744073709551552#64 - 4216#64, 4224) (y, 40) :=
    (away _ (node_part mem)).mono low
  have tree := nodes.tree.tree
  rw [BitVec.add_assoc, show 8#64 + 8#64 = 16#64 from rfl, root] at tree
  x_heap (leads_tipClear (t := t) (q := r 7 + 8#64) host code cover.heaps (small := small))
    with v e1 after others gone
  have within : Part (r 4 + 18446744073709547336#64, 4216) (r 4 - 4280#64, 4280) := by region
  have third : Since H (smallNodes t.list) [(r 4 - 4280#64, 4280)] 0 e e1 :=
    gone.parts (List.forall_mem_singleton.mpr ⟨_, .head _, within⟩)
  have frame : Part (r 4 - 48#64, 56) (r 4 - 4280#64, 4288) := by region
  have far := fun q inside => (gap q inside).symm.mono_right frame
  replace saved : EraseSaved p fs r m e1 := by
    refine saved.copied host after (keeps_copy others (used_part (first.owned taken) frame) ?_)
    intro q inside
    rcases List.mem_append.mp inside with inside | inside
    · obtain ⟨y, mem, rfl⟩ := List.mem_map.mp inside
      exact far _ (node_part mem)
    · rw [List.mem_singleton.mp inside]
      region
  have small := away _ (.head _)
  have head : Copy e e1 (r 7 + 8#64) (r 7 + 8#64) 40 := by
    refine keeps_copy others nodes.taken fun q inside => ?_
    rcases List.mem_append.mp inside with inside | inside
    · obtain ⟨y, mem, rfl⟩ := List.mem_map.mp inside
      exact ((List.pairwise_cons.mp nodes.apart).1 (y, 40)
        (List.mem_map_of_mem (f := fun x => (x, 40)) mem)).symm
    · rw [List.mem_singleton.mp inside]
      exact small.mono (by region)
  have red := nodes.tree.color
  have code' := code.chain .tipErase
  x_run code' 112
  refine leads_pause (known := fun fin => Changes [(r 7 + 8#64, 40)] e1 fin ∧
    readLE fin (r 7 + 8#64) 4 = 0#64 ∧ readLE fin (r 7 + 16#64) 8 = 0#64 ∧
    readLE fin (r 7 + 24#64) 8 = r 7 + 8#64 ∧ readLE fin (r 7 + 32#64) 8 = r 7 + 8#64 ∧
    readLE fin (r 7 + 40#64) 8 = 0#64) ⟨by region, by x_fact, by x_fact, by x_fact,
      by x_fact, by x_fact⟩ ?_
  rintro fin ⟨stores, color, root, front, back, count⟩
  have held : H.Owned e1 (r 7 + 8#64) 40 := fun i lt =>
    third.used _ (nodes.taken i lt) (outside_iff.mpr fun q inside hit => by
      obtain ⟨y, mem, rfl⟩ := List.mem_map.mp inside
      exact (List.pairwise_cons.mp nodes.apart).1 (y, 40)
        (List.mem_map_of_mem (f := fun x => (x, 40)) mem) _ (hits_offset lt) hit)
  have fourth : Since H [] [(r 7 + 8#64, 40)] 0 e1 fin := .changes stores
    (List.forall_mem_singleton.mpr held)
  have total : Since H (smallNodes t.list) (tipEraseParts (r 7 + 8#64) t r) 0 m fin :=
    ((first.parts (T := tipEraseParts (r 7 + 8#64) t r)
      (List.forall_mem_singleton.mpr ⟨_, .head _, .refl⟩)).before third
        (List.forall_mem_singleton.mpr ⟨_, .head _, .refl⟩)).after fourth
          (List.forall_mem_singleton.mpr (.inl ⟨_, .tail _ (.head _), .refl⟩))
  have empty : NodesAt (user p) H (r 7 + 8#64) .leaf key fin := by
    refine ⟨own, fourth.owned held, ⟨color, ?_, ?_, ?_, rfl, 0, rfl⟩,
      by simp [Shape.list], by simp [Shape.list], by simp [setParts, Shape.list],
      by simp [Shape.list]⟩
    · rw [BitVec.add_assoc]
      exact root
    · rw [BitVec.add_assoc]
      exact front
    · rw [BitVec.add_assoc]
      exact back
  have mine : RV64.Span (writes p) (r 7 + 8#64) 40 := by region
  replace saved : EraseSaved p fs r m fin := saved.copied host
    (changes_frozen (p := user p) stores (List.forall_mem_singleton.mpr mine))
    (changes_copy stores (List.forall_mem_singleton.mpr (far _ (.head _))))
  refine erase_exit host site saved (by x_fact) (by x_fact) (by x_keeps)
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
/-- `erase` removes the entry with its address at RSI from the set at RDI. -/
theorem leads_tipErase (host : Host p lib fs) (code : ChainCode p m) (cover : TipCover p lib H)
    (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4280#64, 4280)) (top : Shown (reads p) 8 (r 4, 8))
    (site : TipSearch (user p) H (r 4 - 4280#64, 4288) (r 7 + 8#64) t key R k (r 6) m)
    (sorted : t.list.Pairwise fun x y => R.Less (key x) (key y))
    (count : readLE m (r 7 + 40#64) 8 = BitVec.ofNat 64 t.list.length) :
    Leads p lib ⟨coreAMD64TipEraseBase, r, f, m, fs⟩
      (Handed H ⟨coreAMD64TipEraseBase, r, f, m, fs⟩ (tipEraseParts (r 7 + 8#64) t r) fun _ fin =>
        TipErased (user p) H (r 7 + 8#64) t key k (tipEraseParts (r 7 + 8#64) t r) m fin) := by
  have ⟨guard, guardFixed, keep, bytes, null⟩ := host
  have place : r 7 + 8#64 + 32#64 = r 7 + 40#64 := by rw [BitVec.add_assoc]; rfl
  have gap := site.gap
  have all : EraseSite p H (r 7 + 8#64) t r m := ⟨link, stack, top, site.taken, gap⟩
  have object : Owned (reads p) (writes p) 8 (r 7 + 8#64, 40) := site.nodes.object
  have code' := code.chain .tipErase
  x_run code'
  refine leads_pause (known := fun e => Changes [(r 4 - 64#64, 64)] m e ∧
    EraseSaved p fs r m e ∧ readLE e (r 4 - 64#64) 8 = 4142916#64) ⟨by region, ⟨code, by x_fact,
      by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact⟩, by x_fact⟩ ?_
  clear code code'
  rintro e ⟨step, saved, ret⟩
  have wide : Changes [(r 4 - 4280#64, 4280)] m e :=
    step.parts (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩)
  have inside : Part (r 4 - 4280#64, 4280) (r 4 - 4280#64, 4288) := .head (by decide)
  have first : Since H [] [(r 4 - 4280#64, 4280)] 0 m e :=
    .changes wide (List.forall_mem_singleton.mpr (used_part site.taken inside))
  replace count : readLE e (r 7 + 8#64 + 32#64) 8 = BitVec.ofNat 64 t.list.length := by
    have copy : Copy m e (r 7 + 40#64) (r 7 + 40#64) 8 := changes_copy wide
      (List.forall_mem_singleton.mpr (((gap _ (.head _)).mono inside).mono_right (by region)))
    rw [place]
    x_fact
  replace site := site.changed (wide.parts (List.forall_mem_singleton.mpr ⟨_, .head _, inside⟩))
  have state : EraseState p H fs (r 7 + 8#64) t key r m e := ⟨saved, first, site.nodes, count⟩
  have low : Part (r 4 + 18446744073709551552#64 - 168#64, 168) (r 4 - 4280#64, 4288) := by region
  have code := saved.1
  clear step wide
  x_call (leads_tipRange (site := site.part low) (sorted := sorted)) host code with v e1 step found
  replace state := state.step host all step (by region)
  have nodes := state.2.2.1
  have front : readLE e1 (r 7 + 24#64) 8 = t.list.headD (r 7 + 8#64) := by
    have := nodes.tree.first
    rwa [BitVec.add_assoc] at this
  obtain ⟨out, nodup⟩ := List.nodup_cons.mp nodes.nodup
  obtain ⟨a, v0⟩ : ∃ a, v 0 = a := ⟨_, rfl⟩
  obtain ⟨b, v2⟩ : ∃ b, v 2 = b := ⟨_, rfl⟩
  rw [v0, v2] at found
  obtain ⟨xs, zs, ys, order, one, two, less, more, kind⟩ := found
  clear step ret code count first saved
  have code' := state.1.1.chain .tipErase
  have away : ∀ y ∈ xs ++ ys, key y ≠ k := fun y mem same => by
    rcases List.mem_append.mp mem with mem | mem
    · exact R.less_irrefl (same ▸ less y mem)
    · exact R.less_irrefl (same ▸ more y mem)
  have next (w : Nat → Word) (g : Flags) (w4 : w 4 = r 4 - 56#64) (w3 : w 3 = a) (w0 : w 0 = a)
      (w14 : w 14 = r 7) (w5 : w 5 = b) (df : Forward w) (kept : Keeps [15] w r) :
      Leads p lib ⟨coreAMD64TipEraseBase + 48#64, w, g, e1, fs⟩
        (Handed H ⟨coreAMD64TipEraseBase, r, f, m, fs⟩ (tipEraseParts (r 7 + 8#64) t r) fun _ fin =>
          TipErased (user p) H (r 7 + 8#64) t key k (tipEraseParts (r 7 + 8#64) t r) m fin) := by
    have total : Since H [] (tipEraseParts (r 7 + 8#64) t r) 0 m e1 :=
      state.2.1.parts (List.forall_mem_singleton.mpr ⟨_, .head _, .refl⟩)
    rcases kind with rfl | ⟨rfl, here⟩
    · have same : a = b := one.trans two.symm
      x_run code' 64 112
      rw [ite_eq_left same.symm]
      refine erase_exit host all state.1 (by x_fact) (by x_fact) (by x_keeps) total.keeps
        ⟨t, [], .inl ⟨fun y mem => away y ?_, rfl, rfl⟩, nodes, state.2.2.2, total⟩
      rwa [order] at mem
    · have differs : a ≠ b := fun same => by
        rw [order, List.singleton_append, List.nodup_middle] at nodup
        have mem : a ∈ t.list := by simp [order]
        cases ys with
        | nil =>
          rw [show a = r 7 + 8#64 from same.trans two] at mem
          exact out mem
        | cons y ys =>
          have : a = y := same.trans two
          exact (List.nodup_cons.mp nodup).1 (this ▸ List.mem_append_right _ (.head _))
      x_run code' 64 112
      rw [ite_eq_right (Ne.symm differs)]
      x_run code' 64
      exact erase_one (x := a) (xs := xs) (ys := ys) host cover all state order here away rfl
        (by x_fact) (by x_fact) (by x_fact) (Eq.trans (b := b) (by x_fact) two) (by x_fact)
        (by x_fact) (by x_keeps)
  x_run code' 48 144
  refine leads_branch (fun same => ?_) fun _ => ?_
  · x_run code' 48 153
    refine leads_branch (fun last => ?_) fun _ => ?_
    · refine erase_all (x := a) host cover all state ?_ (by x_fact) (by x_fact)
        (Eq.trans (b := b) (by x_fact) last) (by x_fact) (by x_keeps)
      obtain rfl := headed (fun mem => out (by simp [order, mem])) (two.symm.trans last)
      rcases kind with rfl | ⟨rfl, here⟩
      · exact .inl (headed out (same.symm.trans one))
      · refine .inr ⟨?_, here⟩
        have first : a = t.list.headD (r 7 + 8#64) := same
        cases xs with
        | nil => exact order
        | cons y xs =>
          rw [order] at first nodup
          have : a = y := first
          refine absurd ?_ (List.nodup_cons.mp nodup).1
          simp [← this]
    · exact next _ _ (by x_fact) (by x_fact) (by x_fact) (by x_fact) (by x_fact) (by x_fact)
        (by x_keeps)
  · exact next _ _ (by x_fact) (by x_fact) (by x_fact) (by x_fact) (by x_fact) (by x_fact)
      (by x_keeps)

end BtcLean.Impl.ISA.X86.Chain
