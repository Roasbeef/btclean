import BtcLean.Impl.ISA.RV64.Chain.EntrySet.Grown
import BtcLean.Impl.ISA.RV64.Chain.SinceAfter
import BtcLean.Impl.ISA.RV64.Chain.Tips.TipCover
import BtcLean.Impl.ISA.RV64.Chain.Tips.TipPlace

/-!
  # The insertion of a candidate tip in Core on RV64

  Checked claims:
  * `leads_tipInsert`: `insert` adds an entry to the set of candidate tips. The set stays in the
    order of work, arrival and address. If the set has the entry, it stays as it is.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {h cell k x y b : Word} {t : Shape}
  {key : Word → Word} {R : Ranks} {m heap : Memory} {r u : Nat → Word} {xs ys : List Word}

/-- What the function may change. -/
abbrev tipInsertParts (h : Word) (t : Shape) (r : Nat → Word) : List (Word × Nat) :=
  (r 2 - 4208#64, 4208) :: setParts h t.list

/-- The set with the entry `k`. -/
def TipAdded (p : Permissions) (H : Heap (Data p)) (h : Word) (t : Shape) (key : Word → Word)
    (R : Ranks) (k : Word) (S : List (Word × Nat)) (m fin : Memory) : Prop :=
  ∃ t' key', (k ∈ t.list.map key ∧ t' = t ∧ key' = key ∨
      k ∉ t.list.map key ∧ Extended H m t key k t' key') ∧
    NodesAt p H h t' key' fin ∧ (t'.list.Pairwise fun x y => R.Less (key' x) (key' y)) ∧
      readLE fin (h + 32#64) 8 = BitVec.ofNat 64 t'.list.length ∧ Since H [] S 1 m fin

/-- The saved registers. -/
private def AddSaved (p : Permissions) (lib : Library) (cell : Word) (r : Nat → Word)
    (heap : Memory) : Prop :=
  Host p lib cell heap ∧ ChainCode p heap ∧
    readLE heap (r 2 - 8#64) 8 = r 1 ∧ readLE heap (r 2 - 16#64) 8 = r 8 ∧
    readLE heap (r 2 - 24#64) 8 = r 9 ∧ readLE heap (r 2 - 32#64) 8 = r 18 ∧
    readLE heap (r 2 - 40#64) 8 = r 19 ∧ readLE heap (r 2 - 48#64) 8 = r 20 ∧
    readLE heap (r 2 - 56#64) 8 = r 21 ∧ readLE heap (r 2 - 64#64) 8 = r 22 ∧
    readLE heap (r 2 - 72#64) 8 = readLE heap cell 8

/-- They survive a step that keeps the frame. -/
private theorem AddSaved.copied (saved : AddSaved p lib cell r m) (same : Frozen p m heap)
    (frame : Copy m heap (r 2 - 72#64) (r 2 - 72#64) 72) : AddSaved p lib cell r heap := by
  obtain ⟨host, code, s1, s8, s9, s18, s19, s20, s21, s22, sg⟩ := saved
  have guard : Copy m heap cell cell 8 := fixed_copy same host.guardFixed
  exact ⟨host.frozen same, code.frozen same, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
    by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact⟩

/-- The registers in front of the epilogue. -/
private def AddRegs (cell : Word) (r u : Nat → Word) : Prop :=
  u 2 = r 2 - 112#64 ∧ u 19 = cell ∧ Keeps [3, 4, 23, 24, 25, 26, 27] u r

set_option maxRecDepth 65536 in
/-- The end of the function. It writes one byte of the pair that it returns, and returns. -/
private theorem add_exit (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4208#64, 4208))
    (stackTaken : H.Owned m (r 2 - 4208#64) 4208) (saved : AddSaved p lib cell r heap)
    (regs : AddRegs cell r u) {t' : Shape} {key' : Word → Word}
    (gap : ∀ q ∈ setParts h t'.list, Apart (r 2 - 4208#64, 4208) q)
    (answer : k ∈ t.list.map key ∧ t' = t ∧ key' = key ∨
      k ∉ t.list.map key ∧ Extended H m t key k t' key') (nodes : NodesAt p H h t' key' heap)
    (sorted : t'.list.Pairwise fun x y => R.Less (key' x) (key' y))
    (count : readLE heap (h + 32#64) 8 = BitVec.ofNat 64 t'.list.length)
    (since : Since H [] (tipInsertParts h t r) 1 m heap) :
    Leads p lib ⟨coreRV64TipInsertBase + 102#64, u, heap⟩
      (Handed H ⟨coreRV64TipInsertBase, r, m⟩ (tipInsertParts h t r) fun _ fin =>
        TipAdded p H h t key R k (tipInsertParts h t r) m fin) := by
  have ⟨host, code, _⟩ := saved
  obtain ⟨u2, u19, kept⟩ := regs
  have code' := code.chain .tipInsert
  rv_run code' 106
  refine leads_pause (known := fun f => Changes [(r 2 - 96#64, 1)] heap f) (by region) ?_
  rintro fin stores
  have byte : Part (r 2 - 96#64, 1) (r 2 - 4208#64, 4208) := by region
  have last : Since H [] [(r 2 - 96#64, 1)] 0 heap fin :=
    .changes stores (List.forall_mem_singleton.mpr (since.owned (used_part stackTaken byte)))
  replace saved := saved.copied (changes_frozen stores (by simpa using by region))
    (changes_copy stores (by simpa using by region))
  obtain ⟨host, code, s1, s8, s9, s18, s19, s20, s21, s22, sg⟩ := saved
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
  have total : Since H [] (tipInsertParts h t r) 1 m fin :=
    since.trans last (by simp) (List.forall_mem_singleton.mpr (.inl ⟨_, .head _, byte⟩))
  have number : Copy heap fin (h + 32#64) (h + 32#64) 8 := changes_copy stores (by
    simpa using ((gap _ (.head _)).mono byte).mono_right
      (.at_ (s := (h, 40)) 32#64 8 (Nat.le_of_ble_eq_true rfl)))
  have added : TipAdded p H h t key R k (tipInsertParts h t r) m fin :=
    ⟨t', key', answer, nodes.since last (List.forall_mem_singleton.mpr fun q mem =>
      (gap q mem).mono byte), sorted, by rv_fact, total⟩
  clear number last stores
  have code' := code.chain .tipInsert
  rv_run code'
  rv_run code'
  exact handed_back link rfl (by rv_fact) (by rv_keeps) total.keeps added

set_option maxRecDepth 65536 in
/-- The function makes the node of the set and links it. -/
private theorem add_node (cover : TipCover p lib H) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4208#64, 4208))
    (stackTaken : H.Owned m (r 2 - 4208#64) 4208) (saved : AddSaved p lib cell r heap)
    (first : Since H [] [(r 2 - 4208#64, 4208)] 0 m heap)
    (site : TipSearch p H (r 2 - 4208#64, 4208) h t key R k (r 11) heap)
    (named : H.Owned m (r 11) 8) (room : ∃ k, H.room m (k + 1))
    (sorted : t.list.Pairwise fun x y => R.Less (key x) (key y))
    (count : readLE heap (h + 32#64) 8 = BitVec.ofNat 64 t.list.length)
    (spot : TipSpot R t h key k y b xs ys heap) (object : h = r 10 + 8#64)
    (u2 : u 2 = r 2 - 112#64) (u8 : u 8 = y) (u9 : u 9 = r 10) (u19 : u 19 = cell)
    (u20 : u 20 = r 11) (u21 : u 21 = b) (u22 : u 22 = h)
    (kept : Keeps [3, 4, 23, 24, 25, 26, 27] u r) :
    Leads p lib ⟨coreRV64TipInsertBase + 58#64, u, heap⟩
      (Handed H ⟨coreRV64TipInsertBase, r, m⟩ (tipInsertParts h t r) fun _ fin =>
        TipAdded p H h t key R k (tipInsertParts h t r) m fin) := by
  subst object
  have place : r 10 + 8#64 + 32#64 = r 10 + 40#64 := by rw [BitVec.add_assoc]; rfl
  have ⟨host, code, _⟩ := saved
  have keep := host.keep
  have nodes := site.nodes
  have gap := site.gap
  have shown := site.shown
  have away := site.clear
  have value := site.value
  have own := nodes.object
  have low : Part (r 2 - 112#64 - 4096#64, 4096) (r 2 - 4208#64, 4208) := by region
  have taken : H.Owned heap (r 2 - 112#64 - 4096#64) 4096 :=
    used_part (first.owned stackTaken) low
  have code' := code.chain .tipInsert
  rv_run code'
  rv_heap (leads_new (n := 40) cover.heaps (room := by
    rw [units_one (by decide)]
    exact room.imp fun _ all => first.room _ all)) with q out same1 kept1 grant
  obtain ⟨a, q10⟩ : ∃ a, q 10 = a := ⟨_, rfl⟩
  rw [q10] at grant
  have fresh := unused_grant grant
  have ownNode := granted_own grant
  have nonzero : a ≠ 0#64 := grant.nonzero
  have later : Later p heap out := same1
  have step : Since H [] [(r 2 - 112#64 - 4096#64, 4096)] 1 heap out := .grant grant
  have value1 : readLE out (r 11) 8 = k := by
    have copy : Copy heap out (r 11) (r 11) 8 := step.copy (first.owned named)
      (List.forall_mem_singleton.mpr (away.mono low))
    rv_fact
  have code' := code.chain .tipInsert
  rv_run code'
  refine leads_pause (known := fun e => Changes [(a + 32#64, 8)] out e ∧
    readLE e (a + 32#64) 8 = k ∧ Host p lib cell e ∧ ChainCode p e ∧
    Later p heap e) ⟨by region, by rv_fact, by assumption, by assumption, by assumption⟩ ?_
  rintro mid ⟨stores, value2, host, code, same⟩
  have set1 : NodesAt p H (r 10 + 8#64) t key out := nodes.since step
    (List.forall_mem_singleton.mpr fun q mem => (gap q mem).mono low)
  have away (q : Word × Nat) (mem : q ∈ setParts (r 10 + 8#64) t.list) : Apart (a, 40) q :=
    fresh.apart (nodes.used q mem)
  have slice : Part (a + 32#64, 8) (a, 40) := by region
  have copies (x : Word) (mem : x ∈ t.list) : Copy heap mid x x 40 :=
    copy_keep (step.copy (nodes.used _ (node_part mem)) (List.forall_mem_singleton.mpr
      ((gap _ (node_part mem)).mono low))) stores (List.forall_mem_singleton.mpr
        ((away _ (node_part mem)).mono slice))
  obtain ⟨order, before, after, side⟩ := spot
  replace side := side_copied side order copies
  have movable : Movable p (r 2 - 112#64 - 4096#64, 4096) (a :: (r 10 + 8#64) :: t.list) := by
    refine movable_cons (nodes.movable fun q mem => (gap q mem).mono low) (by region)
      ((fresh.apart taken).symm.mono_right (.head (by decide))) fun b mem => ?_
    have mem : (b, 40) ∈ setParts (r 10 + 8#64) t.list := by
      rcases List.mem_cons.mp mem with rfl | mem
      · exact .head _
      · exact node_part mem
    exact ((away _ mem).mono (.head (by decide))).mono_right (.head (by decide))
  have tree : SetHeader mid (r 10 + 8#64) t := set1.tree.copied
    (changes_copy stores (List.forall_mem_singleton.mpr
      (((away _ (.head _)).mono slice).mono_right (.head (by decide)))))
    fun x mem => changes_copy stores (List.forall_mem_singleton.mpr
      (((away _ (node_part mem)).mono slice).mono_right (.head (by decide))))
  rw [Side] at side
  have wide1 : Copy heap out (r 10 + 8#64) (r 10 + 8#64) 40 := step.copy nodes.taken
    (List.forall_mem_singleton.mpr ((gap _ (.head _)).mono low))
  have wide2 : Copy out mid (r 10 + 8#64) (r 10 + 8#64) 40 := changes_copy stores
    (List.forall_mem_singleton.mpr ((away _ (.head _)).mono slice))
  rv_call (leads_graft (t := t) (h := r 10 + 8#64) (x := a) (xs := xs) (ys := ys) cover.trees)
    with q2 fin linked grown
  obtain ⟨t', tree', order'⟩ := grown
  have code' := code.chain .tipInsert
  have rest : Part (r 10 + 8#64 + 32#64, 8) (r 10 + 8#64, 40) := by region
  have wide3 : Copy mid fin (r 10 + 8#64 + 32#64) (r 10 + 8#64 + 32#64) 8 := by
    refine changes_copy linked fun q mem => ?_
    simp only [List.map_cons, List.mem_cons, List.mem_map] at mem
    rcases mem with rfl | rfl | rfl | ⟨x, mem, rfl⟩
    · exact ((gap _ (.head _)).mono low).mono_right rest
    · exact ((away _ (.head _)).mono (.head (by decide))).mono_right rest
    · region
    · exact ((((List.pairwise_cons.mp nodes.apart).1 _ (List.mem_map_of_mem mem)).mono
        rest).mono_right (.head (by decide))).symm
  rw [place] at count wide3
  rv_run code' 102
  refine leads_pause (known := fun e => Changes [(r 10 + 8#64 + 32#64, 8)] fin e ∧
    Later p heap e ∧ readLE e (r 10 + 40#64) 8 = BitVec.ofNat 64 (t.list.length + 1))
    ⟨by region, by assumption, ?_⟩ ?_
  · rw [BitVec.ofNat_add]
    rv_fact
  rintro e ⟨counted, same, count1⟩
  obtain ⟨joined, total, perm, other⟩ := nodes.grown order grant stores value2 linked
    counted tree' order' taken fun q mem => (gap q mem).mono low
  have sorted' := sorted_grown (S := fun x y => R.Less x y) (order ▸ sorted) before after
    (order ▸ other)
  have clear (s : Word × Nat) (part : Part s (r 2 - 4208#64, 4208))
      (off : Apart (r 2 - 112#64 - 4096#64, 4096) s) : Copy heap e s.1 s.1 s.2 :=
    total.copy (used_part (first.owned stackTaken) part) (List.forall_mem_cons.mpr ⟨off,
      fun q mem => ((gap q mem).mono part).symm⟩)
  have saved := saved.copied same (clear (r 2 - 72#64, 72) (by region) (by region))
  have clear (q : Word × Nat) (mem : q ∈ setParts (r 10 + 8#64) t'.list) :
      Apart (r 2 - 4208#64, 4208) q := by
    simp only [setParts, List.mem_cons, List.mem_map, order', List.mem_append] at mem
    rcases mem with rfl | ⟨b, mem | rfl | mem, rfl⟩
    · exact gap _ (.head _)
    · exact gap _ (node_part (by simp [order, mem]))
    · exact (fresh.apart (first.owned stackTaken)).symm
    · exact gap _ (node_part (by simp [order, mem]))
  have new : k ∉ t.list.map key := fun mem => by
    obtain ⟨x, mem, same⟩ := List.mem_map.mp mem
    rw [order] at mem
    rcases List.mem_append.mp mem with mem | mem
    · exact R.less_irrefl (same ▸ before x mem)
    · exact R.less_irrefl (same ▸ after x mem)
  exact add_exit link stack stackTaken saved ⟨by rv_fact, by rv_fact, by rv_keeps⟩ clear
    (.inr ⟨new, perm.since first⟩) joined (order' ▸ sorted') (by
      rw [place, count1, order', order]
      simp [Nat.add_assoc]) ((first.parts
        (List.forall_mem_singleton.mpr ⟨_, .head _, .refl⟩)).trans total (by simp)
          (List.forall_mem_cons.mpr ⟨.inl ⟨_, .head _, low⟩, fun q mem =>
            .inl ⟨q, .tail _ mem, .refl⟩⟩))

set_option maxRecDepth 65536 in
/-- `insert` adds the entry with its address at A1 to the set at A0. -/
theorem leads_tipInsert {a sp : Word} (host : Host p lib cell m) (code : ChainCode p m)
    (cover : TipCover p lib H) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4208#64, 4208))
    (site : TipSearch p H (sp - 4208#64, 4208) h t key R k a m) (named : H.Owned m a 8)
    (room : ∃ k, H.room m (k + 1)) (sorted : t.list.Pairwise fun x y => R.Less (key x) (key y))
    (count : readLE m (h + 32#64) 8 = BitVec.ofNat 64 t.list.length) (r2 : r 2 = sp)
    (r10 : r 10 + 8#64 = h) (r11 : r 11 = a) :
    Leads p lib ⟨coreRV64TipInsertBase, r, m⟩
      (Handed H ⟨coreRV64TipInsertBase, r, m⟩ (tipInsertParts h t r) fun _ fin =>
        TipAdded p H h t key R k (tipInsertParts h t r) m fin) := by
  subst r2 r10 r11
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
  have stackTaken := site.taken
  have shown := site.shown
  have away := site.clear
  have value := site.value
  have object := site.nodes.object
  have code' := code.chain .tipInsert
  rv_run code'
  refine leads_pause (known := fun e => Changes [(r 2 - 72#64, 72)] m e ∧
    AddSaved p lib cell r e) ⟨by region, host, code, by rv_fact, by rv_fact, by rv_fact,
      by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact⟩ ?_
  rintro e ⟨stores, saved⟩
  have front : Part (r 2 - 72#64, 72) (r 2 - 4208#64, 4208) := by region
  have wide : Changes [(r 2 - 4208#64, 4208)] m e :=
    stores.parts (List.forall_mem_singleton.mpr ⟨_, .head _, front⟩)
  have site1 := site.changed wide
  have part : Part (r 2 + 18446744073709551504#64 - 176#64, 176) (r 2 - 4208#64, 4208) := by region
  have site2 := site1.part part
  have ⟨host, code, _⟩ := saved
  rv_call (leads_tipPlace host code (site := site2) (sorted := sorted)) with q out changes placed
  replace saved := saved.copied (changes_frozen changes (by simpa using by region))
    (changes_copy changes (by simpa using by region))
  have code' := saved.2.1.chain .tipInsert
  rv_run code' 58 102 148
  refine leads_pause (known := fun e2 => Changes [(r 2 - 88#64, 16)] out e2) (by region) ?_
  rintro e2 stores2
  have pair : Part (r 2 - 88#64, 16) (r 2 - 4208#64, 4208) := by region
  have all : Changes [(r 2 - 4208#64, 4208)] m e2 :=
    (wide.trans (changes.parts (List.forall_mem_singleton.mpr ⟨_, .head _, part⟩))).trans
      (stores2.parts (List.forall_mem_singleton.mpr ⟨_, .head _, pair⟩))
  have first : Since H [] [(r 2 - 4208#64, 4208)] 0 m e2 :=
    .changes all (List.forall_mem_singleton.mpr stackTaken)
  replace site := site.changed all
  replace saved := saved.copied (changes_frozen stores2 (by simpa using by region))
    (changes_copy stores2 (by simpa using by region))
  have copies (x : Word) (mem : x ∈ t.list) : Copy out e2 x x 40 := changes_copy stores2 (by
    simpa using (site.gap (x, 40) (node_part mem)).mono pair)
  have number : Copy m e2 (r 10 + 8#64 + 32#64) (r 10 + 8#64 + 32#64) 8 :=
    changes_copy all (List.forall_mem_singleton.mpr
      ((site.gap _ (.head _)).mono_right (by region)))
  replace count : readLE e2 (r 10 + 8#64 + 32#64) 8 = BitVec.ofNat 64 t.list.length := by
    rw [← count]
    rv_fact
  have code' := saved.2.1.chain .tipInsert
  rcases placed with ⟨none, mem, same⟩ | ⟨q10, some, b, xs, ys, spot⟩
  · rw [ite_eq_left none]
    rv_run code' 102
    exact add_exit link stack stackTaken saved ⟨by rv_fact, by rv_fact, by rv_keeps⟩ site.gap
      (.inl ⟨List.mem_map.mpr ⟨_, mem, same⟩, rfl, rfl⟩) site.nodes sorted count
      ((first.parts (List.forall_mem_singleton.mpr ⟨_, .head _, .refl⟩)).less (by decide))
  · rw [ite_eq_right some]
    have ⟨order, before, after, side⟩ := spot
    replace side := side_copied side order copies
    replace spot : TipSpot R t (r 10 + 8#64) key k (q 11) b xs ys e2 :=
      ⟨order, before, after, side⟩
    have next (w : Nat → Word) (heap : Memory) (saved : AddSaved p lib cell r heap)
        (first : Since H [] [(r 2 - 4208#64, 4208)] 0 m heap)
        (site : TipSearch p H (r 2 - 4208#64, 4208) (r 10 + 8#64) t key R k (r 11) heap)
        (count : readLE heap (r 10 + 8#64 + 32#64) 8 = BitVec.ofNat 64 t.list.length)
        (spot : TipSpot R t (r 10 + 8#64) key k (q 11) b xs ys heap)
        (w2 : w 2 = r 2 - 112#64) (w8 : w 8 = q 11) (w9 : w 9 = r 10) (w19 : w 19 = cell)
        (w20 : w 20 = r 11) (w21 : w 21 = b) (w22 : w 22 = r 10 + 8#64)
        (kept : Keeps [3, 4, 23, 24, 25, 26, 27] w r) :=
      add_node cover link stack stackTaken saved first site named room sorted count spot rfl w2 w8
        w9 w19 w20 w21 w22 kept
    rv_run code' 58 148
    rv_run code' 58 148
    refine leads_branch (fun top => ?_) fun other => ?_
    · have flag : b = 1#64 := by
        rcases side with ⟨b1, _⟩ | ⟨_, last, _⟩
        · exact b1
        · have mem : r 10 + 8#64 ∈ t.list := by
            rw [order, top]
            exact List.mem_append_left _ (List.mem_of_getLast? last)
          exact absurd mem (List.nodup_cons.mp site.nodes.nodup).1
      exact next _ _ saved first site count spot (by rv_fact) (by rv_fact) (by rv_fact)
        (by rv_fact) (by rv_fact) (Eq.trans (by rv_fact) flag.symm) (by rv_fact) (by rv_keeps)
    · have ⟨mem, sides⟩ : q 11 ∈ t.list ∧
          (b = 1#64 ∧ R.Less k (key (q 11)) ∨ b = 0#64 ∧ ¬R.Less k (key (q 11))) := by
        rw [order]
        rcases side with ⟨b1, ⟨_, same⟩ | ⟨head, _⟩⟩ | ⟨b0, last, _⟩
        · exact absurd same.symm other
        · have mem := List.mem_of_mem_head? head
          exact ⟨List.mem_append_right _ mem, .inl ⟨b1, after _ mem⟩⟩
        · have mem := List.mem_of_getLast? last
          exact ⟨List.mem_append_left _ mem, .inr ⟨b0, R.less_asymm (before _ mem)⟩⟩
      have ⟨host, code, _⟩ := saved
      have own := site.nodes.own _ mem
      have name := site.nodes.holds _ mem
      have small : Part (r 2 + 18446744073709551504#64 - 96#64, 96) (r 2 - 4208#64, 4208) := by
        region
      have far := (site.far _ mem).mono small
      have away := site.away.mono small
      rv_run code'
      rv_call (leads_rankCompare (one := site.rank) (two := site.ranks _ mem)) host code.header
        code.uint with v e3 step result
      replace result : v 10 = b := by
        rcases sides with ⟨rfl, less⟩ | ⟨rfl, less⟩ <;> simpa [less, flag] using result
      have more : Changes [(r 2 - 4208#64, 4208)] e2 e3 :=
        step.parts (List.forall_mem_singleton.mpr ⟨_, .head _, small⟩)
      replace saved := saved.copied (changes_frozen step (by simpa using by region))
        (changes_copy step (by simpa using by region))
      have code' := saved.2.1.chain .tipInsert
      have copies (x : Word) (mem : x ∈ t.list) : Copy e2 e3 x x 40 :=
        changes_copy more (by simpa using site.gap (x, 40) (node_part mem))
      have number : Copy e2 e3 (r 10 + 8#64 + 32#64) (r 10 + 8#64 + 32#64) 8 :=
        changes_copy more (List.forall_mem_singleton.mpr
          ((site.gap _ (.head _)).mono_right (by region)))
      rv_run code' 58
      exact next _ _ saved (.changes (all.trans more) (List.forall_mem_singleton.mpr stackTaken))
        (site.changed more) (by rw [← count]; rv_fact)
        ⟨order, before, after, side_copied side order copies⟩ (by rv_fact) (by rv_fact)
        (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_keeps)

end BtcLean.Impl.ISA.RV64.Chain
