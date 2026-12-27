import BtcLean.Impl.ISA.RV64.Chain.EntrySet.JoinFrame
import BtcLean.Impl.ISA.RV64.Chain.EntrySet.JoinSite
import BtcLean.Impl.ISA.RV64.Chain.IndexSet

/-!
  # The insertion of an index entry into a set in Core on RV64

  Checked claims:
  * `leads_entryInsert`: `std::set<CBlockIndex*>::insert` adds the address of an entry to the
    set.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {h cell k y : Word} {t : Shape}
  {key : Word → Word} {xs ys : List Word} {r u : Nat → Word} {m heap : Memory}

/-- What the function changes: its stack, the links of the set and the number of nodes. -/
abbrev setInsertParts (h : Word) (t : Shape) (r : Nat → Word) : List (Word × Nat) :=
  (r 2 - 4272#64, 4272) :: setParts h t.list

/-- The registers in front of the epilogue. -/
private def Leaving (cell : Word) (r u : Nat → Word) : Prop :=
  u 2 = r 2 - 112#64 ∧ u 19 = cell ∧ Keeps [3, 4, 23, 24, 25, 26, 27] u r

set_option maxRecDepth 65536 in
/-- The epilogue. -/
private theorem insert_exit (site : JoinSite p lib H h k t key r m)
    (frame : JoinFrame p lib cell r heap) (regs : Leaving cell r u)
    (joined : Joined p H h t key k m heap) (since : Since H [] (setInsertParts h t r) 1 m heap) :
    Leads p lib ⟨coreRV64EntryInsertBase + 114#64, u, heap⟩
      (Handed H ⟨coreRV64EntryInsertBase, r, m⟩ (setInsertParts h t r) fun _ out =>
        Joined p H h t key k m out ∧ Since H [] (setInsertParts h t r) 1 m out) := by
  obtain ⟨host, code, s1, s8, s9, s18, s19, s20, s21, s22, sg⟩ := frame
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
  obtain ⟨u2, u19, kept⟩ := regs
  have stack := site.stack
  have link := site.link
  have code' := code .entryInsert
  rv_run code'
  rv_run code'
  exact handed_back link rfl (by rv_fact) (by rv_keeps) since.keeps ⟨joined, since⟩

set_option maxRecDepth 65536 in
/-- The function writes one byte of the pair that it does not return in memory. -/
private theorem insert_byte {t' : Shape} {key' : Word → Word}
    (site : JoinSite p lib H h k t key r m)
    (frame : JoinFrame p lib cell r heap) (regs : Leaving cell r u)
    (set : PointersAt p H h t' key' heap)
    (gap : ∀ q ∈ setParts h t'.list, Apart (r 2 - 4272#64, 4272) q)
    (answer : k ∈ t.list.map key ∧ t' = t ∧ key' = key ∨
      k ∉ t.list.map key ∧ Extended H m t key k t' key')
    (since : Since H [] (setInsertParts h t r) 1 m heap) :
    Leads p lib ⟨coreRV64EntryInsertBase + 110#64, u, heap⟩
      (Handed H ⟨coreRV64EntryInsertBase, r, m⟩ (setInsertParts h t r) fun _ out =>
        Joined p H h t key k m out ∧ Since H [] (setInsertParts h t r) 1 m out) := by
  have ⟨host, code, _, _, _, _, _, _, _, _, _⟩ := frame
  have ⟨u2, u19, kept⟩ := regs
  have stack := site.stack
  have code' := code .entryInsert
  rv_run code' 114
  refine leads_pause (known := fun f => Changes [(r 2 - 96#64, 1)] heap f) (by region) ?_
  rintro f stores
  have byte : Part (r 2 - 96#64, 1) (r 2 - 4272#64, 4272) := by region
  have last : Since H [] [(r 2 - 96#64, 1)] 0 heap f :=
    .changes stores (List.forall_mem_singleton.mpr
      (since.owned (used_part site.stackTaken byte)))
  exact insert_exit site (frame.copied (changes_frozen stores (by simpa using by region))
    (changes_copy stores (by simpa using by region)))
    ⟨by rv_fact, by rv_fact, by rv_keeps⟩ ⟨t', key', set.since last
      (List.forall_mem_singleton.mpr fun q mem => (gap q mem).mono byte), answer⟩
    (since.trans last (by simp) (List.forall_mem_singleton.mpr (.inl ⟨_, .head _, byte⟩)))

set_option maxRecDepth 65536 in
/-- The function makes the node of the set and links it. -/
private theorem insert_node (site : JoinSite p lib H h k t key r m)
    (frame : JoinFrame p lib cell r heap)
    (set : PointersAt p H h t key heap) (first : Since H [] [(r 2 - 4272#64, 4272)] 0 m heap)
    (new : k ∉ t.list.map key) (value : readLE heap (r 11) 8 = k)
    (place : Place t h key k y xs ys heap) (u2 : u 2 = r 2 - 112#64) (u8 : u 8 = y)
    (side : Side t h y (u 21) xs ys heap) (u18 : u 18 = r 10) (u19 : u 19 = cell)
    (u20 : u 20 = r 11) (u22 : u 22 = h) (kept : Keeps [3, 4, 23, 24, 25, 26, 27] u r) :
    Leads p lib ⟨coreRV64EntryInsertBase + 62#64, u, heap⟩
      (Handed H ⟨coreRV64EntryInsertBase, r, m⟩ (setInsertParts h t r) fun _ out =>
        Joined p H h t key k m out ∧ Since H [] (setInsertParts h t r) 1 m out) := by
  obtain rfl := site.r10
  have ⟨host, code, _, _, _, _, _, _, _, _, _⟩ := frame
  have keep := host.keep
  have cover := site.cover
  have stack := site.stack
  have gap := site.gap
  have shown := site.shown
  have away := site.away
  have object := set.object
  have stackTaken := first.owned site.stackTaken
  have low : Part (r 2 - 112#64 - 4096#64, 4096) (r 2 - 4272#64, 4272) := by region
  have taken : H.Owned heap (r 2 - 112#64 - 4096#64) 4096 := used_part stackTaken low
  have named := first.owned site.taken
  have code' := code .entryInsert
  rv_run code'
  rv_heap (leads_new (n := 40) cover.heaps (room := by
    rw [units_one (by decide)]
    exact site.room.imp fun k all => first.room _ all)) with q out same1 kept1 grant
  obtain ⟨a, q10⟩ : ∃ a, q 10 = a := ⟨_, rfl⟩
  rw [q10] at grant
  have own := granted_own grant
  have fresh := unused_grant grant
  have nonzero : a ≠ 0#64 := grant.nonzero
  have later : Later p heap out := same1
  have step : Since H [] [(r 2 - 112#64 - 4096#64, 4096)] 1 heap out := .grant grant
  have value1 : readLE out (r 11) 8 = k := by
    have copy : Copy heap out (r 11) (r 11) 8 := step.copy named
      (List.forall_mem_singleton.mpr (away.mono low))
    rv_fact
  have code' := code .entryInsert
  rv_run code'
  refine leads_pause (known := fun e => Changes [(a + 32#64, 8)] out e ∧
    readLE e (a + 32#64) 8 = k ∧ Host p lib cell e ∧ Linked p CoreIndexRV64.image e ∧
    Later p heap e) ⟨by region, by rv_fact, by assumption, by assumption, by assumption⟩ ?_
  rintro mid ⟨stores, value2, host, code, same⟩
  have set1 : PointersAt p H (r 10 + 8#64) t key out := set.since step
    (List.forall_mem_singleton.mpr fun q mem => (gap q mem).mono low)
  have node (x : Word) (mem : x ∈ t.list) : (x, 40) ∈ setParts (r 10 + 8#64) t.list := by
    simp [setParts, mem]
  have away (q : Word × Nat) (mem : q ∈ setParts (r 10 + 8#64) t.list) : Apart (a, 40) q :=
    fresh.apart (set.used q mem)
  have slice : Part (a + 32#64, 8) (a, 40) := by region
  have nodes (x : Word) (mem : x ∈ t.list) : Copy heap mid x x 40 :=
    copy_keep (step.copy (set.used _ (node x mem)) (List.forall_mem_singleton.mpr
      ((gap _ (node x mem)).mono low))) stores (List.forall_mem_singleton.mpr
        ((away _ (node x mem)).mono slice))
  have side := side_copied side place.1 nodes
  have movable : Movable p (r 2 - 112#64 - 4096#64, 4096) (a :: (r 10 + 8#64) :: t.list) := by
    refine movable_cons (set.movable fun q mem => (gap q mem).mono low) (by region)
      ((fresh.apart taken).symm.mono_right (.head (by decide))) fun b mem => ?_
    have mem : (b, 40) ∈ setParts (r 10 + 8#64) t.list := by
      rcases List.mem_cons.mp mem with rfl | mem
      · exact .head _
      · exact node b mem
    exact ((away _ mem).mono (.head (by decide))).mono_right (.head (by decide))
  have tree : SetHeader mid (r 10 + 8#64) t := set1.tree.copied
    (changes_copy stores (List.forall_mem_singleton.mpr
      (((away _ (.head _)).mono slice).mono_right (.head (by decide)))))
    fun x mem => changes_copy stores (List.forall_mem_singleton.mpr
      (((away _ (node x mem)).mono slice).mono_right (.head (by decide))))
  rw [Side] at side
  have order := place.1
  rv_call (leads_graft (t := t) (h := r 10 + 8#64) (x := a) (xs := xs) (ys := ys) cover.trees)
    with q2 fin linked grown
  obtain ⟨t', tree', order'⟩ := grown
  have code' := code .entryInsert
  rv_run code' 110
  refine leads_pause (known := fun e => Changes [(r 10 + 8#64 + 32#64, 8)] fin e ∧
    Later p heap e) ⟨by region, by assumption⟩ ?_
  rintro e ⟨counted, same⟩
  obtain ⟨joined, total, perm⟩ := set.grown order place.2.1 place.2.2.1 grant stores value2 linked
    counted tree' order' taken fun q mem => (gap q mem).mono low
  have clear (s : Word × Nat) (part : Part s (r 2 - 4272#64, 4272))
      (off : Apart (r 2 - 112#64 - 4096#64, 4096) s) : Copy heap e s.1 s.1 s.2 :=
    total.copy (used_part stackTaken part) (List.forall_mem_cons.mpr ⟨off, fun q mem =>
      ((gap q mem).mono part).symm⟩)
  have frame := frame.copied same (clear (r 2 - 72#64, 72) (by region) (by region))
  have clear (q : Word × Nat) (mem : q ∈ setParts (r 10 + 8#64) t'.list) :
      Apart (r 2 - 4272#64, 4272) q := by
    simp only [setParts, List.mem_cons, List.mem_map, order', List.mem_append] at mem
    rcases mem with rfl | ⟨b, mem | rfl | mem, rfl⟩
    · exact gap _ (.head _)
    · exact gap _ (node b (by simp [order, mem]))
    · exact (fresh.apart stackTaken).symm
    · exact gap _ (node b (by simp [order, mem]))
  exact insert_byte site frame ⟨by rv_fact, by rv_fact, by rv_keeps⟩ joined clear
    (.inr ⟨new, perm.since first⟩) ((first.parts
      (List.forall_mem_singleton.mpr ⟨_, .head _, .refl⟩)).trans total (by simp)
        (List.forall_mem_cons.mpr ⟨.inl ⟨_, .head _, low⟩, fun q mem =>
          .inl ⟨q, .tail _ mem, .refl⟩⟩))

set_option maxRecDepth 65536 in
/-- `insert` adds the address at A1 to the set A0. -/
theorem leads_entryInsert (host : Host p lib cell m) (code : Linked p CoreIndexRV64.image m)
    (site : JoinSite p lib H h k t key r m) :
    Leads p lib ⟨coreRV64EntryInsertBase, r, m⟩
      (Handed H ⟨coreRV64EntryInsertBase, r, m⟩ (setInsertParts h t r) fun _ out =>
        Joined p H h t key k m out ∧ Since H [] (setInsertParts h t r) 1 m out) := by
  obtain rfl := site.r10
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
  have stack := site.stack
  have shown := site.shown
  have away := site.away
  have object := site.set.object
  have value := site.value
  have code' := code .entryInsert
  rv_run code'
  refine leads_pause (known := fun e => Changes [(r 2 - 72#64, 72)] m e ∧
    JoinFrame p lib cell r e) ⟨by region, ?_⟩ ?_
  · constructor <;> first | assumption | rv_fact
  rintro e ⟨stores, frame⟩
  have value1 : readLE e (r 11) 8 = k := by rv_fact
  have front : Part (r 2 - 72#64, 72) (r 2 - 4272#64, 4272) := by region
  have start : Since H [] [(r 2 - 4272#64, 4272)] 0 m e :=
    (Since.changes stores (List.forall_mem_singleton.mpr (used_part site.stackTaken front))).parts
      (List.forall_mem_singleton.mpr ⟨_, .head _, front⟩)
  have set := site.set.since start (List.forall_mem_singleton.mpr site.gap)
  have part : Part (r 2 + 18446744073709551504#64 - 4160#64, 4160) (r 2 - 4272#64, 4272) := by
    region
  have taken := used_part (start.owned site.stackTaken) part
  have clear := fun q mem => (site.gap q mem).mono part
  have host := frame.host
  have code := frame.code
  rv_call (leads_entryPlace (H := H) (t := t) (key := key) (k := k)) host code
    site.cover.trees with q out changes place
  have named : Copy e out (r 11) (r 11) 8 := changes_copy changes (List.forall_mem_singleton.mpr
    (away.mono part))
  have frame := frame.copied (changes_frozen changes (by simpa using by region))
    (changes_copy changes (by simpa using by region))
  have code' := code .entryInsert
  rv_run code' 62 114 150
  refine leads_pause (known := fun e2 => Changes [(r 2 - 88#64, 16)] out e2)
    (by region) ?_
  rintro e2 stores2
  have all : Changes [(r 2 - 4272#64, 4272)] e e2 :=
    (changes.parts (List.forall_mem_singleton.mpr ⟨_, .head _, part⟩)).trans
      (stores2.parts (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩))
  have first : Since H [] [(r 2 - 4272#64, 4272)] 0 m e2 :=
    start.trans (.changes all (List.forall_mem_singleton.mpr (start.owned site.stackTaken)))
      (by simp) (List.forall_mem_singleton.mpr (.inl ⟨_, .head _, .refl⟩))
  have set2 := site.set.since first (List.forall_mem_singleton.mpr site.gap)
  have frame := frame.copied (changes_frozen stores2 (by simpa using by region))
    (changes_copy stores2 (by simpa using by region))
  have nodes (x : Word) (mem : x ∈ t.list) : Copy out e2 x x 40 := changes_copy stores2 (by
    simpa using (site.gap (x, 40) (by simp [setParts, mem])).mono (by region))
  have value2 : readLE e2 (r 11) 8 = k := by rv_fact
  have code' := frame.code .entryInsert
  rcases place with ⟨none, known⟩ | ⟨q10, some, new, xs, ys, place⟩
  · rw [ite_eq_left none]
    rv_run code' 110
    exact insert_byte site frame ⟨by rv_fact, by rv_fact, by rv_keeps⟩ set2 site.gap
      (.inl ⟨known, rfl, rfl⟩) ((first.parts
        (List.forall_mem_singleton.mpr ⟨_, .head _, .refl⟩)).less (by decide))
  · rw [ite_eq_right some]
    have place := place.copied nodes
    obtain ⟨order, small, large, free⟩ := id place
    have next (w : Nat → Word) {flag : Word} (side : Side t (r 10 + 8#64) (q 11) flag xs ys e2)
        (w21 : w 21 = flag) (w2 : w 2 = r 2 - 112#64) (w8 : w 8 = q 11) (w18 : w 18 = r 10)
        (w19 : w 19 = cell) (w20 : w 20 = r 11) (w22 : w 22 = r 10 + 8#64)
        (kept : Keeps [3, 4, 23, 24, 25, 26, 27] w r) :=
      insert_node site frame set2 first new value2 place w2 w8 (w21.symm ▸ side) w18 w19 w20 w22
        kept
    have member (inside : q 11 ∈ t.list) (flag : Word)
        (value : (if k.toNat < (key (q 11)).toNat then 1#64 else 0#64) = flag)
        (side : Side t (r 10 + 8#64) (q 11) flag xs ys e2) :
        Leads p lib ⟨coreRV64EntryInsertBase + 52#64, q, e2⟩
          (Handed H ⟨coreRV64EntryInsertBase, r, m⟩ (setInsertParts (r 10 + 8#64) t r) fun _ out =>
            Joined p H (r 10 + 8#64) t key k m out ∧
              Since H [] (setInsertParts (r 10 + 8#64) t r) 1 m out) := by
      have other : r 10 + 8#64 ≠ q 11 := apart_ne ((List.pairwise_cons.mp set2.apart).1 (q 11, 40)
        (List.mem_map_of_mem inside)) (by decide) (by decide)
      have own := set2.own _ inside
      have name := set2.holds _ inside
      rv_run code' 156
      rv_run code' 62
      rw [ite_eq_right other]
      rv_run code' 62
      rw [value]
      exact next _ side (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact)
        (by rv_fact) (by rv_fact) (by rv_keeps)
    rcases free with ⟨leaf, top⟩ | ⟨head, free⟩ | ⟨last, free⟩
    · rv_run code' 156
      rv_run code' 62
      exact next _ (.inl ⟨rfl, .inl ⟨leaf, top⟩⟩) (by rv_fact) (by rv_fact)
        (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_keeps)
    · have mine := List.mem_of_mem_head? head
      exact member (by simp [order, mine]) _ (ite_eq_left (large _ mine))
        (.inl ⟨rfl, .inr ⟨head, free⟩⟩)
    · have mine := List.mem_of_getLast? last
      exact member (by simp [order, mine]) _ (ite_eq_right (small _ mine).not_gt)
        (.inr ⟨rfl, last, free⟩)

end BtcLean.Impl.ISA.RV64.Chain
