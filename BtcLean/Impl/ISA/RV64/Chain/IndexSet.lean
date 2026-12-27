import BtcLean.Impl.ISA.RV64.Chain.EntryPlace
import BtcLean.Impl.ISA.RV64.Chain.EntrySet.Grown
import BtcLean.Impl.ISA.RV64.Chain.IndexAdd.Cover
import BtcLean.Impl.ISA.RV64.Chain.IndexAdd.Frame
import BtcLean.Impl.ISA.RV64.Chain.IndexAdd.LateRegs
import BtcLean.Impl.ISA.RV64.Chain.Reached

/-!
  # The set of changed entries in `AddToBlockIndex` of Core on RV64

  Checked claims:
  * `index_set`: the function adds the new entry to the set of changed entries.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {M cell z : Word} {t : Shape}
  {key : Word → Word} {r u : Nat → Word} {heap : Memory}

/-- The set has the address `k` in addition. The program did not use a new node in `m`. -/
def Joined (p : Permissions) (H : Heap (Data p)) (h : Word) (t : Shape) (key : Word → Word)
    (k : Word) (m out : Memory) : Prop :=
  ∃ t' key', PointersAt p H h t' key' out ∧
    (k ∈ t.list.map key ∧ t' = t ∧ key' = key ∨
      k ∉ t.list.map key ∧ Extended H m t key k t' key')

/-- What the last part of the function changes. -/
abbrev joinParts (M : Word) (t : Shape) (r : Nat → Word) : List (Word × Nat) :=
  (r 2 - 5088#64, 4984) :: setParts (M + 128#64) t.list

/-- The registers at the return. -/
def LastRegs (cell z : Word) (r u : Nat → Word) : Prop :=
  u 2 = r 2 - 320#64 ∧ u 20 = cell ∧ u 21 = z + 40#64 ∧ Keeps [3, 4, 26, 27] u r

/-- The place is still free if the nodes keep their bytes. -/
theorem Place.copied {h k y : Word} {xs ys : List Word} {m : Memory}
    (place : Place t h key k y xs ys m) (nodes : ∀ x ∈ t.list, Copy m heap x x 40) :
    Place t h key k y xs ys heap := by
  obtain ⟨order, low, high, free⟩ := place
  refine ⟨order, low, high, ?_⟩
  rcases free with empty | ⟨first, free⟩ | ⟨last, free⟩
  · exact .inl empty
  · have := nodes y (by simp [order, List.mem_of_mem_head? first])
    exact .inr (.inl ⟨first, by rv_fact⟩)
  · have := nodes y (by simp [order, List.mem_of_getLast? last])
    exact .inr (.inr ⟨last, by rv_fact⟩)

/-- So is the side. -/
theorem side_copied {h y flag : Word} {xs ys : List Word} {m : Memory}
    (side : Side t h y flag xs ys m) (order : t.list = xs ++ ys)
    (nodes : ∀ x ∈ t.list, Copy m heap x x 40) : Side t h y flag xs ys heap := by
  rcases side with ⟨one, empty | ⟨first, free⟩⟩ | ⟨zero, last, free⟩
  · exact .inl ⟨one, .inl empty⟩
  · have := nodes y (by simp [order, List.mem_of_mem_head? first])
    exact .inl ⟨one, .inr ⟨first, by rv_fact⟩⟩
  · have := nodes y (by simp [order, List.mem_of_getLast? last])
    exact .inr ⟨zero, last, by rv_fact⟩

/-- The tree functions may change the links of the new node, too. -/
theorem movable_cons {a : Word} {s : Word × Nat} {bs : List Word} (rest : Movable p s bs)
    (own : Owned p.readable p.writable 8 (a, 32)) (gap : Apart s (a, 32))
    (apart : ∀ b ∈ bs, Apart (a, 32) (b, 32)) : Movable p s (a :: bs) :=
  ⟨List.forall_mem_cons.mpr ⟨own, rest.own⟩, List.forall_mem_cons.mpr ⟨gap, rest.gap⟩,
    List.pairwise_cons.mpr ⟨apart, rest.apart⟩⟩

set_option maxRecDepth 65536 in
/-- The function makes the node of the set and links it. -/
private theorem join_node {k y : Word} {xs ys : List Word} (host : Host p lib cell heap)
    (code : Linked p CoreIndexRV64.image heap) (cover : IndexCover p lib H)
    (stack : Owned p.readable p.writable 16 (r 2 - 5088#64, 5088))
    (stackTaken : H.Owned heap (r 2 - 5088#64) 5088)
    (set : PointersAt p H (M + 128#64) t key heap)
    (gap : ∀ q ∈ setParts (M + 128#64) t.list, Apart (r 2 - 5088#64, 5088) q)
    (place : Place t (M + 128#64) key k y xs ys heap) (u2 : u 2 = r 2 - 320#64) (u8 : u 8 = y)
    (side : Side t (M + 128#64) y (u 9) xs ys heap) (u18 : u 18 = M) (u19 : u 19 = M + 128#64)
    (u20 : u 20 = cell) (u21 : u 21 = k) (kept : Keeps [3, 4, 26, 27] u r)
    (room : ∃ k, H.room heap (k + 1)) :
    Leads p lib ⟨coreRV64AddToBlockIndexBase + 618#64, u, heap⟩
      (Reached (coreRV64AddToBlockIndexBase + 100#64) fun v out =>
        (∃ t' key', PointersAt p H (M + 128#64) t' key' out ∧
          Extended H heap t key k t' key') ∧
          Since H [] (joinParts M t r) 1 heap out ∧ Frozen p heap out ∧
            v 2 = r 2 - 320#64 ∧ v 20 = cell ∧ v 21 = k ∧ Keeps [3, 4, 26, 27] v r) := by
  have keep := host.keep
  have object := set.object
  have low : Part (r 2 - 320#64 - 4096#64, 4096) (r 2 - 5088#64, 5088) := by region
  have taken : H.Owned heap (r 2 - 320#64 - 4096#64) 4096 := used_part stackTaken low
  have code' := code .addToBlockIndex
  rv_run code'
  rv_heap (leads_new (n := 40) cover.heaps (room := by rwa [units_one (by decide)])) with
    q out same1 kept1 grant
  obtain ⟨a, q10⟩ : ∃ a, q 10 = a := ⟨_, rfl⟩
  rw [q10] at grant
  have own := granted_own grant
  have fresh := unused_grant grant
  have nonzero : a ≠ 0#64 := grant.nonzero
  have later : Later p heap out := same1
  have step : Since H [] [(r 2 - 320#64 - 4096#64, 4096)] 1 heap out := .grant grant
  have set1 : PointersAt p H (M + 128#64) t key out := set.since step
    (List.forall_mem_singleton.mpr fun q mem => (gap q mem).mono low)
  have code' := code .addToBlockIndex
  rv_run code'
  refine leads_pause (known := fun e => Changes [(a + 32#64, 8)] out e ∧
    readLE e (a + 32#64) 8 = k ∧ Host p lib cell e ∧ Linked p CoreIndexRV64.image e ∧
    Later p heap e) ⟨by region, by rv_fact, by assumption, by assumption, by assumption⟩ ?_
  rintro mid ⟨stores, value, host, code, same⟩
  have node (x : Word) (mem : x ∈ t.list) : (x, 40) ∈ setParts (M + 128#64) t.list := by
    simp [setParts, mem]
  have away (q : Word × Nat) (mem : q ∈ setParts (M + 128#64) t.list) : Apart (a, 40) q :=
    fresh.apart (set.used q mem)
  have slice : Part (a + 32#64, 8) (a, 40) := by region
  have nodes (x : Word) (mem : x ∈ t.list) : Copy heap mid x x 40 :=
    copy_keep (step.copy (set.used _ (node x mem)) (List.forall_mem_singleton.mpr
      ((gap _ (node x mem)).mono low))) stores (List.forall_mem_singleton.mpr
        ((away _ (node x mem)).mono slice))
  have side := side_copied side place.1 nodes
  have movable : Movable p (r 2 - 320#64 - 4096#64, 4096) (a :: (M + 128#64) :: t.list) := by
    refine movable_cons (set.movable fun q mem => (gap q mem).mono low) (by region)
      ((fresh.apart taken).symm.mono_right (.head (by decide))) fun b mem => ?_
    have mem : (b, 40) ∈ setParts (M + 128#64) t.list := by
      rcases List.mem_cons.mp mem with rfl | mem
      · exact .head _
      · exact node b mem
    exact ((away _ mem).mono (.head (by decide))).mono_right (.head (by decide))
  have tree : SetHeader mid (M + 128#64) t := set1.tree.copied
    (changes_copy stores (List.forall_mem_singleton.mpr
      (((away _ (.head _)).mono slice).mono_right (.head (by decide)))))
    fun x mem => changes_copy stores (List.forall_mem_singleton.mpr
      (((away _ (node x mem)).mono slice).mono_right (.head (by decide))))
  rw [Side] at side
  have order := place.1
  rv_call (leads_graft (t := t) (h := M + 128#64) (x := a) (xs := xs) (ys := ys) cover.trees)
    with q2 fin linked grown
  obtain ⟨t', tree', order'⟩ := grown
  have code' := code .addToBlockIndex
  rv_run code' 100
  refine leads_pause (known := fun e => Changes [(M + 128#64 + 32#64, 8)] fin e ∧
    Later p heap e) ⟨by region, by assumption⟩ ?_
  rintro e ⟨counted, same⟩
  obtain ⟨joined, total, perm⟩ := set.grown order place.2.1 place.2.2.1 grant stores value linked
    counted tree' order' taken fun q mem => (gap q mem).mono low
  exact reached ⟨⟨t', _, joined, perm⟩, total.parts (List.forall_mem_cons.mpr
    ⟨⟨_, .head _, by region⟩, fun q mem => ⟨q, .tail _ mem, .refl⟩⟩), same, by rv_fact, by rv_fact,
      by rv_fact, by rv_keeps⟩

set_option maxRecDepth 65536 in
/-- The function adds the address of the entry to the set. -/
theorem index_set (frame : IndexFrame p lib cell r heap) (cover : IndexCover p lib H)
    (stack : Owned p.readable p.writable 16 (r 2 - 5088#64, 5088))
    (stackTaken : H.Owned heap (r 2 - 5088#64) 5088)
    (set : PointersAt p H (M + 128#64) t key heap)
    (gap : ∀ q ∈ setParts (M + 128#64) t.list, Apart (r 2 - 5088#64, 5088) q)
    (saved : readLE heap (r 2 - 320#64) 8 = z + 40#64) (regs : LateRegs cell M z r u)
    (room : ∃ k, H.room heap (k + 1)) :
    Leads p lib ⟨coreRV64AddToBlockIndexBase + 590#64, u, heap⟩
      (Reached (coreRV64AddToBlockIndexBase + 100#64) fun v out =>
        Joined p H (M + 128#64) t key (z + 40#64) heap out ∧
          Since H [] (joinParts M t r) 1 heap out ∧ Frozen p heap out ∧ LastRegs cell z r v) := by
  obtain ⟨u2, u18, u19, u20, u21, u22, kept⟩ := regs
  have ⟨host, code, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := frame
  have keep := host.keep
  have code' := code .addToBlockIndex
  rv_run code'
  have move : M + 120#64 + 8#64 = M + 128#64 := by rw [BitVec.add_assoc]; rfl
  have low : Part (r 2 - 320#64 - 4160#64, 4160) (r 2 - 5088#64, 5088) := by region
  have taken : H.Owned heap (r 2 - 320#64 - 4160#64) 4160 := used_part stackTaken low
  have set1 := set
  have gap1 := gap
  have clear := fun q mem => (gap q mem).mono low
  have value : readLE heap (r 2 + 18446744073709551296#64) 8 = z + 40#64 := by rv_fact
  rw [← move] at set1 gap1 clear
  rv_call (leads_entryPlace (H := H) (t := t) (key := key) (k := z + 40#64)) host code
    cover.trees with q out changes place
  rw [move] at place
  have code' := code .addToBlockIndex
  rv_run code' 100
  refine leads_pause (known := fun e => Changes [(r 2 - 312#64, 16)] out e ∧
    Host p lib cell e ∧ Linked p CoreIndexRV64.image e)
    ⟨by region, by assumption, by assumption⟩ ?_
  rintro e ⟨stores, host, code⟩
  have all : Changes [(r 2 - 5088#64, 4984)] heap e :=
    (changes.parts (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩)).trans
      (stores.parts (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩))
  have area : Part (r 2 - 5088#64, 4984) (r 2 - 5088#64, 5088) := by region
  have first : Since H [] [(r 2 - 5088#64, 4984)] 0 heap e :=
    .changes all (List.forall_mem_singleton.mpr (used_part stackTaken area))
  have same : Frozen p heap e := changes_frozen all (by simpa using by region)
  have clear (s : Word × Nat) (part : Part s (r 2 - 5088#64, 5088)) (x : Word)
      (mem : x ∈ t.list) : Apart s (x, 40) :=
    (gap (x, 40) (by simp [setParts, mem])).mono part
  have set2 : PointersAt p H (M + 128#64) t key e := set.since first
    (List.forall_mem_singleton.mpr fun q mem => (gap q mem).mono area)
  have nodes (x : Word) (mem : x ∈ t.list) : Copy out e x x 40 := changes_copy stores (by
    simpa using clear _ (by region) x mem)
  rcases place with ⟨none, known⟩ | ⟨q10, some, new, xs, ys, place⟩
  · rw [ite_eq_left none]
    refine reached ⟨⟨t, key, set2, .inl ⟨known, rfl, rfl⟩⟩, (first.parts
      (List.forall_mem_singleton.mpr ⟨_, .head _, .refl⟩)).less (by decide), same, by rv_fact,
        by rv_fact, by rv_fact, by rv_keeps⟩
  · rw [ite_eq_right some]
    have place := place.copied nodes
    have code' := code .addToBlockIndex
    rv_run code'
    have next (w : Nat → Word) {flag : Word} (side : Side t (M + 128#64) (q 11) flag xs ys e)
        (w9 : w 9 = flag) (w2 : w 2 = r 2 - 320#64) (w8 : w 8 = q 11) (w18 : w 18 = M)
        (w19 : w 19 = M + 128#64) (w20 : w 20 = cell) (w21 : w 21 = z + 40#64)
        (kept : Keeps [3, 4, 26, 27] w r) :
        Leads p lib ⟨coreRV64AddToBlockIndexBase + 618#64, w, e⟩
          (Reached (coreRV64AddToBlockIndexBase + 100#64) fun v out =>
            Joined p H (M + 128#64) t key (z + 40#64) heap out ∧
              Since H [] (joinParts M t r) 1 heap out ∧ Frozen p heap out ∧
                LastRegs cell z r v) := by
      obtain ⟨k, room⟩ := room
      refine (join_node host code cover stack (first.owned stackTaken) set2 gap place w2 w8
        (w9.symm ▸ side) w18 w19 w20 w21 kept ⟨k, first.room _ room⟩).mono
          fun s ⟨at_, ⟨t', key', joined, perm⟩, since, same', regs⟩ =>
            ⟨at_, ⟨t', key', joined, .inr ⟨new, perm.since first⟩⟩, ?_, same.trans same', regs⟩
      exact ((first.parts (List.forall_mem_singleton.mpr ⟨_, .head _, .refl⟩)).trans since (by simp)
        fun q mem => .inl ⟨q, mem, .refl⟩).less (by decide)
    have member (inside : q 11 ∈ t.list) (flag : Word)
        (value : (if (z + 40#64).toNat < (key (q 11)).toNat then 1#64 else 0#64) = flag)
        (side : Side t (M + 128#64) (q 11) flag xs ys e) :
        Leads p lib ⟨coreRV64AddToBlockIndexBase + 672#64, Btcd.RiscV.put (Btcd.RiscV.put
          (Btcd.RiscV.put q 19 (M + 128#64)) 9 1#64) 8 (q 11), e⟩
          (Reached (coreRV64AddToBlockIndexBase + 100#64) fun v out =>
            Joined p H (M + 128#64) t key (z + 40#64) heap out ∧
              Since H [] (joinParts M t r) 1 heap out ∧ Frozen p heap out ∧
                LastRegs cell z r v) := by
      have other : M + 128#64 ≠ q 11 := apart_ne ((List.pairwise_cons.mp set2.apart).1 (q 11, 40)
        (List.mem_map_of_mem inside)) (by decide) (by decide)
      have own := set2.own _ inside
      have name := set2.holds _ inside
      rv_run code' 618
      rw [ite_eq_right other]
      rv_run code' 618
      rw [value]
      exact next _ side (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact)
        (by rv_fact) (by rv_fact) (by rv_keeps)
    obtain ⟨order, small, large, free⟩ := place
    rcases free with ⟨leaf, top⟩ | ⟨head, free⟩ | ⟨last, free⟩
    · rv_run code' 618
      exact next _ (.inl ⟨rfl, .inl ⟨leaf, top⟩⟩) (by rv_fact) (by rv_fact)
        (by rv_fact) (by rv_fact)
        (by rv_fact) (by rv_fact) (by rv_fact) (by rv_keeps)
    · have mine := List.mem_of_mem_head? head
      exact member (by simp [order, mine]) _ (ite_eq_left (large _ mine))
        (.inl ⟨rfl, .inr ⟨head, free⟩⟩)
    · have mine := List.mem_of_getLast? last
      exact member (by simp [order, mine]) _ (ite_eq_right (small _ mine).not_gt)
        (.inr ⟨rfl, last, free⟩)

end BtcLean.Impl.ISA.RV64.Chain
