import BtcLean.Impl.ISA.RV64.Chain.BlockIndex
import BtcLean.Impl.ISA.RV64.Chain.IndexSet
import BtcLean.Impl.ISA.X86.Chain.EntryPlace
import BtcLean.Impl.ISA.X86.Chain.IndexAdd.Cover
import BtcLean.Impl.ISA.X86.Chain.IndexAdd.Frame
import BtcLean.Impl.ISA.X86.Chain.IndexAdd.LateRegs
import BtcLean.Impl.ISA.X86.Chain.Reached

/-!
  # The set of changed entries in `AddToBlockIndex` of Core on x86-64

  Checked claims:
  * `index_set`: the function adds the new entry to the set of changed entries.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain hiding Host IndexCover IndexFrame LateRegs LastRegs
  joinParts leads_entryPlace leads_graft leads_new leads_pause handed_back Handed Reached reached
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {M fs z : Word} {t : Shape}
  {key : Word → Word} {r u : Nat → Word} {m heap : Memory} {g : Flags}

/-- What the last part of the function changes. -/
abbrev joinParts (M : Word) (t : Shape) (r : Nat → Word) : List (Word × Nat) :=
  (r 4 - 4568#64, 4504) :: setParts (M + 128#64) t.list

/-- The registers at the return. -/
def LastRegs (z : Word) (r u : Nat → Word) : Prop :=
  u 4 = r 4 - 296#64 ∧ u 3 = z + 40#64 ∧ Forward u

/-- A grant may change fewer bytes than stated. -/
private theorem grant_wider {R S : List (Word × Nat)} {out : Memory} {n : Nat} {a : Word}
    (grant : H.Grant R heap out n a) (wide : ∀ q ∈ R, ∃ s ∈ S, Part q s) :
    H.Grant S heap out n a :=
  { grant with kept := fun x taken off => grant.kept x taken (outside_iff.mpr fun q mem hit => by
      obtain ⟨s, inside, part⟩ := wide q mem
      exact outside_iff.mp off s inside (part x hit)) }

set_option maxRecDepth 65536 in
/-- The function makes the node of the set and links it. -/
private theorem join_node {k y flag : Word} {xs ys : List Word} (host : Host p lib fs)
    (code : Linked p CoreIndexAMD64.image heap) (cover : IndexCover p lib H)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4568#64, 4568))
    (stackTaken : H.Owned heap (r 4 - 4568#64) 4576)
    (set : PointersAt (user p) H (M + 128#64) t key heap)
    (gap : ∀ q ∈ setParts (M + 128#64) t.list, Apart (r 4 - 4568#64, 4576) q)
    (place : Place t (M + 128#64) key k y xs ys heap) (u4 : u 4 = r 4 - 296#64) (u5 : u 5 = y)
    (side : Side t (M + 128#64) y flag xs ys heap) (u13 : (u 13).setWidth 32 = flag.setWidth 32)
    (u12 : u 12 = M) (u14 : u 14 = M + 128#64) (u3 : u 3 = k) (df : Forward u)
    (room : ∃ k, H.room heap (k + 1)) :
    Leads p lib ⟨coreAMD64AddToBlockIndexBase + 768#64, u, g, heap, fs⟩
      (Reached (coreAMD64AddToBlockIndexBase + 129#64) fs fun v out =>
        (∃ t' key', PointersAt (user p) H (M + 128#64) t' key' out ∧
          Extended H heap t key k t' key') ∧
          Since H [] (joinParts M t r) 1 heap out ∧ Frozen (user p) heap out ∧
            v 4 = r 4 - 296#64 ∧ v 3 = k ∧ Forward v) := by
  have ⟨guard, guardFixed, keep, bytes, null⟩ := host
  have object : Owned (reads p) (writes p) 8 (M + 128#64, 40) := set.object
  have objectGap : Apart (r 4 - 4568#64, 4576) (M + 128#64, 40) := gap _ (.head _)
  have low : Part (r 4 + 18446744073709551312#64 - 4096#64, 4104) (r 4 - 4568#64, 4576) := by
    region
  have code' := code .addToBlockIndex
  x_run code'
  refine leads_pause (known := fun e => Changes [(r 4 - 304#64, 8)] heap e ∧
    readLE e (r 4 - 304#64) 8 = 2193066#64 ∧ Linked p CoreIndexAMD64.image e)
    ⟨by region, by x_fact, code⟩ ?_
  clear code code'
  rintro mid ⟨stores0, ret, code⟩
  have same0 : Frozen (user p) heap mid :=
    changes_frozen (p := user p) stores0 (by simpa using by region)
  have first : Since H [] [(r 4 - 304#64, 8)] 0 heap mid :=
    .changes stores0 (by simpa using used_part stackTaken (by region))
  have set0 : PointersAt (user p) H (M + 128#64) t key mid := set.since first
    (List.forall_mem_singleton.mpr fun q mem => (gap q mem).mono (by region))
  have taken : H.Owned mid (r 4 + 18446744073709551312#64 - 4096#64) 4104 :=
    first.owned (used_part stackTaken low)
  x_heap (leads_new (n := 40) cover.heaps (room := by
    obtain ⟨k, room⟩ := room
    rw [units_one (by decide)]
    exact ⟨k, first.room _ room⟩)) with q out same1 kept1 grant
  obtain ⟨a, q0⟩ : ∃ a, q 0 = a := ⟨_, rfl⟩
  rw [q0] at grant
  have own : Owned (reads p) (writes p) 16 (a, 40) := granted_own (p := user p) grant
  have fresh := unused_grant grant
  have nonzero : a ≠ 0#64 := grant.nonzero
  have grant := grant_wider grant (S := [(r 4 + 18446744073709551312#64 - 4096#64, 4104)])
    (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩)
  have step := Since.grant grant
  have set1 : PointersAt (user p) H (M + 128#64) t key out := set0.since step
    (List.forall_mem_singleton.mpr fun q mem => (gap q mem).mono low)
  have away (q : Word × Nat) (mem : q ∈ setParts (M + 128#64) t.list) : Apart (a, 40) q :=
    fresh.apart (set0.used q mem)
  have node (x : Word) (mem : x ∈ t.list) : (x, 40) ∈ setParts (M + 128#64) t.list := by
    simp [setParts, mem]
  have stackNode : Apart (r 4 + 18446744073709551312#64 - 4096#64, 4104) (a, 40) :=
    (fresh.apart taken).symm
  have code' := code .addToBlockIndex
  x_run code'
  refine leads_pause (known := fun e => ∃ mid1, Changes [(a + 32#64, 8)] out mid1 ∧
    readLE mid1 (a + 32#64) 8 = k ∧ Changes [(r 4 - 304#64, 8)] mid1 e ∧
    readLE e (r 4 - 304#64) 8 = 2193087#64 ∧ Linked p CoreIndexAMD64.image e ∧
    Frozen (user p) heap e)
    ⟨Btcd.RiscV.storeLE 8 out (a + 32#64) k, by region, by x_fact,
      changes_store (fun _ _ => rfl) (by region) (.head _) _, by x_fact, code, same0⟩ ?_
  clear code code' same0
  rintro e ⟨mid1, stores, value, pushed, ret, code, same⟩
  have slice : Part (a + 32#64, 8) (a, 40) := by region
  have top : Part (r 4 - 304#64, 8) (r 4 - 4568#64, 4576) := by region
  have nodes (x : Word) (mem : x ∈ t.list) : Copy heap e x x 40 := by
    have clear := gap _ (node x mem)
    refine copy_keep (copy_keep (copy_trans (step.copy (set0.used _ (node x mem))
      (List.forall_mem_singleton.mpr (clear.mono low))) (changes_copy stores0
        (List.forall_mem_singleton.mpr (clear.mono top)))) stores
          (List.forall_mem_singleton.mpr ((away _ (node x mem)).mono slice))) pushed
            (List.forall_mem_singleton.mpr (clear.mono top))
  have side := side_copied side place.1 nodes
  have movable : Movable (user p) (r 4 + 18446744073709551312#64 - 4096#64, 4104)
      (a :: (M + 128#64) :: t.list) := by
    refine movable_cons (set0.movable fun q mem => (gap q mem).mono low)
      (show Owned (reads p) (writes p) 8 (a, 32) by region)
      (stackNode.mono_right (.head (by decide))) fun b mem => ?_
    have mem : (b, 40) ∈ setParts (M + 128#64) t.list := by
      rcases List.mem_cons.mp mem with rfl | mem
      · exact .head _
      · exact node b mem
    exact ((away _ mem).mono (.head (by decide))).mono_right (.head (by decide))
  have still (b : Word) (mem : (b, 40) ∈ setParts (M + 128#64) t.list) : Copy out e b b 32 := by
    refine copy_keep (changes_copy stores (List.forall_mem_singleton.mpr
      (((away _ mem).mono slice).mono_right (.head (by decide))))) pushed
        (List.forall_mem_singleton.mpr (((gap _ mem).mono top).mono_right (.head (by decide))))
  have tree : SetHeader e (M + 128#64) t := set1.tree.copied (still _ (.head _))
    fun x mem => still x (node x mem)
  rw [Side] at side
  have order := place.1
  have edi : BitVec.setWidth 64 (BitVec.setWidth 32 (u 13)) = flag := by
    rw [u13]
    rcases side with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
  x_call (leads_graft (t := t) (h := M + 128#64) (x := a) (xs := xs) (ys := ys) cover.trees
    (place := by simp only [↓readPut, edi]; exact side)) with q2 fin linked grown
  obtain ⟨t', tree', order'⟩ := grown
  have linked : Changes ((r 4 + 18446744073709551312#64 - 4096#64, 4104) ::
      (a :: (M + 128#64) :: t.list).map links) mid1 fin :=
    (pushed.parts (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩)).trans
      (linked.parts (List.forall_mem_cons.mpr ⟨⟨_, .head _, by region⟩,
        fun q mem => ⟨q, .tail _ mem, .refl⟩⟩))
  have code' := code .addToBlockIndex
  x_run code' 129
  refine leads_pause (known := fun e => Changes [(M + 128#64 + 32#64, 8)] fin e ∧
    Frozen (user p) heap e) ⟨by region, same⟩ ?_
  clear code code' same
  rintro last ⟨counted, same⟩
  obtain ⟨joined, total, perm⟩ := set0.grown order place.2.1 place.2.2.1 grant stores value linked
    counted tree' order' taken fun q mem => (gap q mem).mono low
  have whole := (first.parts (T := joinParts M t r) (List.forall_mem_singleton.mpr
    ⟨_, .head _, by region⟩)).trans total (by simp) (List.forall_mem_cons.mpr
      ⟨.inl ⟨_, .head _, by region⟩, fun q mem => .inl ⟨q, .tail _ mem, .refl⟩⟩)
  exact .done ⟨rfl, rfl, ⟨t', _, joined, perm.since first⟩, whole.less (by decide), same, by x_fact,
    by x_fact, by x_fact⟩

set_option maxRecDepth 65536 in
/-- The function adds the address of the entry to the set. -/
theorem index_set (host : Host p lib fs) (frame : IndexFrame p fs r m heap)
    (cover : IndexCover p lib H) (stack : Owned (reads p) (writes p) 16 (r 4 - 4568#64, 4568))
    (stackTaken : H.Owned heap (r 4 - 4568#64) 4576)
    (set : PointersAt (user p) H (M + 128#64) t key heap)
    (gap : ∀ q ∈ setParts (M + 128#64) t.list, Apart (r 4 - 4568#64, 4576) q)
    (saved : readLE heap (r 4 - 272#64) 8 = z + 40#64) (regs : LateRegs M z r u)
    (room : ∃ k, H.room heap (k + 1)) :
    Leads p lib ⟨coreAMD64AddToBlockIndexBase + 722#64, u, g, heap, fs⟩
      (Reached (coreAMD64AddToBlockIndexBase + 129#64) fs fun v out =>
        Joined (user p) H (M + 128#64) t key (z + 40#64) heap out ∧
          Since H [] (joinParts M t r) 1 heap out ∧ Frozen (user p) heap out ∧
            LastRegs z r v) := by
  obtain ⟨u4, u3, u12, u13, u14, df⟩ := regs
  have ⟨guard, guardFixed, keep, bytes, null⟩ := host
  have code' := frame.code .addToBlockIndex
  have move : M + 120#64 + 8#64 = M + 128#64 := by rw [BitVec.add_assoc]; rfl
  x_run code'
  refine leads_pause (known := fun e => Changes [(r 4 - 304#64, 8)] heap e ∧
    readLE e (r 4 - 304#64) 8 = 2193025#64 ∧ readLE e (r 4 - 272#64) 8 = z + 40#64)
    ⟨by region, by x_fact, by x_fact⟩ ?_
  clear code'
  rintro mid ⟨stores0, ret, value⟩
  have same0 : Frozen (user p) heap mid :=
    changes_frozen (p := user p) stores0 (by simpa using by region)
  have first : Since H [] [(r 4 - 304#64, 8)] 0 heap mid :=
    .changes stores0 (by simpa using used_part stackTaken (by region))
  have code := frame.code.frozen same0
  have low : Part (r 4 + 18446744073709551312#64 - 4152#64, 4160) (r 4 - 4568#64, 4576) := by
    region
  have taken : H.Owned mid (r 4 + 18446744073709551312#64 - 4152#64) 4160 :=
    first.owned (used_part stackTaken low)
  have set0 : PointersAt (user p) H (M + 120#64 + 8#64) t key mid := by
    rw [move]
    exact set.since first
      (List.forall_mem_singleton.mpr fun q mem => (gap q mem).mono (by region))
  have clear : ∀ q ∈ setParts (M + 120#64 + 8#64) t.list,
      Apart (r 4 + 18446744073709551312#64 - 4152#64, 4160) q := by
    rw [move]
    exact fun q mem => (gap q mem).mono low
  x_call (leads_entryPlace (H := H) (t := t) (key := key) (k := z + 40#64)) host code
    cover.trees with q out changes place
  have area : Part (r 4 - 4568#64, 4504) (r 4 - 4568#64, 4576) := .head (by decide)
  have all : Changes [(r 4 - 4568#64, 4504)] heap out :=
    (stores0.parts (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩)).trans
      (changes.parts (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩))
  have step : Since H [] [(r 4 - 4568#64, 4504)] 0 heap out :=
    .changes all (List.forall_mem_singleton.mpr (used_part stackTaken area))
  have same : Frozen (user p) heap out :=
    changes_frozen (p := user p) all (by simpa using by region)
  have set2 : PointersAt (user p) H (M + 128#64) t key out := set.since step
    (List.forall_mem_singleton.mpr fun q mem => (gap q mem).mono area)
  clear set0 first same0 stores0 clear taken low
  have code' := code .addToBlockIndex
  x_run code' 129
  rcases place with ⟨none, known⟩ | ⟨q0, some, new, xs, ys, place⟩
  · refine leads_branch (fun _ => ?_) fun some => absurd none some
    refine .done ⟨rfl, rfl, ⟨t, key, set2, .inl ⟨known, rfl, rfl⟩⟩, (step.parts
      (List.forall_mem_singleton.mpr ⟨_, .head _, .refl⟩)).less (by decide), same, by x_fact,
        by x_fact, by x_fact⟩
  refine leads_branch (fun none => absurd none some) fun _ => ?_
  have next (w : Nat → Word) (g : Flags) {flag : Word}
      (side : Side t (M + 128#64) (q 2) flag xs ys out)
      (w13 : (w 13).setWidth 32 = flag.setWidth 32) (w4 : w 4 = r 4 - 296#64) (w5 : w 5 = q 2)
      (w12 : w 12 = M) (w14 : w 14 = M + 128#64) (w3 : w 3 = z + 40#64) (df : Forward w) :
      Leads p lib ⟨coreAMD64AddToBlockIndexBase + 768#64, w, g, out, fs⟩
        (Reached (coreAMD64AddToBlockIndexBase + 129#64) fs fun v out =>
          Joined (user p) H (M + 128#64) t key (z + 40#64) heap out ∧
            Since H [] (joinParts M t r) 1 heap out ∧ Frozen (user p) heap out ∧
              LastRegs z r v) := by
    obtain ⟨k, room⟩ := room
    refine (join_node host code cover stack (step.owned stackTaken) set2 gap place w4 w5
      side w13 w12 w14 w3 df ⟨k, step.room _ room⟩).mono
        fun s ⟨at_, base, ⟨t', key', joined, perm⟩, since, same', regs⟩ =>
          ⟨at_, base, ⟨t', key', joined, .inr ⟨new, perm.since step⟩⟩, ?_, same.trans same', regs⟩
    exact ((step.parts (List.forall_mem_singleton.mpr ⟨_, .head _, .refl⟩)).trans since (by simp)
      fun q mem => .inl ⟨q, mem, .refl⟩).less (by decide)
  have code' := code .addToBlockIndex
  x_run code' 768
  have member (inside : q 2 ∈ t.list) (flag : Word)
      (value : (if (z + 40#64).toNat < (key (q 2)).toNat then 1#64 else 0#64) = flag)
      (side : Side t (M + 128#64) (q 2) flag xs ys out) (w : Nat → Word) (g : Flags)
      (w4 : w 4 = r 4 - 296#64) (w5 : w 5 = q 2) (w2 : w 2 = q 2)
      (w12 : w 12 = M) (w14 : w 14 = M + 128#64) (w3 : w 3 = z + 40#64) (df : Forward w) :
      Leads p lib ⟨coreAMD64AddToBlockIndexBase + 829#64, w, g, out, fs⟩
        (Reached (coreAMD64AddToBlockIndexBase + 129#64) fs fun v out =>
          Joined (user p) H (M + 128#64) t key (z + 40#64) heap out ∧
            Since H [] (joinParts M t r) 1 heap out ∧ Frozen (user p) heap out ∧
              LastRegs z r v) := by
    have own : Owned (reads p) (writes p) 8 (q 2, 40) := set2.own _ inside
    have name := set2.holds _ inside
    x_run code' 768
    refine next _ _ side ?_ (by x_fact) (by x_fact) (by x_fact) (by x_fact) (by x_fact) (by x_fact)
    simp only [↓readPut, ← value]
    split_ifs <;> rfl
  have other (inside : q 2 ∈ t.list) : q 2 ≠ M + 128#64 := (apart_ne ((List.pairwise_cons.mp
    set2.apart).1 (q 2, 40) (List.mem_map_of_mem inside)) (by decide) (by decide)).symm
  obtain ⟨order, small, large, free⟩ := place
  rcases free with ⟨leaf, top⟩ | ⟨head, free⟩ | ⟨last, free⟩
  · x_run code' 768 829
    exact next _ _ (.inl ⟨rfl, .inl ⟨leaf, top⟩⟩) (by x_fact) (by x_fact) (by x_fact) (by x_fact)
      (by x_fact) (by x_fact) (by x_fact)
  · have mine := List.mem_of_mem_head? head
    have inside : q 2 ∈ t.list := by simp [order, mine]
    x_run code' 768 829
    refine leads_branch (fun same => absurd same (other inside)) fun _ => ?_
    exact member inside _ (ite_eq_left (large _ mine)) (.inl ⟨rfl, .inr ⟨head, free⟩⟩) _ _
      (by x_fact) (by x_fact) (by x_fact) (by x_fact) (by x_fact) (by x_fact) (by x_fact)
  · have mine := List.mem_of_getLast? last
    have inside : q 2 ∈ t.list := by simp [order, mine]
    x_run code' 768 829
    refine leads_branch (fun same => absurd same (other inside)) fun _ => ?_
    exact member inside _ (ite_eq_right (small _ mine).not_gt) (.inr ⟨rfl, last, free⟩) _ _
      (by x_fact) (by x_fact) (by x_fact) (by x_fact) (by x_fact) (by x_fact) (by x_fact)

end BtcLean.Impl.ISA.X86.Chain
