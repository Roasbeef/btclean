import BtcLean.Impl.ISA.RV64.Chain.BlockIndex
import BtcLean.Impl.ISA.RV64.Chain.IndexSet
import BtcLean.Impl.ISA.X86.Chain.EntryPlace
import BtcLean.Impl.ISA.X86.Chain.EntrySet.JoinFrame
import BtcLean.Impl.ISA.X86.Chain.EntrySet.JoinSite

/-!
  # The insertion of an index entry into a set in Core on x86-64

  Checked claims:
  * `leads_entryInsert`: `std::set<CBlockIndex*>::insert` adds the address of an entry to the
    set.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain hiding Host IndexCover leads_entryPlace leads_graft leads_new
  leads_pause handed_back Handed Reached reached
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {h fs k y flag : Word}
  {t : Shape} {key : Word → Word} {xs ys : List Word} {r u : Nat → Word} {m heap : Memory}
  {f g : Flags}

/-- What the function changes: its stack, the links of the set and the number of nodes. -/
abbrev setInsertParts (h : Word) (t : Shape) (r : Nat → Word) : List (Word × Nat) :=
  (r 4 - 4232#64, 4232) :: setParts h t.list

/-- What the caller has after the call. -/
private abbrev Inserted (H : Heap (UserData p)) (h k : Word) (t : Shape) (key : Word → Word)
    (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word) : State → Prop :=
  Handed H ⟨coreAMD64EntryInsertBase, r, f, m, fs⟩ (setInsertParts h t r) fun _ out =>
    Joined (user p) H h t key k m out ∧ Since H [] (setInsertParts h t r) 1 m out

set_option maxRecDepth 65536 in
/-- The epilogue. -/
private theorem insert_exit (host : Host p lib fs) (site : JoinSite p lib H h k t key r m)
    (frame : JoinFrame p fs r m heap) (u4 : u 4 = r 4 - 72#64) (df : Forward u)
    (joined : Joined (user p) H h t key k m heap)
    (since : Since H [] (setInsertParts h t r) 1 m heap) :
    Leads p lib ⟨coreAMD64EntryInsertBase + 116#64, u, g, heap, fs⟩
      (Inserted H h k t key r f m fs) := by
  obtain ⟨code, back, s15, s14, s13, s12, s5, s3, sg⟩ := frame
  have ⟨guard, guardFixed, keep, bytes, null⟩ := host
  have stack := site.stack
  have top := site.top
  have link := site.link
  have code' := code .entryInsert
  x_run code'
  x_run code'
  exact handed_back (by x_fact) (by x_fact) (by x_keeps) (by x_fact) since.keeps ⟨joined, since⟩

/-- A grant may change fewer bytes than stated. -/
private theorem grant_wider {R S : List (Word × Nat)} {out : Memory} {n : Nat} {a : Word}
    (grant : H.Grant R heap out n a) (wide : ∀ q ∈ R, ∃ s ∈ S, Part q s) :
    H.Grant S heap out n a :=
  { grant with kept := fun x taken off => grant.kept x taken (outside_iff.mpr fun q mem hit => by
      obtain ⟨s, inside, part⟩ := wide q mem
      exact outside_iff.mp off s inside (part x hit)) }

set_option maxRecDepth 65536 in
/-- The function makes the node of the set and links it. -/
private theorem insert_node (host : Host p lib fs) (site : JoinSite p lib H h k t key r m)
    (frame : JoinFrame p fs r m heap) (before : Since H [] [(r 4 - 4232#64, 4232)] 0 m heap)
    (new : k ∉ t.list.map key) (place : Place t h key k y xs ys heap)
    (side : Side t h y flag xs ys heap) (value : readLE heap (r 6) 8 = k)
    (u4 : u 4 = r 4 - 72#64) (u5 : u 5 = y) (u3 : u 3 = r 7) (u12 : u 12 = r 6)
    (u14 : (u 14).setWidth 32 = flag.setWidth 32) (u15 : u 15 = h) (df : Forward u) :
    Leads p lib ⟨coreAMD64EntryInsertBase + 68#64, u, g, heap, fs⟩
      (Inserted H h k t key r f m fs) := by
  obtain rfl := site.r7
  have ⟨guard, guardFixed, keep, bytes, null⟩ := host
  have cover := site.cover
  have stack := site.stack
  have gap := site.gap
  have shown := site.shown
  have offStack := site.away
  have area : Part (r 4 - 4232#64, 4232) (r 4 - 4232#64, 4240) := .head (by decide)
  have set : PointersAt (user p) H (r 7 + 8#64) t key heap := site.set.since before
    (List.forall_mem_singleton.mpr fun q mem => (gap q mem).mono area)
  have stackTaken := before.owned site.stackTaken
  have named := before.owned site.taken
  have object : Owned (reads p) (writes p) 8 (r 7 + 8#64, 40) := set.object
  have objectGap : Apart (r 4 - 4232#64, 4240) (r 7 + 8#64, 40) := gap _ (.head _)
  have low : Part (r 4 + 18446744073709551536#64 - 4096#64, 4104) (r 4 - 4232#64, 4240) := by
    region
  have code := frame.code
  have code' := code .entryInsert
  x_run code'
  refine leads_pause (known := fun e => Changes [(r 4 - 80#64, 8)] heap e ∧
    readLE e (r 4 - 80#64) 8 = 4377006#64 ∧ Linked p CoreIndexAMD64.image e)
    ⟨by region, by x_fact, code⟩ ?_
  clear code code'
  rintro mid ⟨stores0, ret, code⟩
  have same0 : Frozen (user p) heap mid :=
    changes_frozen (p := user p) stores0 (by simpa using by region)
  have first : Since H [] [(r 4 - 80#64, 8)] 0 heap mid :=
    .changes stores0 (by simpa using used_part stackTaken (by region))
  have set0 : PointersAt (user p) H (r 7 + 8#64) t key mid := set.since first
    (List.forall_mem_singleton.mpr fun q mem => (gap q mem).mono (by region))
  have taken : H.Owned mid (r 4 + 18446744073709551536#64 - 4096#64) 4104 :=
    first.owned (used_part stackTaken low)
  x_heap (leads_new (n := 40) cover.heaps (room := by
    obtain ⟨k, room⟩ := site.room
    rw [units_one (by decide)]
    exact ⟨k, first.room _ (before.room _ room)⟩)) with q out same1 kept1 grant
  obtain ⟨a, q0⟩ : ∃ a, q 0 = a := ⟨_, rfl⟩
  rw [q0] at grant
  have own : Owned (reads p) (writes p) 16 (a, 40) := granted_own (p := user p) grant
  have fresh := unused_grant grant
  have nonzero : a ≠ 0#64 := grant.nonzero
  have grant := grant_wider grant (S := [(r 4 + 18446744073709551536#64 - 4096#64, 4104)])
    (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩)
  have step := Since.grant grant
  have set1 : PointersAt (user p) H (r 7 + 8#64) t key out := set0.since step
    (List.forall_mem_singleton.mpr fun q mem => (gap q mem).mono low)
  have away (q : Word × Nat) (mem : q ∈ setParts (r 7 + 8#64) t.list) : Apart (a, 40) q :=
    fresh.apart (set0.used q mem)
  have node (x : Word) (mem : x ∈ t.list) : (x, 40) ∈ setParts (r 7 + 8#64) t.list := by
    simp [setParts, mem]
  have stackNode : Apart (r 4 + 18446744073709551536#64 - 4096#64, 4104) (a, 40) :=
    (fresh.apart taken).symm
  have value0 : readLE mid (r 6) 8 = k := by x_fact
  have value1 : readLE out (r 6) 8 = k := by
    have copy : Copy mid out (r 6) (r 6) 8 := step.copy (first.owned named)
      (List.forall_mem_singleton.mpr (offStack.mono low))
    x_fact
  have code' := code .entryInsert
  x_run code'
  refine leads_pause (known := fun e => ∃ mid1, Changes [(a + 32#64, 8)] out mid1 ∧
    readLE mid1 (a + 32#64) 8 = k ∧ Changes [(r 4 - 80#64, 8)] mid1 e ∧
    readLE e (r 4 - 80#64) 8 = 4377034#64 ∧ Linked p CoreIndexAMD64.image e ∧
    Frozen (user p) heap e)
    ⟨Btcd.RiscV.storeLE 8 out (a + 32#64) k, by region, by x_fact,
      changes_store (fun _ _ => rfl) (by region) (.head _) _, by x_fact, code, same0⟩ ?_
  clear code code' same0
  rintro e ⟨mid1, stores, value, pushed, ret, code, same⟩
  have slice : Part (a + 32#64, 8) (a, 40) := by region
  have top : Part (r 4 - 80#64, 8) (r 4 - 4232#64, 4240) := by region
  have nodes (x : Word) (mem : x ∈ t.list) : Copy heap e x x 40 := by
    have clear := gap _ (node x mem)
    refine copy_keep (copy_keep (copy_trans (step.copy (set0.used _ (node x mem))
      (List.forall_mem_singleton.mpr (clear.mono low))) (changes_copy stores0
        (List.forall_mem_singleton.mpr (clear.mono top)))) stores
          (List.forall_mem_singleton.mpr ((away _ (node x mem)).mono slice))) pushed
            (List.forall_mem_singleton.mpr (clear.mono top))
  have side := side_copied side place.1 nodes
  have movable : Movable (user p) (r 4 + 18446744073709551536#64 - 4096#64, 4104)
      (a :: (r 7 + 8#64) :: t.list) := by
    refine movable_cons (set0.movable fun q mem => (gap q mem).mono low)
      (show Owned (reads p) (writes p) 8 (a, 32) by region)
      (stackNode.mono_right (.head (by decide))) fun b mem => ?_
    have mem : (b, 40) ∈ setParts (r 7 + 8#64) t.list := by
      rcases List.mem_cons.mp mem with rfl | mem
      · exact .head _
      · exact node b mem
    exact ((away _ mem).mono (.head (by decide))).mono_right (.head (by decide))
  have still (b : Word) (mem : (b, 40) ∈ setParts (r 7 + 8#64) t.list) : Copy out e b b 32 := by
    refine copy_keep (changes_copy stores (List.forall_mem_singleton.mpr
      (((away _ mem).mono slice).mono_right (.head (by decide))))) pushed
        (List.forall_mem_singleton.mpr (((gap _ mem).mono top).mono_right (.head (by decide))))
  have tree : SetHeader e (r 7 + 8#64) t := set1.tree.copied (still _ (.head _))
    fun x mem => still x (node x mem)
  rw [Side] at side
  have order := place.1
  have edi : BitVec.setWidth 64 (BitVec.setWidth 32 (u 14)) = flag := by
    rw [u14]
    rcases side with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
  x_call (leads_graft (t := t) (h := r 7 + 8#64) (x := a) (xs := xs) (ys := ys) cover.trees
    (place := by simp only [↓readPut, edi]; exact side)) with q2 fin linked grown
  obtain ⟨t', tree', order'⟩ := grown
  have linked : Changes ((r 4 + 18446744073709551536#64 - 4096#64, 4104) ::
      (a :: (r 7 + 8#64) :: t.list).map links) mid1 fin :=
    (pushed.parts (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩)).trans
      (linked.parts (List.forall_mem_cons.mpr ⟨⟨_, .head _, by region⟩,
        fun q mem => ⟨q, .tail _ mem, .refl⟩⟩))
  have code' := code .entryInsert
  x_run code' 116
  refine leads_pause (known := fun e => Changes [(r 7 + 8#64 + 32#64, 8)] fin e ∧
    Frozen (user p) heap e) ⟨by region, same⟩ ?_
  clear code code' same
  rintro last ⟨counted, same⟩
  obtain ⟨joined, total, perm⟩ := set0.grown order place.2.1 place.2.2.1 grant stores value linked
    counted tree' order' taken fun q mem => (gap q mem).mono low
  have whole : Since H [] (setInsertParts (r 7 + 8#64) t r) 1 heap last :=
    ((first.parts (T := setInsertParts (r 7 + 8#64) t r) (List.forall_mem_singleton.mpr
      ⟨_, .head _, by region⟩)).trans total (by simp) (List.forall_mem_cons.mpr
        ⟨.inl ⟨_, .head _, by region⟩, fun q mem => .inl ⟨q, .tail _ mem, .refl⟩⟩)).less (by decide)
  have saved : Part (r 4 - 64#64, 72) (r 4 - 4232#64, 4240) := by region
  have frame := frame.copied host same (copy_trans (total.copy (first.owned (used_part stackTaken
    saved)) (List.forall_mem_cons.mpr ⟨by region, fun q mem => ((gap q mem).mono saved).symm⟩))
    (changes_copy stores0 (by simpa using by region)))
  exact insert_exit host site frame (by x_fact) (by x_fact)
    ⟨t', _, joined, .inr ⟨new, (perm.since first).since before⟩⟩
    ((before.parts (List.forall_mem_singleton.mpr ⟨_, .head _, .refl⟩)).trans whole (by simp)
      fun q mem => .inl ⟨q, mem, .refl⟩)

set_option maxRecDepth 65536 in
/-- `insert` adds the address at RSI to the set RDI. -/
theorem leads_entryInsert (host : Host p lib fs) (code : Linked p CoreIndexAMD64.image m)
    (site : JoinSite p lib H h k t key r m) :
    Leads p lib ⟨coreAMD64EntryInsertBase, r, f, m, fs⟩
      (Handed H ⟨coreAMD64EntryInsertBase, r, f, m, fs⟩ (setInsertParts h t r) fun _ out =>
        Joined (user p) H h t key k m out ∧ Since H [] (setInsertParts h t r) 1 m out) := by
  obtain rfl := site.r7
  have ⟨guard, guardFixed, keep, bytes, null⟩ := host
  have stack := site.stack
  have top := site.top
  have link := site.link
  have df := site.df
  have shown := site.shown
  have away := site.away
  have stackTaken := site.stackTaken
  have code' := code .entryInsert
  x_run code'
  refine leads_pause (known := fun e => Changes [(r 4 - 80#64, 80)] m e ∧
    JoinFrame p fs r m e ∧ readLE e (r 4 - 80#64) 8 = 4376973#64)
    ⟨by region, ?_, by x_fact⟩ ?_
  · constructor <;> first | assumption | x_fact
  clear code code'
  rintro e ⟨stores, frame, ret⟩
  have front : Part (r 4 - 80#64, 80) (r 4 - 4232#64, 4240) := by region
  have value : readLE e (r 6) 8 = k := by
    have copy : Copy m e (r 6) (r 6) 8 := changes_copy stores (by simpa using away.mono front)
    exact (read_copied copy).trans site.value
  have start : Since H [] [(r 4 - 4232#64, 4232)] 0 m e :=
    (Since.changes stores (List.forall_mem_singleton.mpr (used_part stackTaken front))).parts
      (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩)
  have area : Part (r 4 - 4232#64, 4232) (r 4 - 4232#64, 4240) := .head (by decide)
  have set := site.set.since start (List.forall_mem_singleton.mpr fun q mem =>
    (site.gap q mem).mono area)
  have low : Part (r 4 + 18446744073709551536#64 - 4152#64, 4160) (r 4 - 4232#64, 4240) := by
    region
  have taken := used_part (start.owned stackTaken) low
  have clear : ∀ q ∈ setParts (r 7 + 8#64) t.list,
      Apart (r 4 + 18446744073709551536#64 - 4152#64, 4160) q :=
    fun q mem => (site.gap q mem).mono low
  have code := frame.code
  clear stores
  x_call (leads_entryPlace (H := H) (t := t) (key := key) (k := k)) host code
    site.cover.trees with q out changes place
  have step : Since H [] [(r 4 - 4232#64, 4232)] 0 e out :=
    .changes (changes.parts (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩))
      (List.forall_mem_singleton.mpr (used_part (start.owned stackTaken) area))
  have before : Since H [] [(r 4 - 4232#64, 4232)] 0 m out := start.trans step (by simp)
    (List.forall_mem_singleton.mpr (.inl ⟨_, .head _, .refl⟩))
  have value : readLE out (r 6) 8 = k := by
    have copy : Copy e out (r 6) (r 6) 8 := changes_copy changes
      (List.forall_mem_singleton.mpr (away.mono (by region)))
    exact (read_copied copy).trans value
  have frame := frame.copied host (changes_frozen (p := user p) changes (by simpa using by region))
    (changes_copy changes (by simpa using by region))
  have set2 := set.since step (List.forall_mem_singleton.mpr fun q mem =>
    (site.gap q mem).mono area)
  clear clear taken
  have code' := code .entryInsert
  x_run code' 68 116
  rcases place with ⟨none, known⟩ | ⟨q0, some, new, xs, ys, place⟩
  · refine leads_branch (fun _ => ?_) fun some => absurd none some
    x_run code' 68 116
    exact insert_exit host site frame (by x_fact) (by x_fact)
      ⟨t, key, set2, .inl ⟨known, rfl, rfl⟩⟩ ((before.parts
        (List.forall_mem_singleton.mpr ⟨_, .head _, .refl⟩)).less (by decide))
  refine leads_branch (fun none => absurd none some) fun _ => ?_
  have next (w : Nat → Word) (g : Flags) {flag : Word}
      (side : Side t (r 7 + 8#64) (q 2) flag xs ys out)
      (w14 : (w 14).setWidth 32 = flag.setWidth 32) (w4 : w 4 = r 4 - 72#64) (w5 : w 5 = q 2)
      (w12 : w 12 = r 6) (w15 : w 15 = r 7 + 8#64) (w3 : w 3 = r 7) (df : Forward w) :
      Leads p lib ⟨coreAMD64EntryInsertBase + 68#64, w, g, out, fs⟩
        (Inserted H (r 7 + 8#64) k t key r f m fs) :=
    insert_node host site frame before new place side value w4 w5 w3 w12 w14 w15 df
  have code' := code .entryInsert
  x_run code' 68
  have member (inside : q 2 ∈ t.list) (flag : Word)
      (value : (if k.toNat < (key (q 2)).toNat then 1#64 else 0#64) = flag)
      (side : Side t (r 7 + 8#64) (q 2) flag xs ys out) (w : Nat → Word) (g : Flags)
      (w4 : w 4 = r 4 - 72#64) (w5 : w 5 = q 2) (w2 : w 2 = q 2) (w12 : w 12 = r 6)
      (w15 : w 15 = r 7 + 8#64) (w3 : w 3 = r 7) (df : Forward w) :
      Leads p lib ⟨coreAMD64EntryInsertBase + 181#64, w, g, out, fs⟩
        (Inserted H (r 7 + 8#64) k t key r f m fs) := by
    have own : Owned (reads p) (writes p) 8 (q 2, 40) := set2.own _ inside
    have name := set2.holds _ inside
    x_run code' 68
    refine next _ _ side ?_ (by x_fact) (by x_fact) (by x_fact) (by x_fact) (by x_fact) (by x_fact)
    simp only [↓readPut, ← value]
    split_ifs <;> rfl
  have other (inside : q 2 ∈ t.list) : q 2 ≠ r 7 + 8#64 := (apart_ne ((List.pairwise_cons.mp
    set2.apart).1 (q 2, 40) (List.mem_map_of_mem inside)) (by decide) (by decide)).symm
  obtain ⟨order, small, large, free⟩ := place
  rcases free with ⟨leaf, top⟩ | ⟨head, free⟩ | ⟨last, free⟩
  · x_run code' 68 181
    exact next _ _ (.inl ⟨rfl, .inl ⟨leaf, top⟩⟩) (by x_fact) (by x_fact) (by x_fact) (by x_fact)
      (by x_fact) (by x_fact) (by x_fact)
  · have mine := List.mem_of_mem_head? head
    have inside : q 2 ∈ t.list := by simp [order, mine]
    x_run code' 68 181
    refine leads_branch (fun same => absurd same (other inside)) fun _ => ?_
    exact member inside _ (ite_eq_left (large _ mine)) (.inl ⟨rfl, .inr ⟨head, free⟩⟩) _ _
      (by x_fact) (by x_fact) (by x_fact) (by x_fact) (by x_fact) (by x_fact) (by x_fact)
  · have mine := List.mem_of_getLast? last
    have inside : q 2 ∈ t.list := by simp [order, mine]
    x_run code' 68 181
    refine leads_branch (fun same => absurd same (other inside)) fun _ => ?_
    exact member inside _ (ite_eq_right (small _ mine).not_gt) (.inr ⟨rfl, last, free⟩) _ _
      (by x_fact) (by x_fact) (by x_fact) (by x_fact) (by x_fact) (by x_fact) (by x_fact)

end BtcLean.Impl.ISA.X86.Chain
