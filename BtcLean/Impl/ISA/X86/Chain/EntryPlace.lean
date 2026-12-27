import BtcLean.Impl.ISA.BlockImages.CoreIndexAMD64
import BtcLean.Impl.ISA.RV64.Chain.EntryPlace
import BtcLean.Impl.ISA.X86.Chain.OutsideCalls
import BtcLean.Impl.ISA.X86.Chain.Reached
import BtcLean.Impl.ISA.X86.Chain.TreeLibrary

/-!
  # The place of a new index entry in a set in Core on x86-64

  Checked claims:
  * `leads_entryPlace`: `_M_get_insert_unique_pos` tells whether the set has the address.
    If not, it returns a node with a free place for the new one.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain hiding Host Reached reached Stepping Grafting Grafted treeLibrary
  leads_before leads_graft leads_entryPlace leads_pause
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {h fs k x q : Word}
  {t s : Shape} {key : Word → Word} {m heap : Memory} {r u w : Nat → Word} {f g : Flags}
  {xs ys : List Word}

/-- The end of the walk. RBX is a node with a free place, R8B tells whether the place is the
left one. -/
private def Walked (t : Shape) (key : Word → Word) (k : Word) (w : Nat → Word) (heap : Memory)
    (v : Nat → Word) (fin : Memory) : Prop :=
  heap = fin ∧ Keeps [4, 5, 7, 12, 13, 14, 15, 48] v w ∧ v 1 = k ∧
    ∃ x ∈ t.list, v 3 = x ∧ v 2 = key x ∧ ∃ xs ys, Cut t key k xs [] ys ∧
      ((v 8).setWidth 8 = 1#8 ∧ ys.head? = some x ∧ readLE heap (x + 16#64) 8 = 0#64 ∨
        (v 8).setWidth 8 = 0#8 ∧ xs.getLast? = some x ∧ readLE heap (x + 24#64) 8 = 0#64)

set_option maxRecDepth 65536 in
/-- The walk from a node. Its address is in RBX. -/
private theorem place_walk (code : Linked p CoreIndexAMD64.image heap)
    (set : PointersAt (user p) H h t key heap) (cut : Cut t key k xs s.list ys)
    (tree : Planted heap s x q) (some : x ≠ 0#64) (u1 : u 1 = k) (u3 : u 3 = x)
    (kept : Keeps [4, 5, 7, 12, 13, 14, 15, 48] u w) :
    Leads p lib ⟨coreAMD64EntryPlaceBase + 51#64, u, g, heap, fs⟩
      (Reached (coreAMD64EntryPlaceBase + 76#64) fs (Walked t key k w heap)) := by
  induction s generalizing u g x q xs ys with
  | leaf => exact absurd tree some
  | node red l a s left right =>
    obtain ⟨rfl, _, _, _, one, two⟩ := tree
    have mem : x ∈ t.list := by simp [cut.order, Shape.list]
    have code' := code .entryPlace
    have own : Owned (reads p) (writes p) 8 (x, 40) := set.own x mem
    have name := set.holds x mem
    x_run code' 71
    by_cases less : k.toNat < (key x).toNat
    · have next := cut.left set.sorted less
      simp only [ite_eq_left less]
      x_run code' 51 76
      refine leads_branch (fun zero => ?_) fun child => ?_
      · rw [zero] at one
        rw [one.empty] at next
        exact reached ⟨rfl, by x_keeps, by x_fact, x, mem, by x_fact, by x_fact,
          xs, _, next, .inl ⟨by simp only [↓readPut, blend_read_8], rfl, zero⟩⟩
      · x_run code' 51
        exact left next one child (by x_fact) (by x_fact) (by x_keeps)
    · have next := cut.right set.sorted (Nat.not_lt.mp less)
      simp only [ite_eq_right less]
      x_run code' 51 76
      refine leads_branch (fun zero => ?_) fun child => ?_
      · rw [zero] at two
        rw [two.empty] at next
        exact reached ⟨rfl, by x_keeps, by x_fact, x, mem, by x_fact, by x_fact,
          _, ys, next, .inr ⟨by simp only [↓readPut, blend_read_8], by simp, zero⟩⟩
      · x_run code' 51
        exact right next two child (by x_fact) (by x_fact) (by x_keeps)

/-- The saved registers, and the memory that has changed. -/
private def PlaceSaved (p : Permissions) (fs : Word) (r : Nat → Word) (m heap : Memory) : Prop :=
  Linked p CoreIndexAMD64.image heap ∧ Changes [(r 4 - 4152#64, 4152)] m heap ∧
    Frozen (user p) m heap ∧ readLE heap (r 4) 8 = readLE m (r 4) 8 ∧
    readLE heap (r 4 - 8#64) 8 = r 5 ∧ readLE heap (r 4 - 16#64) 8 = r 3 ∧
    readLE heap (r 4 - 32#64) 8 = readLE heap (fs + 40#64) 8

set_option maxRecDepth 65536 in
/-- The return of the function. -/
private theorem place_exit {out : (Nat → Word) → Memory → Prop} (host : Host p lib fs)
    (link : Canonical (readLE m (r 4) 8))
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4152#64, 4152)) (top : Shown (reads p) 8 (r 4, 8))
    (frame : PlaceSaved p fs r m heap) (u4 : u 4 = r 4 - 40#64) (df : Forward u)
    (kept : Keeps [12, 13, 14, 15] u r) (result : ∀ q, q 0 = u 3 → q 2 = u 6 → out q heap) :
    Leads p lib ⟨coreAMD64EntryPlaceBase + 97#64, u, g, heap, fs⟩
      (Returned saved ⟨coreAMD64EntryPlaceBase, r, f, m, fs⟩ [(r 4 - 4152#64, 4152)] out) := by
  obtain ⟨code, changes, same, back, s5, s3, sg⟩ := frame
  have ⟨guard, guardFixed, keep, bytes, null⟩ := host
  have code' := code .entryPlace
  x_run code'
  x_run code'
  x_return
  exact result _ (by x_fact) (by x_fact)

set_option maxRecDepth 65536 in
/-- `_M_get_insert_unique_pos` searches the address at RSI in the set RDI. RDX is zero if the set
has it. Otherwise RDX is the place for the new node. -/
theorem leads_entryPlace (host : Host p lib fs) (code : Linked p CoreIndexAMD64.image m)
    (cover : lib.Covers (treeLibrary p)) (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4152#64, 4152)) (top : Shown (reads p) 8 (r 4, 8))
    (stackTaken : H.Owned m (r 4 - 4152#64) 4160)
    (set : PointersAt (user p) H (r 7 + 8#64) t key m)
    (gap : ∀ q ∈ setParts (r 7 + 8#64) t.list, Apart (r 4 - 4152#64, 4160) q)
    (shown : Shown (reads p) 8 (r 6, 8)) (away : Apart (r 4 - 4152#64, 4152) (r 6, 8))
    (value : readLE m (r 6) 8 = k) :
    Leads p lib ⟨coreAMD64EntryPlaceBase, r, f, m, fs⟩
      (Returned saved ⟨coreAMD64EntryPlaceBase, r, f, m, fs⟩ [(r 4 - 4152#64, 4152)] fun q heap =>
        q 2 = 0#64 ∧ k ∈ t.list.map key ∨ q 0 = 0#64 ∧ q 2 ≠ 0#64 ∧ k ∉ t.list.map key ∧
          ∃ xs ys, Place t (r 7 + 8#64) key k (q 2) xs ys heap) := by
  have ⟨guard, guardFixed, keep, bytes, null⟩ := host
  have code' := code .entryPlace
  have object : Owned (reads p) (writes p) 8 (r 7 + 8#64, 40) := set.object
  have off := gap (r 7 + 8#64, 40) (.head _)
  have front : readLE m (r 7 + 24#64) 8 = t.list.headD (r 7 + 8#64) := by
    have := set.tree.first
    rwa [BitVec.add_assoc] at this
  x_run code' 38 128
  refine leads_pause (known := fun heap => Changes [(r 4 - 40#64, 40)] m heap ∧
    readLE heap (r 4) 8 = readLE m (r 4) 8 ∧
    readLE heap (r 4 - 8#64) 8 = r 5 ∧ readLE heap (r 4 - 16#64) 8 = r 3 ∧
    readLE heap (r 4 - 32#64) 8 = readLE m (fs + 40#64) 8 ∧
    Linked p CoreIndexAMD64.image heap)
    ⟨by region, by x_fact, by x_fact, by x_fact, by x_fact, code⟩ ?_
  clear code code'
  rintro heap ⟨changes, back, s5, s3, sg, code⟩
  have same : Frozen (user p) m heap :=
    changes_frozen (p := user p) changes (by simpa using by region)
  have part : Part (r 4 - 40#64, 40) (r 4 - 4152#64, 4152) := by region
  have wide : Part (r 4 - 4152#64, 4152) (r 4 - 4152#64, 4160) := .head (by decide)
  have fixed := fixed_copy (p := user p) same guardFixed
  have frame : PlaceSaved p fs r m heap := ⟨code,
    changes_parts changes (by simpa using part), same, back, s5, s3, by x_fact⟩
  have step : Since H [] [(r 4 - 40#64, 40)] 0 m heap :=
    .changes changes (by simpa using used_part stackTaken (part.trans wide))
  have root : readLE heap (r 7 + 16#64) 8 = readLE m (r 7 + 16#64) 8 := by x_fact
  have value' : readLE heap (r 6) 8 = k := by x_fact
  replace set := set.since step fun q mem s inside => by
    rw [List.mem_singleton.mp mem]
    exact (gap s inside).mono (part.trans wide)
  have tree := set.tree.tree
  rw [BitVec.add_assoc, show 8#64 + 8#64 = 16#64 from rfl, root] at tree
  have code' := code .entryPlace
  have live := host.live (a := r 7 + 8#64) (by region)
  refine leads_branch (fun none => ?_) fun some => ?_
  · rw [none] at tree
    obtain rfl := tree.empty
    rw [Shape.list, List.headD_nil] at front
    x_run code' 97
    x_run code' 97
    refine place_exit host link stack top frame (by x_fact) (by x_fact) (by x_keeps)
      fun q q0 q2 => ?_
    have q0 : q 0 = 0#64 := by x_fact
    have q2 : q 2 = r 7 + 8#64 := by x_fact
    exact .inr ⟨q0, q2 ▸ live, List.not_mem_nil, [], [], rfl, by simp, by simp, .inl ⟨rfl, q2⟩⟩
  · x_run code' 51
    refine (place_walk (k := k) code set (xs := []) (ys := []) ⟨by simp, by simp, by simp⟩ tree
      some (by x_fact) (by x_fact) (fun _ _ => rfl)).bind ?_
    rintro ⟨_, v, g, _, fs⟩ ⟨rfl, rfl, rfl, now, v1, x, mem, v3, v2, xs, ys, cut, place⟩
    dsimp only at now v1 v3 v2 place ⊢
    have v4 : v 4 = r 4 - 40#64 := by x_fact
    have v5 : v 5 = r 6 := by x_fact
    have v7 : v 7 = r 7 := by x_fact
    have df : Forward v := by x_fact
    have kept : Keeps [12, 13, 14, 15] v r := by x_keeps
    clear now
    have order : t.list = xs ++ ys := by simpa using cut.order
    have own : Owned (reads p) (writes p) 8 (x, 40) := set.own x mem
    have away := gap (x, 40) (by simp [setParts, mem])
    have live := set.tree.tree.nonzero x mem
    rcases place with ⟨v8, first, free⟩ | ⟨v8, last, free⟩
    · obtain ⟨ws, rfl⟩ : ∃ ws, ys = x :: ws := by
        cases ys with
        | nil => simp at first
        | cons z ws => exact ⟨ws, by simpa using first⟩
      x_run code' 132
      rw [v8, ite_eq_right (by decide : ¬1#8 = 0#8)]
      rcases List.eq_nil_or_concat xs with rfl | ⟨zs, j, rfl⟩
      · replace front : readLE m (r 7 + 24#64) 8 = x := by rw [front, order]; rfl
        x_run code' 168 138
        x_run code' 97
        refine place_exit host link stack top frame (by x_fact) (by x_fact) (by x_keeps)
          fun q q0 q2 => ?_
        have q0 : q 0 = 0#64 := by x_fact
        have q2 : q 2 = x := by x_fact
        exact .inr ⟨q0, q2 ▸ live, cut.first, [], _, order, by simp, cut.high,
          .inr (.inl ⟨by rw [q2]; rfl, by rw [q2]; exact free⟩)⟩
      · rw [List.concat_eq_append] at cut order
        have differs : t.list.headD (r 7 + 8#64) ≠ x := fun same => by
          rw [order] at same
          have apart := (List.pairwise_cons.mp set.apart).2
          rw [order, List.map_append, List.pairwise_append] at apart
          obtain ⟨z, zs', front⟩ := List.exists_cons_of_ne_nil (List.append_ne_nil_of_right_ne_nil
            zs (List.cons_ne_nil j []))
          rw [front] at same apart
          obtain rfl : z = x := by simpa using same
          exact apart_ne (apart.2.2 (z, 40) (by simp) (z, 40) (by simp)) (by decide) (by decide) rfl
        x_run code' 168 138
        refine leads_branch (fun same => absurd same differs) fun _ => ?_
        have low : Part (r 4 - 4144#64, 4104) (r 4 - 4152#64, 4160) := by region
        x_run code'
        refine leads_pause (known := fun mid => Changes [(r 4 - 48#64, 8)] heap mid ∧
          readLE mid (r 4 - 48#64) 8 = 2233346#64) ⟨by region, by x_fact⟩ ?_
        rintro mid ⟨stores, ret⟩
        have same1 := changes_frozen (p := user p) stores (by simpa using by region)
        have first := changes_parts (qs := [(r 4 - 4144#64, 4104)]) stores (by
          simpa using by region)
        have used := step.owned (used_part stackTaken low)
        have earlier := set.since (.changes first (by simpa using used)) fun q mem s inside => by
          rw [List.mem_singleton.mp mem]
          exact (gap s inside).mono low
        have code := frame.1.frozen same1
        have movable := earlier.movable (q := (r 4 - 4144#64, 4104))
          fun q mem => (gap q mem).mono low
        have place : r 4 + 18446744073709551568#64 - 4096#64 = r 4 - 4144#64 := by bv_omega
        x_call (leads_before (t := t) (h := r 7 + 8#64) (xs := zs) (x := j) (y := x) (ys := ws)
          cover (own := by simpa only [↓readPut, place] using movable) (tree := earlier.tree)
          (order := by simp [order])) with q out changes1 q0
        have total := first.trans (changes_parts changes1 (by simpa using by region))
        have same2 := changes_frozen (p := user p) total (by simpa using by region)
        have mem : j ∈ t.list := by simp [order]
        clear earlier movable place ret same1 first
        replace set := set.since (.changes total (by simpa using used)) fun q mem s inside => by
          rw [List.mem_singleton.mp mem]
          exact (gap s inside).mono low
        obtain ⟨_, all, same, back, s5, s3, sg⟩ := frame
        have fixed := fixed_copy (p := user p) same2 guardFixed
        have still : Copy heap out (r 4 - 32#64) (r 4 - 32#64) 40 :=
          changes_copy total (by simpa using by region)
        have frame : PlaceSaved p fs r m out := ⟨code,
          all.trans (changes_parts total (by simpa using by region)), same.trans same2, by x_fact,
          by x_fact, by x_fact, by x_fact⟩
        have name := set.holds j mem
        have own : Owned (reads p) (writes p) 8 (j, 40) := set.own j mem
        have here : Copy heap out x x 40 := changes_copy total (by simpa using away.mono low)
        have value : readLE out (r 6) 8 = k := by x_fact
        have code' := code .entryPlace
        x_run code' 84
        x_run code' 97
        by_cases less : (key j).toNat < k.toNat
        · obtain ⟨strict, fresh⟩ := cut.fresh set.sorted less
          simp only [ite_eq_left less, ite_eq_right (Nat.not_le.mpr less)]
          refine place_exit host link stack top frame (by x_fact) (by x_fact) (by x_keeps)
            fun q q0 q2 => ?_
          have q0 : q 0 = 0#64 := by x_fact
          have q2 : q 2 = x := by x_fact
          exact .inr ⟨q0, q2 ▸ live, fresh, _, _, order, strict, cut.high,
            .inr (.inl ⟨by rw [q2]; rfl, by rw [q2, ← free]; x_fact⟩)⟩
        · simp only [ite_eq_right less, ite_eq_left (Nat.not_lt.mp less)]
          exact place_exit host link stack top frame (by x_fact) (by x_fact) (by x_keeps)
            fun q q0 q2 => .inl ⟨by x_fact, cut.known (Nat.not_lt.mp less)⟩
    · obtain ⟨zs, rfl⟩ : ∃ zs, xs = zs ++ [x] := by
        obtain ⟨zs, rfl⟩ := List.getLast?_eq_some_iff.mp last
        exact ⟨zs, rfl⟩
      x_run code' 84
      rw [v8, ite_eq_left rfl]
      x_run code' 97
      by_cases less : (key x).toNat < k.toNat
      · obtain ⟨strict, fresh⟩ := cut.fresh set.sorted less
        simp only [ite_eq_left less, ite_eq_right (Nat.not_le.mpr less)]
        refine place_exit host link stack top frame (by x_fact) (by x_fact) (by x_keeps)
          fun q q0 q2 => ?_
        have q0 : q 0 = 0#64 := by x_fact
        have q2 : q 2 = x := by x_fact
        exact .inr ⟨q0, q2 ▸ live, fresh, _, ys, order, strict, cut.high,
          .inr (.inr ⟨by rw [q2]; exact last, by rw [q2]; exact free⟩)⟩
      · simp only [ite_eq_right less, ite_eq_left (Nat.not_lt.mp less)]
        exact place_exit host link stack top frame (by x_fact) (by x_fact) (by x_keeps)
          fun q q0 q2 => .inl ⟨by x_fact, cut.known (Nat.not_lt.mp less)⟩

end BtcLean.Impl.ISA.X86.Chain
