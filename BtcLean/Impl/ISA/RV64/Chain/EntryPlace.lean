import BtcLean.Impl.ISA.BlockImages.CoreIndexRV64
import BtcLean.Impl.ISA.RV64.Chain.EntrySet.Cut
import BtcLean.Impl.ISA.RV64.Chain.EntrySet.PointersAt
import BtcLean.Impl.ISA.RV64.Chain.Reached

/-!
  # The place of a new index entry in a set in Core on RV64

  Checked claims:
  * `leads_entryPlace`: `_M_get_insert_unique_pos` tells whether the set has the address.
    If not, it returns a node with a free place for the new one.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {ok : Word → Prop} {H : Heap ok} {h cell k x q : Word}
  {t s : Shape} {key : Word → Word} {m heap : Memory} {r u w : Nat → Word} {xs ys : List Word}

/-- The place of the address `k` in the set. The node `y` has a free place, or it is the
header of an empty set. -/
def Place (t : Shape) (h : Word) (key : Word → Word) (k y : Word) (xs ys : List Word)
    (m : Memory) : Prop :=
  t.list = xs ++ ys ∧ (∀ x ∈ xs, (key x).toNat < k.toNat) ∧ (∀ x ∈ ys, k.toNat < (key x).toNat) ∧
    (t = .leaf ∧ y = h ∨ ys.head? = some y ∧ readLE m (y + 16#64) 8 = 0#64 ∨
      xs.getLast? = some y ∧ readLE m (y + 24#64) 8 = 0#64)

/-- The end of the walk. A1 is a node with a free place, A2 tells whether the place is the
left one. -/
private def Walked (t : Shape) (key : Word → Word) (k : Word) (u : Nat → Word) (heap : Memory)
    (v : Nat → Word) (fin : Memory) : Prop :=
  heap = fin ∧ Keeps [1, 2, 3, 4, 9, 10, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] v u ∧ v 13 = k ∧
    ∃ x ∈ t.list, v 8 = x ∧ v 11 = x ∧ v 14 = key x ∧ ∃ xs ys, Cut t key k xs [] ys ∧
      (v 12 = 1#64 ∧ ys.head? = some x ∧ readLE heap (x + 16#64) 8 = 0#64 ∨
        v 12 = 0#64 ∧ xs.getLast? = some x ∧ readLE heap (x + 24#64) 8 = 0#64)

set_option maxRecDepth 65536 in
/-- The walk from a node. Its address is in A5, or in S0 at the first node. -/
private theorem place_walk (code : Linked p CoreIndexRV64.image heap)
    (set : PointersAt p H h t key heap) (cut : Cut t key k xs s.list ys)
    (tree : Planted heap s x q) (some : x ≠ 0#64) (u13 : u 13 = k)
    (kept : Keeps [1, 2, 3, 4, 9, 10, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] u w) :
    (u 15 = x → Leads p lib ⟨coreRV64EntryPlaceBase + 46#64, u, heap⟩
      (Reached (coreRV64EntryPlaceBase + 62#64) (Walked t key k w heap))) ∧
    (u 8 = x → Leads p lib ⟨coreRV64EntryPlaceBase + 34#64, u, heap⟩
      (Reached (coreRV64EntryPlaceBase + 62#64) (Walked t key k w heap))) := by
  induction s generalizing u x q xs ys with
  | leaf => exact absurd tree some
  | node red l a s left right =>
    obtain ⟨rfl, _, _, _, one, two⟩ := tree
    have mem : x ∈ t.list := by simp [cut.order, Shape.list]
    have code' := code .entryPlace
    have own := set.own x mem
    have name := set.holds x mem
    have goLeft {v : Nat → Word} (v8 : v 8 = x) (v13 : v 13 = k) (v14 : v 14 = key x)
        (kept : Keeps [1, 2, 3, 4, 9, 10, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] v w)
        (less : k.toNat < (key x).toNat) : Leads p lib ⟨coreRV64EntryPlaceBase + 40#64, v, heap⟩
        (Reached (coreRV64EntryPlaceBase + 62#64) (Walked t key k w heap)) := by
      have next := cut.left set.sorted less
      rv_run code' 46 60
      refine leads_branch (fun zero => ?_) fun child => ?_
      · rv_run code' 62
        rw [zero] at one
        rw [one.empty] at next
        exact reached ⟨rfl, by rv_keeps, by rv_fact, x, mem, by rv_fact, by rv_fact, by rv_fact,
          xs, _, next, .inl ⟨by rv_fact, rfl, zero⟩⟩
      · exact (left next one child (by rv_fact) (by rv_keeps)).1 (by rv_fact)
    have goRight {v : Nat → Word} (v8 : v 8 = x) (v13 : v 13 = k) (v14 : v 14 = key x)
        (kept : Keeps [1, 2, 3, 4, 9, 10, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] v w)
        (more : (key x).toNat ≤ k.toNat) : Leads p lib ⟨coreRV64EntryPlaceBase + 54#64, v, heap⟩
        (Reached (coreRV64EntryPlaceBase + 62#64) (Walked t key k w heap)) := by
      have next := cut.right set.sorted more
      rv_run code' 46 62
      refine leads_branch (fun zero => ?_) fun child => ?_
      · rv_run code' 62
        rw [zero] at two
        rw [two.empty] at next
        exact reached ⟨rfl, by rv_keeps, by rv_fact, x, mem, by rv_fact, by rv_fact, by rv_fact,
          _, ys, next, .inr ⟨by rv_fact, by simp, zero⟩⟩
      · exact (right next two child (by rv_fact) (by rv_keeps)).1 (by rv_fact)
    constructor
    · intro u15
      rv_run code' 40 54
      refine leads_branch (fun less => ?_) fun more => ?_
      · exact goLeft (by rv_fact) (by rv_fact) (by rv_fact) (by rv_keeps) less
      · exact goRight (by rv_fact) (by rv_fact) (by rv_fact) (by rv_keeps) (Nat.not_lt.mp more)
    · intro u8
      rv_run code' 40 54
      refine leads_branch (fun more => ?_) fun less => ?_
      · exact goRight (by rv_fact) (by rv_fact) (by rv_fact) (by rv_keeps) more
      · exact goLeft (by rv_fact) (by rv_fact) (by rv_fact) (by rv_keeps) (Nat.not_le.mp less)

/-- The saved registers, and the memory that has changed. -/
private def PlaceSaved (p : Permissions) (lib : Library) (cell : Word) (r : Nat → Word)
    (m heap : Memory) : Prop :=
  Host p lib cell heap ∧ Linked p CoreIndexRV64.image heap ∧
    Changes [(r 2 - 4160#64, 4160)] m heap ∧ Frozen p m heap ∧
    readLE heap (r 2 - 8#64) 8 = r 1 ∧ readLE heap (r 2 - 16#64) 8 = r 8 ∧
    readLE heap (r 2 - 24#64) 8 = r 9 ∧ readLE heap (r 2 - 32#64) 8 = r 18 ∧
    readLE heap (r 2 - 40#64) 8 = readLE heap cell 8

set_option maxRecDepth 65536 in
/-- The return of the function. -/
private theorem place_exit {out : (Nat → Word) → Memory → Prop} (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4160#64, 4160))
    (saved : PlaceSaved p lib cell r m heap) (u2 : u 2 = r 2 - 64#64) (u18 : u 18 = cell)
    (kept : Keeps [3, 4, 19, 20, 21, 22, 23, 24, 25, 26, 27] u r)
    (result : ∀ q, q 10 = u 8 → q 11 = u 11 → out q heap) :
    Leads p lib ⟨coreRV64EntryPlaceBase + 70#64, u, heap⟩
      (Returned ⟨coreRV64EntryPlaceBase, r, m⟩ [(r 2 - 4160#64, 4160)] out) := by
  obtain ⟨host, code, changes, same, s1, s8, s9, s18, sg⟩ := saved
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
  have code' := code .entryPlace
  rv_run code'
  rv_run code'
  rv_return
  exact result _ (by rv_fact) (by rv_fact)

set_option maxRecDepth 65536 in
/-- `_M_get_insert_unique_pos` searches the address at A1 in the set A0. A1 is zero if the set
has it. Otherwise A1 is the place for the new node. -/
theorem leads_entryPlace (host : Host p lib cell m) (code : Linked p CoreIndexRV64.image m)
    (cover : lib.Covers (treeLibrary p)) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4160#64, 4160))
    (stackTaken : H.Owned m (r 2 - 4160#64) 4160) (set : PointersAt p H (r 10 + 8#64) t key m)
    (gap : ∀ q ∈ setParts (r 10 + 8#64) t.list, Apart (r 2 - 4160#64, 4160) q)
    (shown : Shown p.readable 8 (r 11, 8)) (away : Apart (r 2 - 4160#64, 4160) (r 11, 8))
    (value : readLE m (r 11) 8 = k) :
    Leads p lib ⟨coreRV64EntryPlaceBase, r, m⟩
      (Returned ⟨coreRV64EntryPlaceBase, r, m⟩ [(r 2 - 4160#64, 4160)] fun q heap =>
        q 11 = 0#64 ∧ k ∈ t.list.map key ∨ q 10 = 0#64 ∧ q 11 ≠ 0#64 ∧ k ∉ t.list.map key ∧
          ∃ xs ys, Place t (r 10 + 8#64) key k (q 11) xs ys heap) := by
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
  have code' := code .entryPlace
  have object := set.object
  have off := gap (r 10 + 8#64, 40) (.head _)
  have front : readLE m (r 10 + 24#64) 8 = t.list.headD (r 10 + 8#64) := by
    have := set.tree.first
    rwa [BitVec.add_assoc] at this
  rv_run code'
  refine leads_pause (known := fun heap => Changes [(r 2 - 64#64, 64)] m heap ∧
    readLE heap (r 2 - 8#64) 8 = r 1 ∧ readLE heap (r 2 - 16#64) 8 = r 8 ∧
    readLE heap (r 2 - 24#64) 8 = r 9 ∧ readLE heap (r 2 - 32#64) 8 = r 18 ∧
    readLE heap (r 2 - 40#64) 8 = readLE m cell 8 ∧ Host p lib cell heap ∧
    Linked p CoreIndexRV64.image heap)
    ⟨by region, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, host, code⟩ ?_
  rintro heap ⟨changes, s1, s8, s9, s18, sg, host, code⟩
  have same : Frozen p m heap := changes_frozen changes (by simpa using by region)
  have part : Part (r 2 - 64#64, 64) (r 2 - 4160#64, 4160) := by region
  have fixed := fixed_copy same guardFixed
  have saved : PlaceSaved p lib cell r m heap := ⟨host, code,
    changes_parts changes (by simpa using part), same, s1, s8, s9, s18, by rv_fact⟩
  have step : Since H [] [(r 2 - 64#64, 64)] 0 m heap :=
    .changes changes (by simpa using used_part stackTaken part)
  have root : readLE heap (r 10 + 16#64) 8 = readLE m (r 10 + 16#64) 8 := by rv_fact
  have value' : readLE heap (r 11) 8 = k := by rv_fact
  have object := set.object
  replace set := set.since step fun q mem s inside => by
    rw [List.mem_singleton.mp mem]
    exact (gap s inside).mono part
  have tree := set.tree.tree
  rw [BitVec.add_assoc, show 8#64 + 8#64 = 16#64 from rfl, root] at tree
  have code' := code .entryPlace
  refine leads_branch (fun none => ?_) fun some => ?_
  · rw [none] at tree
    obtain rfl := tree.empty
    rw [Shape.list, List.headD_nil] at front
    have live := host.live (a := r 10 + 8#64) (by region)
    rv_run code' 70
    rv_run code' 70
    refine place_exit link stack saved (by rv_fact) (by rv_fact) (by rv_keeps) fun q q10 q11 => ?_
    have q10 : q 10 = 0#64 := by rv_fact
    have q11 : q 11 = r 10 + 8#64 := by rv_fact
    exact .inr ⟨q10, q11 ▸ live, List.not_mem_nil, [], [], rfl, by simp, by simp, .inl ⟨rfl, q11⟩⟩
  · rv_run code' 34
    refine ((place_walk (k := k) code set (xs := []) (ys := []) ⟨by simp, by simp, by simp⟩ tree
      some (by rv_fact) (fun _ _ => rfl)).2 (by rv_fact)).bind fun ⟨_, v, _⟩ ⟨at_, walked⟩ => ?_
    obtain rfl := at_
    obtain ⟨rfl, now, v13, x, mem, v8, v11, v14, xs, ys, cut, place⟩ := walked
    dsimp only at now v13 v8 v11 v14 place
    have v2 : v 2 = r 2 - 64#64 := by rv_fact
    have v9 : v 9 = r 11 := by rv_fact
    have v10 : v 10 = r 10 := by rv_fact
    have v18 : v 18 = cell := by rv_fact
    have kept : Keeps [3, 4, 19, 20, 21, 22, 23, 24, 25, 26, 27] v r := by rv_keeps
    clear now
    have order : t.list = xs ++ ys := by simpa using cut.order
    have own := set.own x mem
    have away := gap (x, 40) (by simp [setParts, mem])
    have live := set.tree.tree.nonzero x mem
    have front : readLE heap (r 10 + 24#64) 8 = t.list.headD (r 10 + 8#64) := by
      have := set.tree.first
      rwa [BitVec.add_assoc] at this
    rcases place with ⟨v12, first, free⟩ | ⟨v12, last, free⟩
    · obtain ⟨ws, rfl⟩ : ∃ ws, ys = x :: ws := by
        cases ys with
        | nil => simp at first
        | cons z ws => exact ⟨ws, by simpa using first⟩
      have object := set.object
      rv_run code' 106
      rcases List.eq_nil_or_concat xs with rfl | ⟨zs, j, rfl⟩
      · have front : readLE heap (r 10 + 24#64) 8 = x := by rw [front, order]; rfl
        rv_run code' 106
        refine leads_branch (fun _ => ?_) fun no => ?_
        swap
        · exact absurd (by simp [order]) no
        rv_run code' 70
        refine place_exit link stack saved (by rv_fact) (by rv_fact) (by rv_keeps)
          fun q q10 q11 => ?_
        have q10 : q 10 = 0#64 := by rv_fact
        have q11 : q 11 = x := by rv_fact
        exact .inr ⟨q10, q11 ▸ live, cut.first, [], _, order, by simp, cut.high,
          .inr (.inl ⟨by rw [q11]; rfl, by rw [q11]; exact free⟩)⟩
      · rw [List.concat_eq_append] at cut order
        have differs : t.list.headD (r 10 + 8#64) ≠ x := fun same => by
          rw [order] at same
          have apart := (List.pairwise_cons.mp set.apart).2
          rw [order, List.map_append, List.pairwise_append] at apart
          obtain ⟨z, zs', front⟩ := List.exists_cons_of_ne_nil (List.append_ne_nil_of_right_ne_nil
            zs (List.cons_ne_nil j []))
          rw [front] at same apart
          obtain rfl : z = x := by simpa using same
          exact apart_ne (apart.2.2 (z, 40) (by simp) (z, 40) (by simp)) (by decide) (by decide) rfl
        rv_run code' 106
        refine leads_branch (fun same => absurd same differs) fun _ => ?_
        have low : Part (r 2 - 64#64 - 4096#64, 4096) (r 2 - 4160#64, 4160) := by region
        have movable (w : Nat → Word) (w2 : w 2 = r 2 - 64#64) :
            Movable p (w 2 - 4096#64, 4096) ((r 10 + 8#64) :: t.list) := by
          rw [w2]
          exact set.movable fun q mem => (gap q mem).mono low
        rv_run code'
        rv_call (leads_before (t := t) (h := r 10 + 8#64) (xs := zs) (x := j) (y := x) (ys := ws)
          cover (own := movable _ ?_) (tree := set.tree) (order := by simp [order]))
          with q out changes1 q10
        have mem : j ∈ t.list := by simp [order]
        have last : Since H [] _ 0 heap out := .changes changes1
          (by simpa using step.owned (used_part stackTaken low))
        replace set := set.since last fun q mem s inside => by
          rw [List.mem_singleton.mp mem]
          exact (gap s inside).mono low
        obtain ⟨_, _, all, same, s1, s8, s9, s18, sg⟩ := saved
        have same1 : Frozen p heap out := changes_frozen changes1 (by simpa using by region)
        have fixed := fixed_copy same1 host.guardFixed
        have saved : PlaceSaved p lib cell r m out := ⟨host, code,
          all.trans (changes_parts changes1 (by simpa using low)), same.trans same1, by rv_fact,
          by rv_fact, by rv_fact, by rv_fact, by rv_fact⟩
        have name := set.holds j mem
        have own := set.own j mem
        have here : Copy heap out x x 40 := changes_copy changes1 (by simpa using away.mono low)
        have value : readLE out (r 11) 8 = k := by rv_fact
        rv_run code' 70
        refine leads_branch (fun more => ?_) fun less => ?_
        · rv_run code' 70
          exact place_exit link stack saved (by rv_fact) (by rv_fact) (by rv_keeps)
            fun q q10 q11 => .inl ⟨by rv_fact, cut.known more⟩
        · obtain ⟨strict, fresh⟩ := cut.fresh set.sorted (Nat.not_le.mp less)
          rv_run code' 70
          refine place_exit link stack saved (by rv_fact) (by rv_fact) (by rv_keeps)
            fun q q10 q11 => ?_
          have q10 : q 10 = 0#64 := by rv_fact
          have q11 : q 11 = x := by rv_fact
          exact .inr ⟨q10, q11 ▸ live, fresh, _, _, order, strict, cut.high,
            .inr (.inl ⟨by rw [q11]; rfl, by rw [q11, ← free]; rv_fact⟩)⟩
    · obtain ⟨zs, rfl⟩ : ∃ zs, xs = zs ++ [x] := by
        obtain ⟨zs, rfl⟩ := List.getLast?_eq_some_iff.mp last
        exact ⟨zs, rfl⟩
      rv_run code' 70
      rv_run code' 70
      refine leads_branch (fun less => ?_) fun more => ?_
      · obtain ⟨strict, fresh⟩ := cut.fresh set.sorted less
        rv_run code' 70
        refine place_exit link stack saved (by rv_fact) (by rv_fact) (by rv_keeps)
          fun q q10 q11 => ?_
        have q10 : q 10 = 0#64 := by rv_fact
        have q11 : q 11 = x := by rv_fact
        exact .inr ⟨q10, q11 ▸ live, fresh, _, ys, order, strict, cut.high,
          .inr (.inr ⟨by rw [q11]; exact last, by rw [q11]; exact free⟩)⟩
      · rv_run code' 70
        refine place_exit link stack saved (by rv_fact) (by rv_fact) (by rv_keeps)
          fun q q10 q11 => .inl ⟨by rv_fact, cut.known (Nat.not_lt.mp more)⟩

end BtcLean.Impl.ISA.RV64.Chain
