import BtcLean.Impl.ISA.BlockImages.CoreIndexRV64
import BtcLean.Impl.ISA.RV64.Chain.TreeLibrary

/-!
  # The next node of a red-black tree in Core on RV64

  A loop over a `std::set` calls `_Rb_tree_increment` to go from one node to the next one.

  Checked claims:
  * `leads_treeNext`: the function returns the next node in the order of the set. After the last
    node it returns the header.
  * `leads_treeNextMutable`: the same holds for the second overload, with the same instructions.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {m : Memory} {t : Shape} {a b h q x : Word}
  {xs ys : List Word} {r u : Nat → Word} {post : State → Prop} {base : Word}

/-- The first node of a tree that is not empty is its root. -/
theorem Planted.root (tree : Planted m t a q) (some : a ≠ 0#64) : a ∈ t.list := by
  cases t with
  | leaf => exact absurd tree some
  | node red l y r =>
    obtain ⟨rfl, _⟩ := tree
    simp [Shape.list]

/-- The tree at the null address is empty. -/
theorem Planted.none (tree : Planted m t a q) (none : a = 0#64) : t.list = [] := by
  subst none
  rw [tree.empty]
  rfl

/-- The function keeps the registers other than A0, A4 and A5. -/
local notation "calm" => [1, 2, 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

/-- What the rest of the function needs: it can return with the node `z`. -/
private abbrev Ends (p : Permissions) (lib : Library) (m : Memory) (r : Nat → Word)
    (post : State → Prop) (z : Word) : Prop :=
  ∀ v, v 10 = z → Keeps calm v r → Leads p lib ⟨r 1 &&& 18446744073709551614#64, v, m⟩ post

set_option maxRecDepth 65536 in
/-- The loop to the left ends at the first node. -/
private theorem descend (place : base = coreRV64TreeNextBase ∨ base = coreRV64TreeNextMutableBase)
    (code : Loaded p ⟨base, coreRV64TreeNext⟩ m) (tree : Planted m t a q)
    (some : a ≠ 0#64) (shown : ∀ y ∈ t.list, Shown p.readable 8 (y, 32)) (u15 : u 15 = a)
    (kept : Keeps calm u r) (ends : Ends p lib m r post (t.list.headD 0#64)) :
    Leads p lib ⟨base + 4#64, u, m⟩ post := by
  have again := place
  rcases place with rfl | rfl
  all_goals
    induction t generalizing a q u with
    | leaf => exact absurd tree some
    | node red l y r' hl =>
      obtain ⟨rfl, _, _, _, left, _⟩ := tree
      have here := shown a (by simp [Shape.list])
      rv_run code 4
      refine leads_branch (fun none => ?_) fun more => ?_
      · rw [Shape.list, left.none none] at ends
        rv_run code
        refine ends _ ?_ ?_
        · rv_fact
          rfl
        · rv_keeps
      · refine hl left more (fun y mem => shown y (by simp [Shape.list, mem])) (by rv_fact)
          (by rv_keeps) ?_
        have := left.root more
        rw [Shape.list] at ends
        cases eq : l.list with
        | nil => simp [eq] at this
        | cons b bs => simpa [eq] using ends

/-- The right child of the root is in the tree. -/
theorem Planted.right (tree : Planted m t a q) (some : a ≠ 0#64) :
    readLE m (a + 24#64) 8 = 0#64 ∨ readLE m (a + 24#64) 8 ∈ t.list := by
  cases t with
  | leaf => exact absurd tree some
  | node red l y r =>
    obtain ⟨rfl, _, _, _, _, right⟩ := tree
    by_cases none : readLE m (a + 24#64) 8 = 0#64
    · exact .inl none
    · exact .inr (by simp [Shape.list, right.root none])

/-- The three places of a node in a tree. -/
theorem Shape.places {l r : List Word} (split : l ++ a :: r = xs ++ x :: ys) :
    x = a ∧ ys = r ∨ (∃ zs, r = zs ++ x :: ys) ∨ ∃ zs, l = xs ++ x :: zs ∧ ys = zs ++ a :: r := by
  rcases List.append_eq_append_iff.mp split with ⟨zs, _, eq⟩ | ⟨zs, rfl, eq⟩
  · cases zs with
    | nil =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj eq
      exact .inl ⟨rfl, rfl⟩
    | cons z zs => exact .inr (.inl ⟨zs, (List.cons.inj eq).2⟩)
  · cases zs with
    | nil =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj eq
      exact .inl ⟨rfl, rfl⟩
    | cons z zs =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj eq
      exact .inr (.inr ⟨zs, rfl, rfl⟩)

set_option maxRecDepth 65536 in
/-- The function finds the next node in a part of the tree, or it leaves the part upwards. It
looks at the parent at offset 14 for the first time and at offset 24 after that. -/
private theorem walk (place : base = coreRV64TreeNextBase ∨ base = coreRV64TreeNextMutableBase)
    (code : Loaded p ⟨base, coreRV64TreeNext⟩ m) (tree : Planted m t a q)
    (split : t.list = xs ++ x :: ys) (nodup : t.list.Nodup)
    (shown : ∀ y ∈ t.list, Shown p.readable 8 (y, 32)) (u10 : u 10 = x) (kept : Keeps calm u r)
    (inside : ys ≠ [] → Ends p lib m r post (ys.headD 0#64))
    (up : ys = [] → ∀ e v, e = 14#64 ∧ x = a ∨ e = 24#64 ∧ x ≠ a → v 10 = a → v 15 = q →
      Keeps calm v r → Leads p lib ⟨base + e, v, m⟩ post) :
    Leads p lib ⟨base, u, m⟩ post := by
  have again := place
  rcases place with rfl | rfl
  all_goals
    induction t generalizing a q xs ys with
    | leaf => simp [Shape.list] at split
    | node red l y r' hl hr =>
      obtain ⟨rfl, some, _, parent, left, right⟩ := tree
      have here := shown a (by simp [Shape.list])
      have shownLeft (y : Word) (mem : y ∈ l.list) := shown y (by simp [Shape.list, mem])
      have shownRight (y : Word) (mem : y ∈ r'.list) := shown y (by simp [Shape.list, mem])
      rw [Shape.list, List.nodup_append, List.nodup_cons] at nodup
      obtain ⟨nodupLeft, ⟨outRight, nodupRight⟩, disjoint⟩ := nodup
      rcases Shape.places split with ⟨rfl, rfl⟩ | ⟨zs, eq⟩ | ⟨zs, eq, rfl⟩
      · rv_run code 4 14
        refine leads_branch (fun none => ?_) fun more => ?_
        · rv_run code 14
          refine up (right.none none) 14#64 _ (.inl ⟨rfl, rfl⟩) ?_ ?_ ?_
          · rv_fact
          · rv_fact
          · rv_keeps
        · exact descend again code right more shownRight (by rv_fact) (by rv_keeps)
            (inside (List.ne_nil_of_mem (right.root more)))
      · refine hr right eq nodupRight shownRight inside fun last e v at_ v10 v15 kept => ?_
        have ne : x ≠ a := by
          rintro rfl
          exact outRight (by simp [eq])
        rcases at_ with ⟨rfl, _⟩ | ⟨rfl, _⟩
        all_goals
          rv_run code 24
          try rv_run code 24
          refine up last 24#64 _ (.inr ⟨rfl, ne⟩) ?_ ?_ ?_
          · rv_fact
          · rv_fact
          · rv_keeps
      · have some' : readLE m (a + 16#64) 8 ≠ 0#64 := fun none => by simp [left.none none] at eq
        have root := left.root some'
        have here' := shownLeft _ root
        have off : readLE m (a + 16#64) 8 ≠ readLE m (a + 24#64) 8 := fun same => by
          by_cases none : readLE m (a + 24#64) 8 = 0#64
          · exact some' (same.trans none)
          · exact disjoint _ root _ (.tail _ (right.root none)) same
        have off' : a ≠ readLE m (readLE m (a + 16#64) 8 + 24#64) 8 := fun same => by
          rcases left.right some' with none | mem
          · exact some (same.trans none)
          · exact disjoint _ mem _ (.head _) same.symm
        have next : Ends p lib m r post ((zs ++ a :: r'.list).headD 0#64) := inside (by simp)
        refine hl left eq nodupLeft shownLeft (fun more => ?_) fun last e v at_ v10 v15 kept => ?_
        · cases zs with
          | nil => exact absurd rfl more
          | cons z zs => exact next
        · subst last
          rcases at_ with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · rv_run code 36
            rw [ite_eq_right off]
            rv_run code
            refine next _ ?_ ?_
            · rv_fact
              rfl
            · rv_keeps
          · rv_run code 36
            rw [ite_eq_right (Ne.symm off)]
            rv_run code 36
            rw [ite_eq_right off']
            rv_run code
            refine next _ ?_ ?_
            · rv_fact
              rfl
            · rv_keeps

set_option maxRecDepth 65536 in
/-- The claim for each place of the code. The library has the code twice. -/
private theorem next_at (place : base = coreRV64TreeNextBase ∨ base = coreRV64TreeNextMutableBase)
    (code : Loaded p ⟨base, coreRV64TreeNext⟩ m) (tree : SetHeader m h t)
    (nodup : (h :: t.list).Nodup) (shown : ∀ y ∈ h :: t.list, Shown p.readable 8 (y, 32))
    (live : h ≠ 0#64) (split : t.list = xs ++ x :: ys) (link : (r 1).toNat % 2 = 0)
    (r10 : r 10 = x) :
    Leads p lib ⟨base, r, m⟩
      (Returned ⟨base, r, m⟩ [] fun q _ => q 10 = ys.headD h) := by
  have again := place
  rcases place with rfl | rfl
  all_goals
    obtain ⟨_, planted, _, final, _, _⟩ := tree
    obtain ⟨out, nodup⟩ := List.nodup_cons.mp nodup
    have ends (start z : Word) (same : z = ys.headD h) : Ends p lib m r
        (Returned ⟨start, r, m⟩ [] fun q _ => q 10 = ys.headD h) z :=
      fun v v10 kept => leads_back link rfl (by rv_fact) (by rv_keeps) .refl (v10.trans same)
    have some : readLE m (h + 8#64) 8 ≠ 0#64 := fun none => by simp [planted.none none] at split
    have root := planted.root some
    have here := shown h (.head _)
    have here' := shown _ (.tail _ root)
    refine walk again code planted split nodup (fun y mem => shown y (.tail _ mem)) r10
      (fun _ _ => rfl) (fun more => ends _ _ ?_) fun last e v at_ v10 v15 kept => ?_
    · cases ys with
      | nil => exact absurd rfl more
      | cons z zs => rfl
    · subst last
      have last : readLE m (h + 24#64) 8 = x := by rw [final, split]; simp
      clear final
      have off : readLE m (readLE m (h + 8#64) 8 + 24#64) 8 ≠ h := fun same => by
        rcases planted.right some with none | mem
        · exact live (same.symm.trans none)
        · exact out (same ▸ mem)
      have next (start : Word) := ends start h rfl
      rcases at_ with ⟨rfl, eq⟩ | ⟨rfl, ne⟩
      · rv_run code 24 36
        rw [ite_eq_left eq.symm]
        rv_run code 24 36
        rv_run code 36
        rw [ite_eq_right off]
        rv_run code 36
        rw [ite_eq_left eq.symm]
        rv_run code
        exact next _ _ (by rv_fact) (by rv_keeps)
      · rv_run code 24 36
        rw [ite_eq_right ne]
        rv_run code
        rw [ite_eq_right (Ne.symm off)]
        rv_run code
        exact next _ _ (by rv_fact) (by rv_keeps)

/-- `_Rb_tree_increment` returns the node behind A0 in the set with the header `h`. After the
last node it returns the header. -/
theorem leads_treeNext (code : Linked p CoreIndexRV64.image m) (tree : SetHeader m h t)
    (nodup : (h :: t.list).Nodup) (shown : ∀ y ∈ h :: t.list, Shown p.readable 8 (y, 32))
    (live : h ≠ 0#64) (split : t.list = xs ++ x :: ys) (link : (r 1).toNat % 2 = 0)
    (r10 : r 10 = x) :
    Leads p lib ⟨coreRV64TreeNextBase, r, m⟩
      (Returned ⟨coreRV64TreeNextBase, r, m⟩ [] fun q _ => q 10 = ys.headD h) :=
  next_at (.inl rfl) (code .treeNext) tree nodup shown live split link r10

/-- The overload of `_Rb_tree_increment` for a node that the caller may change does the same. -/
theorem leads_treeNextMutable (code : Linked p CoreIndexRV64.image m) (tree : SetHeader m h t)
    (nodup : (h :: t.list).Nodup) (shown : ∀ y ∈ h :: t.list, Shown p.readable 8 (y, 32))
    (live : h ≠ 0#64) (split : t.list = xs ++ x :: ys) (link : (r 1).toNat % 2 = 0)
    (r10 : r 10 = x) :
    Leads p lib ⟨coreRV64TreeNextMutableBase, r, m⟩
      (Returned ⟨coreRV64TreeNextMutableBase, r, m⟩ [] fun q _ => q 10 = ys.headD h) :=
  next_at (.inr rfl) (code .treeNextMutable) tree nodup shown live split link r10

end BtcLean.Impl.ISA.RV64.Chain
