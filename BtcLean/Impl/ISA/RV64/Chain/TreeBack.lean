import BtcLean.Impl.ISA.BlockImages.CoreTreeRV64
import BtcLean.Impl.ISA.RV64.Chain.TreeNext

/-!
  # The node before a node of a red-black tree in Core on RV64

  The program uses `_Rb_tree_decrement` to go back in a `std::set`. The binary has the function
  twice, for pointers to constant nodes and for other pointers. The copies differ only in the use
  of two registers.

  Checked claims:
  * `leads_treeBack`: the function returns the node before the given one in the order of the
    set. From the header it goes to the last node.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {m : Memory} {t : Shape} {a h q x y : Word}
  {xs ys : List Word} {r u : Nat → Word} {post : State → Prop} {c : Bool}

/-- The copy of the function, for constant nodes or for others. -/
def backImage : Bool → CoreTreeRV64
  | true => .treeBackConst
  | false => .treeBack

/-- The address of the copy. -/
def backBase : Bool → Word
  | true => coreRV64TreeBackConstBase
  | false => coreRV64TreeBackBase

/-- The register for the last child on the way up. The copies differ here. -/
private def backReg : Bool → Nat
  | true => 14
  | false => 15

/-- The function keeps the registers other than A0, A4 and A5. -/
local notation "calm" => [1, 2, 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

/-- What the rest of the function needs: it can return with the node `z`. -/
private abbrev Ends (p : Permissions) (lib : Library) (m : Memory) (r : Nat → Word)
    (post : State → Prop) (z : Word) : Prop :=
  ∀ v, v 10 = z → Keeps calm v r → Leads p lib ⟨r 1 &&& 18446744073709551614#64, v, m⟩ post

/-- The last node of a tree is the last one of its right part. -/
private theorem last_node {l r : List Word} (last : r.getLast? = some x) :
    (l ++ a :: r).getLast? = some x := by
  rw [List.getLast?_append, List.getLast?_cons, last]
  rfl

set_option maxRecDepth 65536 in
/-- The loop to the right ends at the last node. -/
private theorem descend (code : Linked p CoreTreeRV64.image m) (tree : Planted m t a q)
    (real : a ≠ 0#64) (shown : ∀ y ∈ t.list, Shown p.readable 8 (y, 32)) (u15 : u 15 = a)
    (kept : Keeps calm u r) (ends : ∀ z, t.list.getLast? = some z → Ends p lib m r post z) :
    Leads p lib ⟨backBase c + 18#64, u, m⟩ post := by
  have code' := code (backImage c)
  cases c
  all_goals
    dsimp only [backBase, backImage] at code' ⊢
    induction t generalizing a q u with
    | leaf => exact absurd tree real
    | node red l y r' _ hr =>
      obtain ⟨rfl, _, _, _, _, right⟩ := tree
      have here := shown a (by simp [Shape.list])
      rv_run code' 18
      refine leads_branch (fun none => ?_) fun more => ?_
      · rw [Shape.list, right.none none] at ends
        rv_run code'
        exact ends a (by simp) _ (by rv_fact) (by rv_keeps)
      · exact hr right more (fun y mem => shown y (by simp [Shape.list, mem])) (by rv_fact)
          (by rv_keeps) fun z last => ends z (last_node last)

/-- The parent of a node is in the tree, or it is the node above the tree. -/
private theorem Planted.parent (tree : Planted m t a q) :
    ∀ y ∈ t.list, readLE m (y + 8#64) 8 ∈ q :: t.list := by
  induction t generalizing a q with
  | leaf => simp [Shape.list]
  | node red l z r hl hr =>
    obtain ⟨rfl, _, _, parent, left, right⟩ := tree
    intro y mem
    simp only [Shape.list, List.mem_append, List.mem_cons] at mem ⊢
    rcases mem with mem | rfl | mem
    · have := hl left y mem
      rw [List.mem_cons] at this
      tauto
    · exact .inl parent
    · have := hr right y mem
      rw [List.mem_cons] at this
      tauto

/-- The parent of the root is the node above the tree. -/
private theorem Planted.top (tree : Planted m t a q) (real : a ≠ 0#64) :
    readLE m (a + 8#64) 8 = q := by
  cases t with
  | leaf => exact absurd tree real
  | node red l z r =>
    obtain ⟨rfl, _, _, parent, _, _⟩ := tree
    exact parent

/-- The number in a black root is not zero. -/
private theorem Planted.dark (tree : Planted m t a q) (real : a ≠ 0#64)
    (black : t.isRed = false) : readLE m a 4 = 1#64 := by
  cases t with
  | leaf => exact absurd tree real
  | node red l z r =>
    obtain ⟨rfl, _, color, _, _, _⟩ := tree
    rw [color, show red = false from black]
    rfl

/-- A node below the root is not two steps above itself. -/
private theorem Planted.above (tree : Planted m t a q) (nodup : (q :: t.list).Nodup) :
    ∀ y ∈ t.list, y ≠ a → readLE m (readLE m (y + 8#64) 8 + 8#64) 8 ≠ y := by
  induction t generalizing a q with
  | leaf => simp [Shape.list]
  | node red l z r hl hr =>
    obtain ⟨rfl, _, _, parent, left, right⟩ := tree
    simp only [Shape.list, List.nodup_cons, List.nodup_append, List.mem_append, List.mem_cons,
      not_or] at nodup
    obtain ⟨⟨outLeft, _, outRight⟩, nodupLeft, ⟨apartRight, nodupRight⟩, disjoint⟩ := nodup
    have side {s : Shape} {b : Word} (part : Planted m s b a) (out : a ∉ s.list)
        (nodup : s.list.Nodup) (far : q ∉ s.list) (step : (a :: s.list).Nodup →
          ∀ y ∈ s.list, y ≠ b → readLE m (readLE m (y + 8#64) 8 + 8#64) 8 ≠ y) (y : Word)
        (mem : y ∈ s.list) : readLE m (readLE m (y + 8#64) 8 + 8#64) 8 ≠ y := by
      by_cases top : y = b
      · subst top
        cases s with
        | leaf => simp [Shape.list] at mem
        | node _ _ _ _ =>
          obtain ⟨rfl, _, _, up, _, _⟩ := part
          rw [up, parent]
          exact fun same => far (same ▸ mem)
      · exact step (List.nodup_cons.mpr ⟨out, nodup⟩) y mem top
    intro y mem ne
    simp only [Shape.list, List.mem_append, List.mem_cons] at mem
    rcases mem with mem | rfl | mem
    · exact side left (fun inside => disjoint _ inside _ (.inl rfl) rfl) nodupLeft outLeft
        (hl left) y mem
    · exact absurd rfl ne
    · exact side right apartRight nodupRight outRight (hr right) y mem

/-- The three places of a node in a tree. -/
private theorem places {l r : List Word} (split : l ++ a :: r = xs ++ y :: ys) :
    y = a ∧ xs = l ∨ (∃ zs, r = zs ++ y :: ys ∧ xs = l ++ a :: zs) ∨
      ∃ zs, l = xs ++ y :: zs := by
  rcases List.append_eq_append_iff.mp split with ⟨zs, rfl, eq⟩ | ⟨zs, rfl, eq⟩
  · cases zs with
    | nil =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj eq
      exact .inl ⟨rfl, by simp⟩
    | cons z zs =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj eq
      exact .inr (.inl ⟨zs, rfl, rfl⟩)
  · cases zs with
    | nil =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj eq
      exact .inl ⟨rfl, by simp⟩
    | cons z zs =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj eq
      exact .inr (.inr ⟨zs, rfl⟩)

set_option maxRecDepth 65536 in
/-- The function finds the node before `y` in a part of the tree, or it leaves the part upwards.
It looks at the left child of the parent at offset 28 for the first time and at offset 38 after
that. -/
private theorem walk (code : Linked p CoreTreeRV64.image m) (tree : Planted m t a q)
    (split : t.list = xs ++ y :: ys) (nodup : t.list.Nodup)
    (shown : ∀ y ∈ t.list, Shown p.readable 8 (y, 32)) (u14 : u 14 = y) (kept : Keeps calm u r)
    (inside : ∀ z, xs.getLast? = some z → Ends p lib m r post z)
    (up : xs = [] → ∀ e v, e = 28#64 ∧ v 14 = a ∨ e = 38#64 ∧ v (backReg c) = a → v 10 = q →
      Keeps calm v r → Leads p lib ⟨backBase c + e, v, m⟩ post) :
    Leads p lib ⟨backBase c + 14#64, u, m⟩ post := by
  have code' := code (backImage c)
  cases c
  all_goals
    dsimp only [backBase, backImage] at code' ⊢
    induction t generalizing a q xs ys with
    | leaf => simp [Shape.list] at split
    | node red l b r' hl hr =>
      obtain ⟨rfl, real, _, parent, left, right⟩ := tree
      have here := shown a (by simp [Shape.list])
      have shownLeft (y : Word) (mem : y ∈ l.list) := shown y (by simp [Shape.list, mem])
      have shownRight (y : Word) (mem : y ∈ r'.list) := shown y (by simp [Shape.list, mem])
      rw [Shape.list, List.nodup_append, List.nodup_cons] at nodup
      obtain ⟨nodupLeft, ⟨outRight, nodupRight⟩, disjoint⟩ := nodup
      rcases places split with ⟨rfl, rfl⟩ | ⟨zs, eq, rfl⟩ | ⟨zs, eq⟩
      · rv_run code' 18 28
        refine leads_branch (fun none => ?_) fun more => ?_
        · rv_run code' 28
          refine up (left.none none) 28#64 _ (.inl ⟨rfl, ?_⟩) ?_ ?_
          · rv_fact
          · rv_fact
          · rv_keeps
        · have rest := fun c v v15 kept => descend (c := c) (u := v) code left more shownLeft
            v15 kept inside
          first
          | exact rest false _ (by rv_fact) (by rv_keeps)
          | exact rest true _ (by rv_fact) (by rv_keeps)
      · refine hr right eq nodupRight shownRight (fun z last => inside z (last_node last))
          fun first e v at_ v10 kept => ?_
        subst first
        have next := inside a (by simp)
        have off : readLE m (a + 16#64) 8 ≠ readLE m (a + 24#64) 8 := fun same => by
          have root := right.root (a := readLE m (a + 24#64) 8) fun none => by
            simp [right.none none] at eq
          by_cases none : readLE m (a + 16#64) 8 = 0#64
          · exact right.nonzero _ root (same.symm.trans none)
          · exact disjoint _ (left.root none) _ (.tail _ root) same
        rcases at_ with ⟨rfl, side⟩ | ⟨rfl, side⟩
        all_goals
          dsimp only [backBase, backReg] at side ⊢
          rv_run code' 34
          first
          | rw [ite_eq_right off]
          | rw [ite_eq_right (Ne.symm off)]
          rv_run code'
          exact next _ (by rv_fact) (by rv_keeps)
      · refine hl left eq nodupLeft shownLeft inside fun first e v at_ v10 kept => ?_
        rcases at_ with ⟨rfl, side⟩ | ⟨rfl, side⟩
        all_goals
          dsimp only [backBase, backReg] at side ⊢
          rv_run code' 34 38
          try rv_run code' 38
          refine up first 38#64 _ (.inr ⟨rfl, ?_⟩) ?_ ?_
          · dsimp only [backReg]
            rv_fact
          · rv_fact
          · rv_keeps

set_option maxRecDepth 65536 in
/-- `_Rb_tree_decrement` returns the node before A0 in the set with the header `h`. The node
before the header is the last one. -/
theorem leads_treeBack (code : Linked p CoreTreeRV64.image m) (tree : SetHeader m h t)
    (nodup : (h :: t.list).Nodup) (shown : ∀ y ∈ h :: t.list, Shown p.readable 8 (y, 32))
    (split : t.list ++ [h] = xs ++ x :: y :: ys) (link : (r 1).toNat % 2 = 0)
    (r10 : r 10 = y) :
    Leads p lib ⟨backBase c, r, m⟩ (Returned ⟨backBase c, r, m⟩ [] fun q _ => q 10 = x) := by
  have code' := code (backImage c)
  obtain ⟨red, planted, _, final, black, _⟩ := tree
  obtain ⟨out, inner⟩ := List.nodup_cons.mp nodup
  have ends (z : Word) (same : z = x) : Ends p lib m r
      (Returned ⟨backBase c, r, m⟩ [] fun q _ => q 10 = x) z :=
    fun v v10 kept => leads_back link rfl (by rv_fact) (by rv_keeps) .refl (v10.trans same)
  have real : readLE m (h + 8#64) 8 ≠ 0#64 := fun none => by
    rw [planted.none none] at split
    have := congrArg List.length split
    simp only [List.nil_append, List.length_append, List.length_cons, List.length_nil] at this
    omega
  have root := planted.root real
  have here := shown h (.head _)
  have here' := shown _ (.tail _ root)
  have top := planted.top real
  rcases List.eq_nil_or_concat ys with rfl | ⟨zs, z, rfl⟩
  · obtain ⟨before, same⟩ : t.list = xs ++ [x] ∧ [h] = [y] :=
      List.append_inj' (by simpa using split) rfl
    obtain rfl := (List.cons.inj same).1
    have last : readLE m (h + 24#64) 8 = x := by rw [final, before]; simp
    clear final
    cases c
    all_goals
      dsimp only [backBase, backImage] at code' ends ⊢
      rv_run code' 14 46
      rv_run code' 14 46
      rv_run code'
      exact ends _ rfl _ (by rv_fact) (by rv_keeps)
  · obtain ⟨before, same⟩ : t.list = xs ++ x :: y :: zs ∧ [h] = [z] :=
      List.append_inj' (by simpa using split) rfl
    obtain rfl := (List.cons.inj same).1
    have mem : y ∈ t.list := by simp [before]
    have mine := shown y (.tail _ mem)
    have above := shown _ (planted.parent y mem)
    have go (v : Nat → Word) (v14 : v 14 = y) (kept : Keeps calm v r) :=
      walk (c := c) (xs := xs ++ [x]) (ys := zs) code planted (by simp [before]) inner
        (fun y mem => shown y (.tail _ mem)) v14 kept
        (fun z last => ends z (by simpa using last.symm)) fun none => by simp at none
    cases c
    all_goals
      dsimp only [backBase, backImage] at code' go ⊢
      rv_run code' 14
      refine leads_branch (fun zero => ?_) fun _ => go _ (by rv_fact) (by rv_keeps)
      have differs : y ≠ readLE m (h + 8#64) 8 := by
        rintro rfl
        rw [planted.dark real black] at zero
        exact absurd zero (by decide)
      have off := planted.above nodup y mem differs
      rv_run code' 14 46
      rw [ite_eq_right (Ne.symm off)]
      exact go _ (by rv_fact) (by rv_keeps)

end BtcLean.Impl.ISA.RV64.Chain
