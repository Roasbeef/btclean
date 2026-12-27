import BtcLean.Impl.ISA.BlockImages.CoreTreeAMD64
import BtcLean.Impl.ISA.RV64.Chain.TreeBack
import BtcLean.Impl.ISA.X86.Chain.Host

/-!
  # The node before a node of a red-black tree in Core on x86-64

  The program uses `_Rb_tree_decrement` to go back in a `std::set`. The binary has the function
  twice, for pointers to constant nodes and for other pointers. The copies differ only in the
  order of the operands of one comparison.

  Checked claims:
  * `leads_treeBack`: the function returns the node before the given one in the order of the
    set. From the header it goes to the last node.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Shape SetHeader Planted last_node)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {m : Memory} {t : Shape} {a h q x y fs : Word}
  {xs ys : List Word} {r u : Nat → Word} {f g : Flags} {post : State → Prop} {c : Bool}

/-- The copy of the function, for constant nodes or for others. -/
def backImage : Bool → CoreTreeAMD64
  | true => .treeBackConst
  | false => .treeBack

/-- The address of the copy. -/
def backBase : Bool → Word
  | true => coreAMD64TreeBackConstBase
  | false => coreAMD64TreeBackBase

/-- The function changes only RAX and RDX. -/
private def Calm (r u : Nat → Word) : Prop := u 4 = r 4 ∧ Keeps saved u r ∧ Forward u

/-- What the rest of the function needs: it can return with the node `z`. -/
private abbrev Ends (p : Permissions) (lib : Library) (m : Memory) (fs : Word) (r : Nat → Word)
    (post : State → Prop) (z : Word) : Prop :=
  ∀ v g, v 0 = z → v 4 = r 4 + 8#64 → Keeps saved v r → Forward v →
    Leads p lib ⟨readLE m (r 4) 8, v, g, m, fs⟩ post

section
variable (code : Linked p CoreTreeAMD64.image m) (link : Canonical (readLE m (r 4) 8))
  (top : Shown (reads p) 8 (r 4, 8))

include code link top

set_option maxRecDepth 65536 in
/-- The loop to the right ends at the last node. -/
private theorem descend (tree : Planted m t a q) (real : a ≠ 0#64)
    (shown : ∀ y ∈ t.list, Shown (reads p) 8 (y, 32)) (u0 : u 0 = a) (calm : Calm r u)
    (ends : ∀ z, t.list.getLast? = some z → Ends p lib m fs r post z) :
    Leads p lib ⟨backBase c + 32#64, u, g, m, fs⟩ post := by
  have code' := code (backImage c)
  cases c
  all_goals
    dsimp only [backBase, backImage] at code' ⊢
    induction t generalizing a q u g with
    | leaf => exact absurd tree real
    | node red l y r' _ hr =>
      obtain ⟨rfl, _, _, _, _, right⟩ := tree
      obtain ⟨u4, kept, df⟩ := calm
      have here := shown a (by simp [Shape.list])
      x_run code' 32
      refine leads_branch (fun none => ?_) fun more => ?_
      · rw [Shape.list, right.none none] at ends
        x_run code'
        exact ends a (by simp) _ _ (by x_fact) (by x_fact) (by x_keeps) (by x_fact)
      · exact hr right more (fun y mem => shown y (by simp [Shape.list, mem])) (by x_fact)
          ⟨by x_fact, by x_keeps, by x_fact⟩ fun z last => ends z (last_node last)

set_option maxRecDepth 65536 in
/-- The function finds the node before `y` in a part of the tree, or it leaves the part upwards.
It looks at the left child of the parent at offset 48 for the first time and at offset 64 after
that. -/
private theorem walk (tree : Planted m t a q) (split : t.list = xs ++ y :: ys)
    (nodup : t.list.Nodup) (shown : ∀ y ∈ t.list, Shown (reads p) 8 (y, 32)) (u7 : u 7 = y)
    (calm : Calm r u) (inside : ∀ z, xs.getLast? = some z → Ends p lib m fs r post z)
    (up : xs = [] → readLE m (a + 8#64) 8 = q → ∀ e v g,
      e = 48#64 ∧ v 7 = a ∨ e = 64#64 ∧ v 2 = a → Calm r v →
        Leads p lib ⟨backBase c + e, v, g, m, fs⟩ post) :
    Leads p lib ⟨backBase c + 20#64, u, g, m, fs⟩ post := by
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
      rcases Shape.spots split with ⟨rfl, rfl⟩ | ⟨zs, eq, rfl⟩ | ⟨zs, eq⟩
      · obtain ⟨u4, kept, df⟩ := calm
        x_run code' 32 48
        refine leads_branch (fun none => ?_) fun more => ?_
        · exact up (left.none none) parent 48#64 _ _ (.inl ⟨rfl, by x_fact⟩)
            ⟨by x_fact, by x_keeps, by x_fact⟩
        · have rest := fun c v g v0 calm => descend (c := c) (u := v) (g := g) code link top left
            more shownLeft v0 calm inside
          x_run code' 32
          first
          | refine rest false _ _ ?_ ⟨?_, ?_, ?_⟩ <;> first | x_fact | x_keeps
          | refine rest true _ _ ?_ ⟨?_, ?_, ?_⟩ <;> first | x_fact | x_keeps
      · refine hr right eq nodupRight shownRight (fun z last => inside z (last_node last))
          fun first back e v g at_ calm => ?_
        subst first
        have next := inside a (by simp)
        have some' : readLE m (a + 24#64) 8 ≠ 0#64 := fun none => by simp [right.none none] at eq
        have root := right.root some'
        have here' := shownRight _ root
        have off : readLE m (a + 16#64) 8 ≠ readLE m (a + 24#64) 8 := fun same => by
          by_cases none : readLE m (a + 16#64) 8 = 0#64
          · exact some' (same.symm.trans none)
          · exact disjoint _ (left.root none) _ (.tail _ root) same
        obtain ⟨v4, kept, df⟩ := calm
        rcases at_ with ⟨rfl, side⟩ | ⟨rfl, side⟩
        all_goals
          dsimp only [backBase]
          x_run code' 44 64 77
          refine leads_branch (fun same => absurd same (by first | exact off | exact off.symm))
            fun _ => ?_
          x_run code'
          exact next _ _ (by x_fact) (by x_fact) (by x_keeps) (by x_fact)
      · have some' : readLE m (a + 16#64) 8 ≠ 0#64 := fun none => by simp [left.none none] at eq
        have here' := shownLeft _ (left.root some')
        refine hl left eq nodupLeft shownLeft inside fun first back e v g at_ calm => ?_
        obtain ⟨v4, kept, df⟩ := calm
        rcases at_ with ⟨rfl, side⟩ | ⟨rfl, side⟩
        · dsimp only [backBase]
          x_run code' 44 64 77
          x_run code' 64
          refine up first parent 64#64 _ _ (.inr ⟨rfl, ?_⟩) ⟨?_, ?_, ?_⟩ <;>
            first | x_fact | x_keeps
        · dsimp only [backBase]
          x_run code' 64 77
          refine up first parent 64#64 _ _ (.inr ⟨rfl, ?_⟩) ⟨?_, ?_, ?_⟩ <;>
            first | x_fact | x_keeps

set_option maxRecDepth 65536 in
/-- `_Rb_tree_decrement` returns the node before RDI in the set with the header `h`. The node
before the header is the last one. -/
theorem leads_treeBack (tree : SetHeader m h t) (nodup : (h :: t.list).Nodup)
    (shown : ∀ y ∈ h :: t.list, Shown (reads p) 8 (y, 32))
    (split : t.list ++ [h] = xs ++ x :: y :: ys) (r7 : r 7 = y) (df : Forward r) :
    Leads p lib ⟨backBase c, r, f, m, fs⟩
      (Returned saved ⟨backBase c, r, f, m, fs⟩ [] fun q _ => q 0 = x) := by
  have code' := code (backImage c)
  obtain ⟨red, planted, _, final, black, _⟩ := tree
  obtain ⟨out, inner⟩ := List.nodup_cons.mp nodup
  have ends (z : Word) (same : z = x) : Ends p lib m fs r
      (Returned saved ⟨backBase c, r, f, m, fs⟩ [] fun q _ => q 0 = x) z :=
    fun v g v0 v4 kept df => leads_back rfl v4 kept df .refl (v0.trans same)
  have real : readLE m (h + 8#64) 8 ≠ 0#64 := fun none => by
    rw [planted.none none] at split
    have := congrArg List.length split
    simp only [List.nil_append, List.length_append, List.length_cons, List.length_nil] at this
    omega
  have root := planted.root real
  have here := shown h (.head _)
  have here' := shown _ (.tail _ root)
  have above := planted.top real
  rcases List.eq_nil_or_concat ys with rfl | ⟨zs, z, rfl⟩
  · obtain ⟨before, same⟩ : t.list = xs ++ [x] ∧ [h] = [y] :=
      List.append_inj' (by simpa using split) rfl
    obtain rfl := (List.cons.inj same).1
    have last : readLE m (h + 24#64) 8 = x := by rw [final, before]; simp
    clear final
    cases c
    all_goals
      dsimp only [backBase, backImage] at code' ends ⊢
      x_run code' 20 88
      x_run code' 20 88
      x_run code'
      exact ends _ rfl _ _ (by x_fact) (by x_fact) (by x_keeps) (by x_fact)
  · obtain ⟨before, same⟩ : t.list = xs ++ x :: y :: zs ∧ [h] = [z] :=
      List.append_inj' (by simpa using split) rfl
    obtain rfl := (List.cons.inj same).1
    have mem : y ∈ t.list := by simp [before]
    have mine := shown y (.tail _ mem)
    have higher := shown _ (planted.parent y mem)
    have go (v : Nat → Word) (g : Flags) (v7 : v 7 = y) (calm : Calm r v) :=
      walk (c := c) (g := g) (xs := xs ++ [x]) (ys := zs) code link top planted (by simp [before])
        inner (fun y mem => shown y (.tail _ mem)) v7 calm
        (fun z last => ends z (by simpa using last.symm)) fun none => by simp at none
    cases c
    all_goals
      dsimp only [backBase, backImage] at code' go ⊢
      x_run code' 20
      refine leads_branch (fun zero => ?_) fun _ =>
        go _ _ (by x_fact) ⟨by x_fact, by x_keeps, by x_fact⟩
      have differs : y ≠ readLE m (h + 8#64) 8 := by
        rintro rfl
        rw [planted.dark real black] at zero
        exact absurd zero (by decide)
      have off := planted.above nodup y mem differs
      x_run code' 20 88
      refine leads_branch (fun same => absurd same (by first | exact off | exact off.symm))
        fun _ => ?_
      exact go _ _ (by x_fact) ⟨by x_fact, by x_keeps, by x_fact⟩

end

end BtcLean.Impl.ISA.X86.Chain
