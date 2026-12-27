import BtcLean.Impl.ISA.BlockImages.CoreIndexAMD64
import BtcLean.Impl.ISA.RV64.Chain.TreeNext
import BtcLean.Impl.ISA.X86.Chain.Host

/-!
  # The next node of a red-black tree in Core on x86-64

  A loop over a `std::set` calls `_Rb_tree_increment` to go from one node to the next one.

  Checked claims:
  * `leads_treeNext`: the function returns the next node in the order of the set. After the last
    node it returns the header.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Shape SetHeader Planted)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {m : Memory} {t : Shape} {a h q x fs : Word}
  {xs ys : List Word} {r u : Nat → Word} {f g : Flags} {post : State → Prop}

/-- The function changes only RAX and RDX. -/
private def Calm (r u : Nat → Word) : Prop := u 4 = r 4 ∧ Keeps saved u r ∧ Forward u

/-- What the rest of the function needs: it can return with the node `z`. -/
private abbrev Ends (p : Permissions) (lib : Library) (m : Memory) (fs : Word) (r : Nat → Word)
    (post : State → Prop) (z : Word) : Prop :=
  ∀ v g, v 0 = z → v 4 = r 4 + 8#64 → Keeps saved v r → Forward v →
    Leads p lib ⟨readLE m (r 4) 8, v, g, m, fs⟩ post

section
variable (code : Linked p CoreIndexAMD64.image m) (link : Canonical (readLE m (r 4) 8))
  (top : Shown (reads p) 8 (r 4, 8))

include code link top

set_option maxRecDepth 65536 in
/-- The loop to the left ends at the first node. -/
private theorem descend (tree : Planted m t a q) (some : a ≠ 0#64)
    (shown : ∀ y ∈ t.list, Shown (reads p) 8 (y, 32)) (u0 : u 0 = a) (calm : Calm r u)
    (ends : Ends p lib m fs r post (t.list.headD 0#64)) :
    Leads p lib ⟨coreAMD64TreeNextBase + 16#64, u, g, m, fs⟩ post := by
  have code' := code .treeNext
  induction t generalizing a q u g with
  | leaf => exact absurd tree some
  | node red l y r' hl =>
    obtain ⟨rfl, _, _, _, left, _⟩ := tree
    obtain ⟨u4, kept, df⟩ := calm
    have here := shown a (by simp [Shape.list])
    x_run code' 16
    refine leads_branch (fun none => ?_) fun more => ?_
    · rw [Shape.list, left.none none] at ends
      x_run code'
      refine ends _ _ ?_ (by x_fact) (by x_keeps) (by x_fact)
      x_fact
      rfl
    · refine hl left more (fun y mem => shown y (by simp [Shape.list, mem])) (by x_fact)
        ⟨by x_fact, by x_keeps, by x_fact⟩ ?_
      have := left.root more
      rw [Shape.list] at ends
      cases eq : l.list with
      | nil => simp [eq] at this
      | cons b bs => simpa [eq] using ends

set_option maxRecDepth 65536 in
/-- The function finds the next node in a part of the tree, or it leaves the part upwards. It
looks at the parent at offset 32 for the first time and at offset 48 after that. -/
private theorem walk (tree : Planted m t a q) (split : t.list = xs ++ x :: ys)
    (nodup : t.list.Nodup) (shown : ∀ y ∈ t.list, Shown (reads p) 8 (y, 32)) (u7 : u 7 = x)
    (calm : Calm r u) (inside : ys ≠ [] → Ends p lib m fs r post (ys.headD 0#64))
    (up : ys = [] → readLE m (a + 8#64) 8 = q → ∀ e v g,
      e = 32#64 ∧ x = a ∧ v 7 = a ∨ e = 48#64 ∧ x ≠ a ∧ v 0 = a →
      Calm r v → Leads p lib ⟨coreAMD64TreeNextBase + e, v, g, m, fs⟩ post) :
    Leads p lib ⟨coreAMD64TreeNextBase, u, g, m, fs⟩ post := by
  have code' := code .treeNext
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
    · obtain ⟨u4, kept, df⟩ := calm
      x_run code' 16 32
      refine leads_branch (fun none => ?_) fun more => ?_
      · exact up (right.none none) parent 32#64 _ _ (.inl ⟨rfl, rfl, by x_fact⟩)
          ⟨by x_fact, by x_keeps, by x_fact⟩
      · x_run code' 16 32
        exact descend code link top right more shownRight (by x_fact)
          ⟨by x_fact, by x_keeps, by x_fact⟩ (inside (List.ne_nil_of_mem (right.root more)))
    · refine hr right eq nodupRight shownRight inside fun last back e v g at_ calm => ?_
      have ne : x ≠ a := by
        rintro rfl
        exact outRight (by simp [eq])
      have here' := shownRight _ (right.root fun none => by simp [right.none none] at eq)
      obtain ⟨v4, kept, df⟩ := calm
      rcases at_ with ⟨rfl, _, v7⟩ | ⟨rfl, _, v0⟩
      · x_run code' 48 73
        x_run code' 48 73
        exact up last parent 48#64 _ _ (.inr ⟨rfl, ne, by x_fact⟩)
          ⟨by x_fact, by x_keeps, by x_fact⟩
      · x_run code' 48 61
        exact up last parent 48#64 _ _ (.inr ⟨rfl, ne, by x_fact⟩)
          ⟨by x_fact, by x_keeps, by x_fact⟩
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
      have next : Ends p lib m fs r post ((zs ++ a :: r'.list).headD 0#64) := inside (by simp)
      refine hl left eq nodupLeft shownLeft (fun more => ?_) fun last back e v g at_ calm => ?_
      · cases zs with
        | nil => exact absurd rfl more
        | cons z zs => exact next
      · subst last
        obtain ⟨v4, kept, df⟩ := calm
        rcases at_ with ⟨rfl, _, v7⟩ | ⟨rfl, _, v0⟩
        · x_run code' 48 73
          refine leads_branch (fun same => absurd same off) fun _ => ?_
          x_run code'
          refine next _ _ ?_ (by x_fact) (by x_keeps) (by x_fact)
          x_fact
          rfl
        · x_run code' 48 61
          refine leads_branch (fun same => absurd same.symm off) fun _ => ?_
          x_run code'
          refine next _ _ ?_ (by x_fact) (by x_keeps) (by x_fact)
          simp only [↓readPut, ite_eq_right off']
          rfl

set_option maxRecDepth 65536 in
/-- `_Rb_tree_increment` returns the node behind RDI in the set with the header `h`. After the
last node it returns the header. -/
theorem leads_treeNext (tree : SetHeader m h t) (nodup : (h :: t.list).Nodup)
    (shown : ∀ y ∈ h :: t.list, Shown (reads p) 8 (y, 32)) (live : h ≠ 0#64)
    (split : t.list = xs ++ x :: ys) (r7 : r 7 = x) (df : Forward r) :
    Leads p lib ⟨coreAMD64TreeNextBase, r, f, m, fs⟩
      (Returned saved ⟨coreAMD64TreeNextBase, r, f, m, fs⟩ [] fun q _ => q 0 = ys.headD h) := by
  have code' := code .treeNext
  obtain ⟨_, planted, _, final, _, _⟩ := tree
  obtain ⟨out, nodup⟩ := List.nodup_cons.mp nodup
  have ends (z : Word) (same : z = ys.headD h) : Ends p lib m fs r
      (Returned saved ⟨coreAMD64TreeNextBase, r, f, m, fs⟩ [] fun q _ => q 0 = ys.headD h) z :=
    fun v g v0 v4 kept df => leads_back rfl v4 kept df .refl (v0.trans same)
  have some : readLE m (h + 8#64) 8 ≠ 0#64 := fun none => by simp [planted.none none] at split
  have root := planted.root some
  have here := shown h (.head _)
  have here' := shown _ (.tail _ root)
  refine walk code link top planted split nodup (fun y mem => shown y (.tail _ mem)) r7
    ⟨rfl, fun _ _ => rfl, df⟩ (fun more => ends _ ?_) fun last back e v g at_ calm => ?_
  · cases ys with
    | nil => exact absurd rfl more
    | cons z zs => rfl
  · subst last
    obtain ⟨v4, kept, df⟩ := calm
    have last : readLE m (h + 24#64) 8 = x := by rw [final, split]; simp
    clear final
    have off : readLE m (readLE m (h + 8#64) 8 + 24#64) 8 ≠ h := fun same => by
      rcases planted.right some with none | mem
      · exact live (same.symm.trans none)
      · exact out (same ▸ mem)
    have next := ends h rfl
    rcases at_ with ⟨rfl, eq, v7⟩ | ⟨rfl, ne, v0⟩
    · subst eq
      x_run code' 48 73
      x_run code' 48 61
      x_run code' 48 61
      refine leads_branch (fun same => absurd same off) fun _ => ?_
      x_run code'
      exact next _ _ (by x_fact) (by x_fact) (by x_keeps) (by x_fact)
    · x_run code' 48 61
      refine leads_branch (fun same => absurd same ne) fun _ => ?_
      x_run code'
      refine next _ _ ?_ (by x_fact) (by x_keeps) (by x_fact)
      simp only [↓readPut, ite_eq_right (Ne.symm off)]

end

end BtcLean.Impl.ISA.X86.Chain
