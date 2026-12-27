import BtcLean.Impl.ISA.RV64.Chain.SetInsert
import BtcLean.Impl.ISA.X86.Chain.SetAdd

/-!
  # The insertion into a set of outpoints in Core on x86-64

  Checked claims:
  * `leads_setInsert`: the function tells whether the set already has the outpoint.
    If not, the set has it afterwards.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE put)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.RV64.Chain hiding InsertSaved InsertSite InsertRegs SetCover Walking Host
  leads_graft leads_new leads_pause insertRanges Descended leads_descend leads_probe leads_side
  leads_add Handed handed_back InsertResult leads_before Reached reached insertExit
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {m1 m mid heap fin : Memory}
  {r u : Nat → Word} {fs h x y : Word} {t t' : Shape} {key : Word → OutPoint} {k : OutPoint}
  {R : List (Word × Nat)} {c : Nat} {f g : Flags} {post : State → Prop} {xs ys : List Word}

/-- The result of the insertion. RDX tells whether the outpoint is new. -/
def InsertResult (p : Permissions) (H : Heap (UserData p)) (h : Word) (t : Shape)
    (key : Word → OutPoint) (k : OutPoint) (m1 : Memory) (q : Nat → Word) (heap : Memory) : Prop :=
  (k ∈ t.list.map key ∧ q 2 = 0#64 ∧ SetAt (user p) H h t key m1 heap) ∨
    (k ∉ t.list.map key ∧ q 2 = 1#64 ∧ Inserted (user p) H h t key k m1 heap)

/-- What the caller has after the call. -/
abbrev Joining (p : Permissions) (H : Heap (UserData p)) (h : Word) (t : Shape)
    (key : Word → OutPoint) (k : OutPoint) (r : Nat → Word) (f : Flags) (m1 m : Memory)
    (fs : Word) : State → Prop :=
  Handed H ⟨coreAMD64SetInsertBase, r, f, m, fs⟩ (insertRanges h t r) fun q heap =>
    Since H [] (insertRanges h t r) 1 m heap ∧ InsertResult p H h t key k m1 q heap

/-- The return of the function. AL tells whether the outpoint is new. -/
theorem insertReturn (host : Host p lib fs) (site : InsertSite p H h t key k R c r m1 m)
    (saved : InsertSaved p fs r m heap) (regs : InsertRegs h r u)
    (step : Since H [] (insertRanges h t r) 1 m heap)
    (result : k ∈ t.list.map key ∧ (u 0).setWidth 8 = 0#8 ∧ SetAt (user p) H h t key m1 heap ∨
      k ∉ t.list.map key ∧ (u 0).setWidth 8 = 1#8 ∧ Inserted (user p) H h t key k m1 heap) :
    Leads p lib ⟨coreAMD64SetInsertBase + 216#64, u, g, heap, fs⟩
      (Joining p H h t key k r f m1 m fs) := by
  refine insertExit host site.link site.stack site.top saved regs fun q _ _ q2 q4 kept df => ?_
  refine handed_back rfl q4 kept df step.keeps ⟨step, ?_⟩
  rcases result with ⟨known, flag, set⟩ | ⟨new, flag, set⟩
  · exact .inl ⟨known, by rw [q2, flag]; rfl, set⟩
  · exact .inr ⟨new, by rw [q2, flag]; rfl, set⟩

/-- A step that costs more. -/
theorem Walking.wide (walk : Walking p H fs h t key k r m1 m u heap) :
    Since H [] (insertRanges h t r) 1 m heap :=
  (walk.step.parts fun q mem => ⟨q, by simp_all [insertRanges], .refl⟩).less (by decide)

/-- The outpoint is new and R15 is the parent of its node. -/
theorem insertNew (host : Host p lib fs) (cover : SetCover p lib H)
    (site : InsertSite p H h t key k R c r m1 m) (walk : Walking p H fs h t key k r m1 m u heap)
    (split : Split t key k xs [] ys) (strict : ∀ y ∈ xs, keyOf (key y) < keyOf k) (u15 : u 15 = y)
    (place : ys.head? = some y ∧ readLE heap (y + 16#64) 8 = 0#64 ∨
      xs.getLast? = some y ∧ readLE heap (y + 24#64) 8 = 0#64) :
    Leads p lib ⟨coreAMD64SetInsertBase + 264#64, u, g, heap, fs⟩
      (Joining p H h t key k r f m1 m fs) := by
  have order : t.list = xs ++ ys := by simpa using split.order
  have new : k ∉ t.list.map key := fun mem => by
    obtain ⟨z, inside, rfl⟩ := List.mem_map.mp mem
    rw [order] at inside
    rcases List.mem_append.mp inside with mem | mem
    · exact lt_irrefl _ (strict z mem)
    · exact lt_irrefl _ (split.high z mem)
  have mem : y ∈ t.list := by
    rw [order]
    rcases place with ⟨first, _⟩ | ⟨last, _⟩
    · exact List.mem_append_right _ (List.mem_of_mem_head? first)
    · exact List.mem_append_left _ (List.mem_of_getLast? last)
  refine leads_side host cover site walk mem u15 fun w _ mid walk w15 copies side => ?_
  have here := copies y mem
  have side : Side t h (w 15) (w 12) xs ys mid := by
    rw [w15]
    rcases side with ⟨w12, less⟩ | ⟨w12, more⟩
    · rcases place with ⟨first, free⟩ | ⟨last, _⟩
      · exact .inl ⟨w12, .inr ⟨first, by x_fact⟩⟩
      · exact absurd less (split.low y (List.mem_of_getLast? last))
    · rcases place with ⟨first, _⟩ | ⟨last, free⟩
      · exact absurd (split.high y (List.mem_of_mem_head? first)) more
      · exact .inr ⟨w12, last, by x_fact⟩
  exact leads_add host cover site walk split strict side fun w _ fin saved regs flag step inserted =>
    insertReturn host site saved regs step (.inr ⟨new, flag, inserted⟩)

/-- The comparison with the node `x` before the place, and what follows. -/
theorem insertAfter (host : Host p lib fs) (cover : SetCover p lib H)
    (site : InsertSite p H h t key k R c r m1 m) (walk : Walking p H fs h t key k r m1 m u heap)
    (split : Split t key k (xs ++ [x]) [] ys) (u3 : u 3 = x) (u12 : u 12 = x + 32#64)
    (u15 : u 15 = y) (place : ys.head? = some y ∧ readLE heap (y + 16#64) 8 = 0#64 ∨
      (xs ++ [x]).getLast? = some y ∧ readLE heap (y + 24#64) 8 = 0#64) :
    Leads p lib ⟨coreAMD64SetInsertBase + 157#64, u, g, heap, fs⟩
      (Joining p H h t key k r f m1 m fs) := by
  have order : t.list = xs ++ [x] ++ ys := by simpa using split.order
  obtain ⟨new, old⟩ := split.last walk.set.sorted
  refine leads_probe host cover site walk (by simp [order]) u3 u12
    (fun w _ fin walk w15 copies less => ?_) fun w _ fin walk flag no =>
      insertReturn host site walk.saved walk.regs walk.wide (.inl ⟨old no, flag, walk.set⟩)
  refine insertNew host cover site walk split (new less).1 (w15.trans u15) ?_
  rcases place with ⟨first, free⟩ | ⟨last, free⟩
  · have here := copies y (by simp [order, List.mem_of_mem_head? first])
    exact .inl ⟨first, by x_fact⟩
  · have here := copies y (by
      rw [order]
      exact List.mem_append_left _ (List.mem_of_getLast? last))
    exact .inr ⟨last, by x_fact⟩

/-- The nodes are movable for the tree functions. -/
theorem Walking.movable (walk : Walking p H fs h t key k r m1 m u heap)
    (site : InsertSite p H h t key k R c r m1 m) :
    Movable (user p) (r 4 - 80#64 - 4096#64, 4104) (h :: t.list) := by
  have set := walk.set
  have object : Owned (reads p) (writes p) 8 (h, 40) := set.object
  have gap := site.gap
  have stack := site.stack
  refine ⟨?_, ?_, ?_⟩
  · simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨by region, fun y mem => by
      have : Owned (reads p) (writes p) 8 (y, 72) := set.own y mem
      region⟩
  · simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨by region, fun y mem => by
      have := set.gap site.stackTaken mem
      region⟩
  · simp only [List.pairwise_cons]
    exact ⟨fun y mem => ((set.gap set.taken mem).mono (.head (by decide))).mono_right
      (.head (by decide)), set.apart.imp fun apart =>
        (apart.mono (.head (by decide))).mono_right (.head (by decide))⟩

set_option maxRecDepth 65536 in
/-- What follows the walk. -/
theorem insertWalked (host : Host p lib fs) (cover : SetCover p lib H)
    (site : InsertSite p H h t key k R c r m1 m)
    (placed : Descended p H fs h t key k r m1 m u heap) :
    Leads p lib ⟨coreAMD64SetInsertBase + 146#64, u, g, heap, fs⟩
      (Joining p H h t key k r f m1 m fs) := by
  obtain ⟨walk, u12, xs, ys, split, place⟩ := placed
  have order : t.list = xs ++ ys := by simpa using split.order
  have walk' := walk
  obtain ⟨saved, ⟨u4, u5, u13, u14, df⟩, step, later, set, holds⟩ := walk'
  have code' := saved.code .setInsert
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  obtain ⟨y, u3⟩ : ∃ y, u 3 = y := ⟨_, rfl⟩
  rw [u3] at u12 place
  rcases place with ⟨u2, first, free⟩ | ⟨u2, last, free⟩
  · x_run code' 157 264
    have headerIs := site.header
    have object : Owned (reads p) (writes p) 8 (h, 40) := set.object
    have stack := site.stack
    subst headerIs
    x_run code' 157 264
    have front : readLE heap (r 7 + 24#64) 8 = t.list.headD (r 7 + 8#64) := by
      have := set.tree.first
      rwa [BitVec.add_assoc] at this
    obtain ⟨ws, rfl⟩ : ∃ ws, ys = y :: ws := by
      cases ys with
      | nil => simp at first
      | cons z ws => exact ⟨ws, by simpa using first⟩
    rw [front]
    refine leads_branch (fun same => ?_) fun differs => ?_
    · have none : xs = [] := by
        cases xs with
        | nil => rfl
        | cons z zs =>
          rw [order] at same
          obtain rfl : z = y := by simpa using same
          have := set.apart
          rw [order, List.cons_append, List.pairwise_cons] at this
          exact absurd (hits_offset (i := 0) (by decide))
            (this.1 z (by simp) _ (hits_offset (i := 0) (by decide)))
      subst none
      exact insertNew host cover site { walk with regs := walk.regs.other (by decide) } split
        (by simp) (by x_fact) (.inl ⟨first, free⟩)
    obtain ⟨zs, j, rfl⟩ : ∃ zs j, xs = zs ++ [j] := by
      rcases List.eq_nil_or_concat xs with rfl | ⟨zs, j, rfl⟩
      · exact absurd (by simp [order]) differs
      · exact ⟨zs, j, by simp⟩
    have code := saved.code
    x_run code'
    refine leads_pause (known := fun e => Changes [(r 4 - 4184#64, 4112)] heap e ∧
      readLE e (r 4 - 80#64) 8 = 8520553#64) ⟨by region, by x_fact⟩ ?_
    rintro e ⟨changes, back⟩
    have copies := walk.copies site changes
    have walk := walk.call host site walk.regs changes
    have movable (w : Nat → Word) (w4 : w 4 = r 4 - 80#64) :
        Movable (user p) (w 4 - 4096#64, 4104) ((r 7 + 8#64) :: t.list) := by
      rw [w4]
      exact walk.movable site
    x_call (leads_before (t := t) (h := r 7 + 8#64) (xs := zs) (x := j) (y := y) (ys := ws)
      cover.trees (own := movable _ (by x_fact)) (tree := walk.set.tree)
      (order := by simp [order])) with q out changes q0
    have changes : Changes [(r 4 - 4184#64, 4112)] e out := by region
    have copies' := walk.copies site changes
    have walk := walk.call host site (w := q) (by constructor <;> x_fact) changes
    have here := copies y (by simp [order])
    have here' := copies' y (by simp [order])
    have code' := walk.saved.code .setInsert
    x_run code' 157
    exact insertAfter host cover site
      { walk with regs := (walk.regs.other (by decide)).other (by decide) } split
      (by x_fact) (by x_fact) (by x_fact) (.inl ⟨rfl, by x_fact⟩)
  · obtain ⟨zs, rfl⟩ : ∃ zs, xs = zs ++ [y] := by
      obtain ⟨zs, rfl⟩ := List.getLast?_eq_some_iff.mp last
      exact ⟨zs, rfl⟩
    x_run code' 157
    exact insertAfter host cover site { walk with regs := walk.regs.other (by decide) } split
      (by x_fact) (by x_fact) (by x_fact) (.inr ⟨last, free⟩)

set_option maxRecDepth 65536 in
/-- `std::set<COutPoint>::insert` adds an outpoint if the set does not have it. -/
theorem leads_setInsert (host : Host p lib fs) (code : Linked p CoreBlockAMD64.image m)
    (cover : SetCover p lib H) (site : InsertSite p H h t key k R c r m1 m) :
    Leads p lib ⟨coreAMD64SetInsertBase, r, f, m, fs⟩ (Joining p H h t key k r f m1 m fs) := by
  have code' := code .setInsert
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have site' := site
  obtain ⟨link, df, stack, top, stackTaken, headerIs, before, set, gap, given, holds, _⟩ := site'
  subst headerIs
  have object : Owned (reads p) (writes p) 8 (r 7 + 8#64, 40) := set.object
  have later : Later (user p) m m := .refl
  x_run code' 91 456
  refine leads_pause (known := fun fin => InsertSaved p fs r m fin ∧
    Changes [(r 4 - 4184#64, 4184)] m fin ∧ Later (user p) m fin)
    ⟨?_, by region, by assumption⟩ ?_
  · constructor <;> x_fact
  rintro fin ⟨saved, stores, later⟩
  have part : Part (r 4 - 4184#64, 4184) (r 4 - 4184#64, 4192) := .head (by decide)
  have taken := taken_part stackTaken part
  have step : Since H [] [(r 4 - 4184#64, 4184)] 0 m fin :=
    .changes stores (by simpa using before.owned taken)
  have holds := holds.copied (fixed_copy later given.fixed)
  have same : Copy m fin (r 7 + 8#64) (r 7 + 8#64) 40 :=
    changes_copy stores (by simpa using gap.mono part)
  have root : readLE m (r 7 + 16#64) 8 = readLE fin (r 7 + 8#64 + 8#64) 8 := by x_fact
  have set := set.since (before.owned set.taken) step (by simpa using taken)
    (by simpa using gap.mono part)
  have tree := set.tree.tree
  rw [root]
  refine leads_branch (fun empty => ?_) fun some => ?_
  · rw [empty] at tree
    have leaf := tree.empty
    subst leaf
    have first : readLE m (r 7 + 24#64) 8 = r 7 + 8#64 := by
      have := site.set.tree.first
      rwa [BitVec.add_assoc] at this
    have code' := saved.code .setInsert
    x_run code' 275 350
    x_run code' 275 350
    change Leads p lib ⟨coreAMD64SetInsertBase + 275#64, _, _, _, _⟩ _
    refine leads_add host cover site (xs := []) (ys := []) ⟨saved, ?_, step, later, set, holds⟩
      ⟨rfl, by simp, by simp⟩ (by simp) ?_
      fun w _ fin saved regs flag step inserted => insertReturn host site saved regs step
        (.inr ⟨by simp [Shape.list], flag, inserted⟩)
    · constructor <;> x_fact
    · exact .inl ⟨by x_fact, .inl ⟨rfl, by x_fact⟩⟩
  · refine from_there (leads_descend host cover site (xs := []) (ys := []) (s := t) ⟨saved, ?_, step, later,
      set, holds⟩ ⟨by simp, by simp, by simp⟩ tree (by x_fact) some) ?_
    · constructor <;> x_fact
    exact fun u _ mid placed => insertWalked host cover site placed

end BtcLean.Impl.ISA.X86.Chain
