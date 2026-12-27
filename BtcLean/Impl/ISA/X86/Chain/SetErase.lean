import BtcLean.Impl.ISA.X86.Chain.EraseRoom

/-!
  # The deletion of the set of outpoints in Core on x86-64

  Checked claim:
  * `leads_setErase`: `_Rb_tree::_M_erase` returns the block of every node of the tree.
    It changes no other byte in use outside its stack.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE put)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.RV64.Chain (Since Later Dying Planted Shape SetAt nodes node_here
  taken_part fixed_copy changes_copy)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {m mid heap : Memory}
  {r u : Nat → Word} {fs x a q sp : Word} {S : Word × Nat} {post : State → Prop} {f g : Flags}
  {t t1 t2 : Shape} {red : Bool}

/-- What the caller of the deletion provides. RDI is the root of the tree `t`. The loops
use the stack `S`. -/
structure EraseSite (p : Permissions) (H : Heap (UserData p)) (t : Shape) (q : Word)
    (S : Word × Nat) (r : Nat → Word) (m : Memory) : Prop where
  /-- The code. -/
  code : Linked p CoreBlockAMD64.image m
  /-- The return address is canonical. -/
  link : Canonical (readLE m (r 4) 8)
  /-- The direction flag is clear. -/
  df : Forward r
  /-- The return address can be read. -/
  top : Shown (reads p) 8 (r 4, 8)
  /-- The frame. -/
  own : Owned (reads p) (writes p) 8 (r 4 - 104#64, 104)
  /-- The frame and the return address are in use. -/
  taken : H.Owned m (r 4 - 104#64) 112
  /-- They are apart from the nodes. -/
  clear : ∀ x ∈ t.list, Apart (r 4 - 104#64, 112) (x, 72)
  /-- The tree. -/
  tree : Planted m t (r 7) q
  /-- The nodes. -/
  dying : Dying (user p) H S t.list m
  /-- The loops do not touch the saved registers. -/
  gap : Apart S (r 4 - 72#64, 80)
  /-- The stack of the loops. -/
  room : Room p (t.height / 9) S (r 4 - 104#64)

/-- What the function does with the tree `t`. -/
def Erases (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs : Word) (t : Shape) :
    Prop :=
  ∀ (m : Memory) (r : Nat → Word) (f : Flags) (q : Word) (S : Word × Nat), EraseSite p H t q S r m →
    Leads p lib ⟨coreAMD64SetEraseBase, r, f, m, fs⟩ (Handed H ⟨coreAMD64SetEraseBase, r, f, m, fs⟩
      (nodes t.list ++ [S, (r 4 - 104#64, 104)]) fun _ heap =>
        Since H (nodes t.list) [S, (r 4 - 104#64, 104)] 0 m heap)

/-- What the loop of each level does with a tree `t` that is not empty. -/
def Empties (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs : Word) (t : Shape) :
    Prop :=
  ∀ (i : Fin 9) (m : Memory) (u : Nat → Word) (g : Flags) (q : Word) (S : Word × Nat)
    (post : State → Prop),
    Linked p CoreBlockAMD64.image m → Forward u → Planted m t (eraseSlot u m i) q →
    eraseSlot u m i ≠ 0#64 → Dying (user p) H S t.list m → Room p ((t.height + i) / 9) S (u 4) →
    (∀ w g heap, SameLevels i w heap u m → Since H (nodes t.list) [S] 0 m heap →
      Later (user p) m heap → Leads p lib ⟨eraseDone i, w, g, heap, fs⟩ post) →
    Leads p lib ⟨eraseHead i, u, g, m, fs⟩ post

/-- All nodes of a tree have been returned. -/
theorem node_all (one : Since H (nodes (x :: t2.list)) [S] 0 m mid)
    (two : Since H (nodes t1.list) [S] 0 mid heap) :
    Since H (nodes (Shape.node red t1 x t2).list) [S] 0 m heap := by
  refine (one.both two).more fun b mem => ?_
  simp only [nodes, Shape.list, List.map_cons, List.map_append, List.mem_append,
    List.mem_cons] at mem ⊢
  tauto

/-- The loop of one of the first eight levels. -/
theorem emptiesUpper (host : Host p lib fs) (cover : lib.Covers (heapLibrary (native H)))
    (i : Fin 8) (right : Empties p lib H fs t2) (left : Empties p lib H fs t1)
    (link : Linked p CoreBlockAMD64.image m) (df : Forward u) (now : eraseSlot u m i = x)
    (tree : Planted m (.node red t1 x t2) x q)
    (dying : Dying (user p) H S (t1.list ++ x :: t2.list) m)
    (room : Room p (((Shape.node red t1 x t2).height + i) / 9) S (u 4))
    (stop : ∀ w g heap, SameLevels i w heap u m →
      Since H (nodes (Shape.node red t1 x t2).list) [S] 0 m heap → Later (user p) m heap →
      Leads p lib ⟨eraseDone i.castSucc, w, g, heap, fs⟩ post) :
    Leads p lib ⟨eraseHead i.castSucc, u, g, m, fs⟩ post := by
  obtain ⟨_, ne, _, _, leftTree, rightTree⟩ := tree
  have mine : Owned (reads p) (writes p) 8 (x, 72) := dying.own x (by simp)
  have high : (Shape.node red t1 x t2).height = max t1.height t2.height + 1 := rfl
  obtain ⟨stack, part⟩ := room.here
  have small : Part (u 4 - 8#64, 40) S := Part.trans (by region) part
  -- What follows the right subtree.
  have back (w : Nat → Word) (g : Flags) (mid : Memory) (kept : SameLevels (i + 1) w mid u m)
      (step : Since H (nodes t2.list) [S] 0 m mid) (same : Later (user p) m mid) :
      Leads p lib ⟨eraseDone i.succ, w, g, mid, fs⟩ post := by
    have top : w 4 = u 4 := kept.1
    have reg : eraseSlot w mid i = x := kept.2.2.2.trans now
    obtain ⟨here, live, own⟩ := node_here (p := user p) dying step
    have child : readLE mid (x + 16#64) 8 = readLE m (x + 16#64) 8 := by x_fact
    have clear := dying.clear x (by simp)
    rw [← top] at stack part room
    have wide {heap : Memory} (gone : Since H [(x, 72)] [(w 4 - 4112#64, 4144)] 0 mid heap) :
        Since H [(x, 72)] [S] 0 mid heap :=
      gone.parts (List.forall_mem_singleton.mpr ⟨S, .head _, part⟩)
    refine eraseBack i host ((link.frozen same) .setErase) cover kept.2.1 stack reg mine
      (clear.mono part) (taken_part own part) live ne ?_ ?_
    · intro none v g heap gone after held
      obtain ⟨leftDying, leftPlanted, one⟩ := node_left dying step (wide gone) leftTree
      rw [← child, none] at leftPlanted
      have leaf := leftPlanted.empty
      subst leaf
      exact stop v g heap (held.trans kept.less) (node_all one .refl) (same.frozen after)
    · intro more v g heap gone after held reg
      obtain ⟨leftDying, leftPlanted, one⟩ := node_left dying step (wide gone) leftTree
      rw [← child, ← reg] at leftPlanted
      refine left i.castSucc heap v g x S post (link.frozen (same.frozen after)) held.2.1
        leftPlanted (reg ▸ more) leftDying ?_ fun w' g fin kept' two last =>
          stop w' g fin (kept'.trans (held.trans kept.less)) (node_all one two)
            ((same.frozen after).frozen last)
      rw [held.1]
      exact room.less (by change (t1.height + i) / 9 ≤ _; omega)
  refine eraseDown i host (link .setErase) df stack now mine ?_ ?_
  · intro none w g heap stores same kept
    rw [none] at rightTree
    have leaf := rightTree.empty
    subst leaf
    exact back w g heap kept (since_frame stores dying.mine small) same
  · intro more w g heap stores same kept reg
    have first : Since H [] [S] 0 m heap := since_frame stores dying.mine small
    obtain ⟨dying', copies⟩ := (dying.sub ((List.sublist_cons_self _ _).trans
      (List.sublist_append_right _ _))).steady first
    have rightTree := rightTree.copied fun y mem i lt => copies y mem i (by omega)
    refine right i.succ heap w g x S post (link.frozen same) kept.2.1 (reg ▸ rightTree)
      (reg ▸ more) dying' ?_ fun w' g mid kept' step last =>
        back w' g mid (SameLevels.trans kept' kept) (first.before step fun q mem =>
          ⟨q, mem, .refl⟩) (same.frozen last)
    rw [kept.1]
    exact room.less (by change (t2.height + (i + 1)) / 9 ≤ _; omega)

set_option maxRecDepth 65536 in
/-- The loop of the last level. -/
theorem emptiesLast (host : Host p lib fs) (cover : lib.Covers (heapLibrary (native H)))
    (self : Erases p lib H fs t2) (left : Empties p lib H fs t1)
    (link : Linked p CoreBlockAMD64.image m) (df : Forward u) (now : u 13 = x)
    (tree : Planted m (.node red t1 x t2) x q)
    (dying : Dying (user p) H S (t1.list ++ x :: t2.list) m)
    (room : Room p (((Shape.node red t1 x t2).height + 8) / 9) S (u 4))
    (stop : ∀ w g heap, SameLevels 8 w heap u m →
      Since H (nodes (Shape.node red t1 x t2).list) [S] 0 m heap → Later (user p) m heap →
      Leads p lib ⟨eraseDone 8, w, g, heap, fs⟩ post) :
    Leads p lib ⟨8516920#64, u, g, m, fs⟩ post := by
  obtain ⟨_, ne, _, _, leftTree, rightTree⟩ := tree
  have mine : Owned (reads p) (writes p) 8 (x, 72) := dying.own x (by simp)
  have keep := host.keep
  have high : (Shape.node red t1 x t2).height = max t1.height t2.height + 1 := rfl
  obtain ⟨stack, part⟩ := room.here
  have small : Part (u 4 - 8#64, 40) S := Part.trans (by region) part
  have clear := (dying.clear x (by simp)).mono part
  obtain ⟨_, S', part', gap, more⟩ : Room p (t2.height / 9 + 1) S (u 4) :=
    room.less (by omega)
  have code' := link .setErase
  have later : Later (user p) m m := .refl
  x_run code'
  refine leads_pause (known := fun e => Changes [(u 4 - 8#64, 40)] m e ∧
    readLE e (u 4 - 8#64) 8 = 8516934#64 ∧ readLE e (u 4 + 24#64) 8 = u 2 ∧
    readLE e (u 4 + 16#64) 8 = readLE m (u 4 + 16#64) 8 ∧
    readLE e (u 4 + 8#64) 8 = readLE m (u 4 + 8#64) 8 ∧
    Linked p CoreBlockAMD64.image e ∧ Later (user p) m e)
    ⟨by region, by x_fact, by x_fact, by x_fact, by x_fact, by assumption, by assumption⟩ ?_
  clear code' link
  rintro e ⟨stores, back, spill, slot0, slot1, code, same⟩
  have first : Since H [] [S] 0 m e := since_frame stores dying.mine small
  obtain ⟨dying', copies⟩ := (dying.sub ((List.sublist_cons_self _ _).trans
    (List.sublist_append_right _ _))).steady first
  have rightTree := rightTree.copied fun y mem i lt => copies y mem i (by omega)
  have under : Part (u 4 - 112#64, 112) S := Part.trans (by region) part
  have site (w : Nat → Word) (w4 : w 4 = u 4 - 8#64) (w7 : w 7 = readLE m (x + 24#64) 8)
      (df : Forward w) : EraseSite p H t2 x S' w e := by
    have low : w 4 - 104#64 = u 4 - 112#64 := by rw [w4, BitVec.sub_sub]; rfl
    refine ⟨code, ?_, df, ?_, ?_, ?_, ?_, w7 ▸ rightTree, dying'.stack part', ?_, ?_⟩
    · rw [w4, back, Canonical]
      decide
    · rw [w4]
      region
    · rw [low]
      region
    · rw [low]
      exact taken_part dying'.mine under
    · rw [low]
      exact fun y mem => (dying'.clear y mem).mono under
    · rw [w4, BitVec.sub_sub]
      exact gap.mono_right (by region)
    · rw [low]
      exact more
  x_heap (self _ _ _ x S' (site _ (by x_fact) (by x_fact) (by x_fact))) with w mid same1 keeps right
  have step : Since H (nodes t2.list) [S] 0 m mid := first.before (T := [S]) (right.parts (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨S, rfl, part'⟩, ⟨S, rfl, Part.trans (by region) part⟩⟩))
    fun q mem => ⟨q, mem, .refl⟩
  obtain ⟨here, live, own⟩ := node_here (p := user p) dying step
  have child : readLE mid (x + 16#64) 8 = readLE m (x + 16#64) 8 := by x_fact
  have frame : Copy e mid (u 4) (u 4) 32 := by
    have slots : Part (u 4, 32) S := Part.trans (by region) part
    refine fun j lt => right.keeps.byte (taken_part dying'.mine slots) (fun q mem => ?_) lt
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with mem | rfl | rfl
    · obtain ⟨y, inside, rfl⟩ := List.mem_map.mp mem
      exact ((dying'.clear y inside).mono slots).symm.reads
    · exact (gap.mono_right (by region : Part (u 4, 32) (u 4 - 80#64, 112))).reads
    · exact (by region : Apart (u 4 + 18446744073709551504#64, 104) (u 4, 32)).reads
  have code' := code .setErase
  x_run code'
  x_heap (leads_delete (H := H) (n := 72) cover (block := by
    refine (since_frame (sp := u 4) (S := S) ?_ own small).blocks x 72 (by decide) ne live (by simp)
    region)) with v out same2 keeps gone
  rw [show u 4 + 18446744073709547512#64 = u 4 - 4104#64 by bv_omega] at gone
  have frame' := return_copy (sp := u 4) (m := mid) (by region) (taken_part own part) clear gone
  have gone := since_return (S := S) (sp := u 4) (m := mid) (by region) own small
    (Part.trans (by region) part) (dying.clear x (by simp)) gone (fun _ _ => rfl)
  obtain ⟨leftDying, leftPlanted, one⟩ := node_left dying step gone leftTree
  have code' := code .setErase
  x_run code'
  have kept : SameLevels 8 (put v 2 (u 2)) out u m := by
    refine ⟨by x_fact, by x_fact, ?_⟩
    repeat' first | trivial | apply And.intro
    all_goals
      dsimp only [eraseSlot]
      x_fact
  refine leads_branch (fun none => ?_) fun more => ?_
  · rw [none] at leftPlanted
    have leaf := leftPlanted.empty
    subst leaf
    exact stop _ _ _ kept (node_all one .refl) (by assumption)
  · change Leads p lib ⟨eraseHead 8, _, _, _, _⟩ _
    have now' : eraseSlot (put v 2 (u 2)) out (8 : Fin 9).val = readLE m (x + 16#64) 8 := by
      change put v 2 (u 2) 13 = _
      x_fact
    refine left 8 out _ _ x S post code (by x_fact) (now' ▸ leftPlanted) (now' ▸ more) leftDying
      ?_ fun w g fin kept' two last => stop w g fin (SameLevels.trans kept' kept)
        (node_all one two) (Later.frozen (by assumption) last)
    rw [show put v 2 (u 2) 4 = u 4 by x_fact]
    exact room.less (by change (t1.height + 8) / 9 ≤ _; omega)

/-- The loops of all levels. -/
theorem empties (host : Host p lib fs) (cover : lib.Covers (heapLibrary (native H)))
    (self : Erases p lib H fs t2) (right : Empties p lib H fs t2) (left : Empties p lib H fs t1) :
    Empties p lib H fs (.node red t1 x t2) := by
  intro i m u g q S post link df tree ne dying room stop
  have now : eraseSlot u m i = x := tree.1
  rw [now] at tree
  rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl
  · exact emptiesUpper host cover i right left link df now tree dying room stop
  · exact emptiesLast host cover self left link df now tree dying room stop

set_option maxRecDepth 65536 in
/-- The end of the function. -/
theorem eraseExit (host : Host p lib fs) (site : EraseSite p H t q S r m)
    (saved : InsertSaved p fs r m heap) (u4 : u 4 = r 4 - 104#64) (df : Forward u)
    (next : ∀ q g, q 4 = r 4 + 8#64 → Keeps Wide.saved q r → Forward q →
      Leads p lib ⟨readLE m (r 4) 8, q, g, heap, fs⟩ post) :
    Leads p lib ⟨eraseDone 0, u, g, heap, fs⟩ post := by
  change Leads p lib ⟨8517226#64, u, g, heap, fs⟩ post
  obtain ⟨_, link, _, top, own, _, _, _, _, _, _⟩ := site
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  obtain ⟨code, back, s15, s14, s13, s12, s5, s3, sg⟩ := saved
  have code' := code .setErase
  x_run code'
  x_run code'
  exact next _ _ (by x_fact) (by x_keeps) (by x_fact)

set_option maxRecDepth 65536 in
/-- The function around the first loop. -/
theorem erases (host : Host p lib fs) (loop : t ≠ .leaf → Empties p lib H fs t) :
    Erases p lib H fs t := by
  intro m r f q S site
  have ⟨code, link, df, top, own, taken, clear, tree, dying, gap, room⟩ := site
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have later : Later (user p) m m := .refl
  have code' := code .setErase
  x_run code' 44 458
  refine leads_pause (known := fun fin => InsertSaved p fs r m fin ∧
    Changes [(r 4 - 104#64, 104)] m fin ∧ readLE fin (r 4 - 88#64) 8 = r 7 ∧
    Later (user p) m fin) ⟨?_, by region, by x_fact, by assumption⟩ ?_
  · constructor <;> x_fact
  rintro fin ⟨saved, stores, slot, later⟩
  have first : Since H [] [(r 4 - 104#64, 104)] 0 m fin :=
    .changes stores (by simpa using taken_part taken (by region))
  have copies (x : Word) (mem : x ∈ t.list) : Copy m fin x x 72 :=
    changes_copy stores (by simpa using (clear x mem).mono (by region))
  have dying' : Dying (user p) H S t.list fin :=
    { dying with
      mine := first.owned dying.mine
      live := fun x mem => first.blocks x 72 (by decide) (dying.nonzero x mem) (dying.live x mem)
        (by simp) }
  have tree' := tree.copied fun x mem i lt => copies x mem i (by omega)
  -- The end after the nodes have been returned.
  have done (w : Nat → Word) (g : Flags) (heap : Memory) (w4 : w 4 = r 4 - 104#64)
      (df : Forward w) (step : Since H (nodes t.list) [S] 0 fin heap)
      (same : Later (user p) fin heap) : Leads p lib ⟨eraseDone 0, w, g, heap, fs⟩
        (Handed H ⟨coreAMD64SetEraseBase, r, f, m, fs⟩ (nodes t.list ++ [S, (r 4 - 104#64, 104)])
          fun _ heap => Since H (nodes t.list) [S, (r 4 - 104#64, 104)] 0 m heap) := by
    have all : Since H (nodes t.list) [S, (r 4 - 104#64, 104)] 0 m heap :=
      (first.parts (by simp [Part.refl])).before (step.parts (by simp [Part.refl]))
        fun q mem => ⟨q, mem, .refl⟩
    have frame : Part (r 4 - 64#64, 72) (r 4 - 104#64, 112) := by region
    have copy : Copy fin heap (r 4 - 64#64) (r 4 - 64#64) 72 := by
      refine fun j lt => step.keeps.byte (first.owned (taken_part taken frame))
        (fun q mem => ?_) lt
      rcases List.mem_append.mp mem with mem | mem
      · obtain ⟨y, inside, rfl⟩ := List.mem_map.mp mem
        exact ((clear y inside).mono frame).symm.reads
      · rw [List.mem_singleton.mp mem]
        exact (gap.mono_right
          (by region : Part (r 4 - 64#64, 72) (r 4 - 72#64, 80))).reads
    exact eraseExit host site (saved.copied host same copy) w4 df fun q _ q4 kept df =>
      handed_back rfl q4 kept df all.keeps all
  refine leads_branch (fun none => ?_) fun more => ?_
  · rw [none] at tree
    have leaf := tree.empty
    subst leaf
    exact done _ _ fin (by x_fact) (by x_fact) .refl .refl
  · change Leads p lib ⟨eraseHead 0, _, _, _, _⟩ _
    have now (z : Word) : eraseSlot (put (put r 4 (r 4 + 18446744073709551512#64)) 0 z) fin
        (0 : Fin 9).val = r 7 := by
      change readLE fin (r 4 + 18446744073709551512#64 + 16#64) 8 = r 7
      x_fact
    refine loop ?_ 0 fin _ _ q S _ saved.code (by x_fact) (now _ ▸ tree') (now _ ▸ more) dying' ?_
      fun w g heap kept step same => done w g heap (kept.1.trans (by x_fact)) kept.2.1 step same
    · rintro rfl
      exact more tree
    · rw [show put (put r 4 (r 4 + 18446744073709551512#64)) 0 0#64 4 = r 4 - 104#64 by x_fact]
      exact room

/-- The function and its loops for every tree. -/
theorem erases_all (host : Host p lib fs) (cover : lib.Covers (heapLibrary (native H)))
    (t : Shape) : Erases p lib H fs t ∧ Empties p lib H fs t := by
  induction t with
  | leaf => exact ⟨erases host fun ne => absurd rfl ne,
      fun _ _ _ _ _ _ _ _ _ tree ne => absurd tree ne⟩
  | node red l x r left right =>
    have loops : Empties p lib H fs (.node red l x r) := empties host cover right.1 right.2 left.2
    exact ⟨erases host fun _ => loops, loops⟩

/-- `_Rb_tree::_M_erase` returns all nodes of a set of outpoints. -/
theorem leads_setErase {h : Word} {key : Word → OutPoint} {m1 : Memory} {c : Nat}
    {R : List (Word × Nat)} (host : Host p lib fs) (code : Linked p CoreBlockAMD64.image m)
    (cover : lib.Covers (heapLibrary (native H))) (link : Canonical (readLE m (r 4) 8))
    (df : Forward r) (set : SetAt (user p) H h t key m1 m) (before : Since H [] R c m1 m)
    (root : r 7 = readLE m (h + 8#64) 8)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4552#64, 4552)) (top : Shown (reads p) 8 (r 4, 8))
    (mine : H.Owned m1 (r 4 - 4552#64) 4560) (small : t.list.length + 1 < 2 ^ 18) :
    Leads p lib ⟨coreAMD64SetEraseBase, r, f, m, fs⟩ (Handed H ⟨coreAMD64SetEraseBase, r, f, m, fs⟩
      (nodes t.list ++ [(r 4 - 4552#64, 4552)]) fun _ heap =>
        Since H (nodes t.list) [(r 4 - 4552#64, 4552)] 0 m heap) := by
  obtain ⟨n, balanced⟩ := set.tree.balanced
  have low := Shape.height_le (k := 17) balanced set.tree.black small
  have all : Part (r 4 - 4552#64, 4480) (r 4 - 4552#64, 4560) := by region
  have frame : Part (r 4 - 104#64, 112) (r 4 - 4552#64, 4560) := by region
  have site : EraseSite p H t h (r 4 - 4552#64, 4480) r m := by
    refine ⟨code, link, df, top, by region, before.owned (taken_part mine frame),
      fun x mem => (set.gap mine mem).mono frame, root ▸ set.tree.tree, ⟨before.owned
        (taken_part mine all), set.tree.tree.nonzero, set.own, set.live,
        fun x mem => (set.gap mine mem).mono all, set.apart⟩, by region,
      (room_three stack).less (by omega)⟩
  refine ((erases_all host cover t).1 m r f h _ site).mono fun s done => ?_
  have parts : ∀ q ∈ [(r 4 - 4552#64, 4480), (r 4 - 104#64, 104)],
      ∃ s ∈ [(r 4 - 4552#64, 4552)], Part q s := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      exists_eq_left]
    exact ⟨by region, by region⟩
  exact { done with
    keeps := (done.out.parts parts).keeps
    out := done.out.parts parts }

end BtcLean.Impl.ISA.X86.Chain
