import BtcLean.Impl.ISA.RV64.Chain.EraseNodes

/-!
  # The deletion of the set of outpoints in Core on RV64

  Checked claim:
  * `leads_setErase`: `_Rb_tree::_M_erase` returns the block of every node of the tree.
    It changes no other byte in use outside its stack.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {m mid heap : Memory}
  {r u : Nat → Word} {cell x a q sp : Word} {S : Word × Nat} {post : State → Prop}
  {t t1 t2 : Shape} {red : Bool}

/-- What the function does with the tree `t`. -/
def Erases (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word) (t : Shape) : Prop :=
  ∀ (m : Memory) (r : Nat → Word) (q : Word) (S : Word × Nat), Linked p CoreBlockRV64.image m →
    Host p lib cell m → (r 1).toNat % 2 = 0 → Planted m t (r 10) q → Dying p H S t.list m →
    Below p (t.height / 9 + 1) S (r 2) →
    Leads p lib ⟨coreRV64SetEraseBase, r, m⟩ (Handed H ⟨coreRV64SetEraseBase, r, m⟩
      (nodes t.list ++ [S]) fun _ heap => Since H (nodes t.list) [S] 0 m heap)

/-- What the loop of each level does with a tree `t` that is not empty. -/
def Empties (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word) (t : Shape) :
    Prop :=
  ∀ (i : Fin 9) (m : Memory) (u : Nat → Word) (q : Word) (S : Word × Nat) (post : State → Prop),
    Linked p CoreBlockRV64.image m → Host p lib cell m → Planted m t (u (eraseReg i)) q →
    u (eraseReg i) ≠ 0#64 → Dying p H S t.list m → Below p ((t.height + i.val) / 9) S (u 2) →
    (∀ w heap, Keeps (eraseHeld i) w u → Since H (nodes t.list) [S] 0 m heap → Frozen p m heap →
      Leads p lib ⟨eraseDone i, w, heap⟩ post) →
    Leads p lib ⟨eraseHead i, u, m⟩ post

/-- The function with named conditions. -/
theorem Erases.run (h : Erases p lib H cell t) (link : Linked p CoreBlockRV64.image m)
    (host : Host p lib cell m) (back : (r 1).toNat % 2 = 0) (root : r 10 = a)
    (top : r 2 = sp) (tree : Planted m t a q) (dying : Dying p H S t.list m)
    (below : Below p (t.height / 9 + 1) S sp) :
    Leads p lib ⟨coreRV64SetEraseBase, r, m⟩ (Handed H ⟨coreRV64SetEraseBase, r, m⟩
      (nodes t.list ++ [S]) fun _ heap => Since H (nodes t.list) [S] 0 m heap) :=
  h m r q S link host back (root ▸ tree) dying (top ▸ below)

/-- The nodes of `t2` have been returned. The node `x` keeps its bytes. -/
theorem node_here (dying : Dying p H S (t1.list ++ x :: t2.list) m)
    (right : Since H (nodes t2.list) [S] 0 m mid) :
    Copy m mid x x 72 ∧ H.block mid x 72 ∧ H.Owned mid S.1 S.2 := by
  have all : t1.list ++ x :: t2.list = (t1.list ++ [x]) ++ t2.list := by simp
  rw [all] at dying
  have rest := dying.rest right
  exact ⟨dying.copy right x (by simp), rest.live x (by simp), rest.mine⟩

/-- The nodes of `t2` and then the node `x` have been returned. -/
theorem node_left (dying : Dying p H S (t1.list ++ x :: t2.list) m)
    (right : Since H (nodes t2.list) [S] 0 m mid) {b : Word × Nat} (part : Part b S)
    (gone : H.Release [b] mid heap x 72) (tree : Planted m t1 a q) :
    Dying p H S t1.list heap ∧ Planted heap t1 a q ∧
      Since H (nodes (x :: t2.list)) [S] 0 m heap := by
  have all : t1.list ++ x :: t2.list = (t1.list ++ [x]) ++ t2.list := by simp
  rw [all] at dying
  have rest := dying.rest right
  have here : Since H (nodes [x]) [S] 0 mid heap :=
    (Since.release gone).parts fun q mem => ⟨S, by simp, by
      obtain rfl : q = b := by simpa using mem
      exact part⟩
  refine ⟨rest.rest here, tree.copied fun y mem i lt => ?_, (right.both here).more ?_⟩
  · exact (rest.copy here y mem i (by omega)).trans
      (dying.copy right y (List.mem_append_left _ mem) i (by omega))
  · intro b mem
    simp only [nodes, List.map_cons, List.map_nil, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at mem ⊢
    tauto

/-- All nodes of a tree have been returned. -/
theorem node_all (one : Since H (nodes (x :: t2.list)) [S] 0 m mid)
    (two : Since H (nodes t1.list) [S] 0 mid heap) :
    Since H (nodes (Shape.node red t1 x t2).list) [S] 0 m heap := by
  refine (one.both two).more fun b mem => ?_
  simp only [nodes, Shape.list, List.map_cons, List.map_append, List.mem_append,
    List.mem_cons] at mem ⊢
  tauto

set_option maxRecDepth 65536 in
/-- The loop of the last level. -/
theorem emptiesLast (cover : lib.Covers (heapLibrary H)) (self : Erases p lib H cell t2)
    (left : Empties p lib H cell t1) (link : Linked p CoreBlockRV64.image m)
    (host : Host p lib cell m) (now : u 19 = x)
    (tree : Planted m (.node red t1 x t2) x q) (dying : Dying p H S (t1.list ++ x :: t2.list) m)
    (below : Below p (((Shape.node red t1 x t2).height + 8) / 9) S (u 2))
    (stop : ∀ w heap, Keeps (eraseHeld 8) w u →
      Since H (nodes (Shape.node red t1 x t2).list) [S] 0 m heap → Frozen p m heap →
      Leads p lib ⟨eraseDone 8, w, heap⟩ post) :
    Leads p lib ⟨6560464#64, u, m⟩ post := by
  have code' := link .setErase
  obtain ⟨_, ne, _, _, leftTree, rightTree⟩ := tree
  have mine := dying.own x (by simp)
  have keep := host.keep
  obtain ⟨stack, part⟩ := below.here
  have high : (Shape.node red t1 x t2).height = max t1.height t2.height + 1 := rfl
  have rightBelow : Below p (t2.height / 9 + 1) S (u 2) := below.less (by omega)
  have rightDying : Dying p H S t2.list m :=
    dying.sub ((List.sublist_cons_self _ _).trans (List.sublist_append_right _ _))
  rv_run code'
  rv_heap (self.run (S := S) (q := x) link host (tree := rightTree) (dying := rightDying)
    (below := rightBelow)) with w mid same keeps right
  obtain ⟨here, live, _⟩ := node_here dying right
  have child : readLE mid (x + 16#64) 8 = readLE m (x + 16#64) 8 := by rv_fact
  rv_run code'
  rv_heap (leads_delete (H := H) (n := 72) cover) with v heap after others gone
  obtain ⟨leftDying, leftPlanted, one⟩ := node_left dying right part gone leftTree
  rv_run code'
  refine leads_branch (fun none => ?_) fun more => ?_
  · rw [none] at leftPlanted
    have leaf := leftPlanted.empty
    subst leaf
    have done : eraseDone 8 = 6560494#64 := rfl
    rw [done] at stop
    refine stop _ _ ?_ (node_all one .refl) (Frozen.trans same after)
    change Keeps [2, 3, 4, 25, 26, 27, 21, 22, 23, 24, 8, 9, 20, 18] _ _
    rv_keeps
  · have start : eraseHead 8 = 6560464#64 := rfl
    have now' : v (eraseReg 8) = readLE m (x + 16#64) 8 := by
      change v 19 = _
      rv_fact
    have deep : Below p ((t1.height + (8 : Fin 9).val) / 9) S (v 2) := by
      rw [show v 2 = u 2 by rv_fact]
      exact below.less (by change (t1.height + 8) / 9 ≤ _; omega)
    rw [← start]
    refine left 8 heap _ x S post link host (now' ▸ leftPlanted) (now' ▸ more) leftDying deep
      fun w' fin kept two last =>
        stop w' fin ?_ (node_all one two) ((Frozen.trans same after).trans last)
    have held : Keeps [2, 3, 4, 25, 26, 27, 21, 22, 23, 24, 8, 9, 20, 18] w' v := kept
    clear kept
    change Keeps [2, 3, 4, 25, 26, 27, 21, 22, 23, 24, 8, 9, 20, 18] _ _
    rv_keeps

/-- The registers of a level and of the one above it. -/
theorem held_succ (i : Fin 8) :
    eraseHeld i.succ = eraseHeld i.castSucc ++ [eraseReg i.castSucc] := by
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | 6 => rfl
  | 7 => rfl

/-- Each level keeps the stack pointer. -/
theorem held_stack (i : Fin 9) : 2 ∈ eraseHeld i := by
  match i with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | 5 => decide
  | 6 => decide
  | 7 => decide
  | 8 => decide

/-- Two steps keep the registers. -/
theorem keeps_after {l : List Nat} {v w : Nat → Word} (h : Keeps l w v) (k : Keeps l v u) :
    Keeps l w u := fun j mem => (h j mem).trans (k j mem)

/-- The loop of one of the first eight levels. -/
theorem emptiesUpper (cover : lib.Covers (heapLibrary H)) (i : Fin 8)
    (right : Empties p lib H cell t2) (left : Empties p lib H cell t1)
    (link : Linked p CoreBlockRV64.image m) (host : Host p lib cell m)
    (now : u (eraseReg i.castSucc) = x) (tree : Planted m (.node red t1 x t2) x q)
    (dying : Dying p H S (t1.list ++ x :: t2.list) m)
    (below : Below p (((Shape.node red t1 x t2).height + i.val) / 9) S (u 2))
    (stop : ∀ w heap, Keeps (eraseHeld i.castSucc) w u →
      Since H (nodes (Shape.node red t1 x t2).list) [S] 0 m heap → Frozen p m heap →
      Leads p lib ⟨eraseDone i.castSucc, w, heap⟩ post) :
    Leads p lib ⟨eraseHead i.castSucc, u, m⟩ post := by
  obtain ⟨_, ne, _, _, leftTree, rightTree⟩ := tree
  have mine := dying.own x (by simp)
  have rightDying : Dying p H S t2.list m :=
    dying.sub ((List.sublist_cons_self _ _).trans (List.sublist_append_right _ _))
  have high : (Shape.node red t1 x t2).height = max t1.height t2.height + 1 := rfl
  -- What follows the right subtree.
  have back (w : Nat → Word) (mid : Memory) (kept : Keeps (eraseHeld i.succ) w u)
      (step : Since H (nodes t2.list) [S] 0 m mid) (same : Frozen p m mid) :
      Leads p lib ⟨eraseDone i.succ, w, mid⟩ post := by
    rw [held_succ] at kept
    have reg : w (eraseReg i.castSucc) = x := (kept _ (by simp)).trans now
    have kept : Keeps (eraseHeld i.castSucc) w u := fun j mem =>
      kept j (List.mem_append_left _ mem)
    have top : w 2 = u 2 := kept 2 (held_stack _)
    rw [← top] at below
    obtain ⟨stack, part⟩ := below.here
    obtain ⟨here, live, _⟩ := node_here dying step
    have child : readLE mid (x + 16#64) 8 = readLE m (x + 16#64) 8 := by rv_fact
    refine eraseBack i ((link.frozen same) .setErase) cover host.keep reg mine stack live ?_ ?_
    · intro v heap none gone after held
      obtain ⟨leftDying, leftPlanted, one⟩ := node_left dying step part gone leftTree
      rw [← child, none] at leftPlanted
      have leaf := leftPlanted.empty
      subst leaf
      exact stop v heap (keeps_after held kept) (node_all one .refl) (Frozen.trans same after)
    · intro v heap more gone after held reg
      obtain ⟨leftDying, leftPlanted, one⟩ := node_left dying step part gone leftTree
      rw [← child, ← reg] at leftPlanted
      refine left i.castSucc heap v x S post (link.frozen (Frozen.trans same after))
        (host.frozen (Frozen.trans same after)) leftPlanted (reg ▸ more) leftDying ?_
        fun w' fin kept' two last => stop w' fin (keeps_after kept' (keeps_after held kept))
          (node_all one two) ((Frozen.trans same after).trans last)
      rw [held 2 (held_stack _)]
      exact below.less (by change (t1.height + i.val) / 9 ≤ _; omega)
  refine eraseDown i (link .setErase) now mine (fun none w kept => ?_) fun more w kept reg => ?_
  · rw [none] at rightTree
    have leaf := rightTree.empty
    subst leaf
    exact back w m kept .refl .refl
  · refine right i.succ m w x S post link host (reg ▸ rightTree) (reg ▸ more) rightDying ?_
      fun w' mid kept' step same => back w' mid (keeps_after kept' kept) step same
    rw [kept 2 (held_stack _)]
    exact below.less (by change (t2.height + (i.val + 1)) / 9 ≤ _; omega)

/-- The loops of all levels. -/
theorem empties (cover : lib.Covers (heapLibrary H)) (self : Erases p lib H cell t2)
    (right : Empties p lib H cell t2) (left : Empties p lib H cell t1) :
    Empties p lib H cell (.node red t1 x t2) := by
  intro i m u q S post link host tree ne dying below stop
  have now : u (eraseReg i) = x := tree.1
  rw [now] at tree
  rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl
  · exact emptiesUpper cover i right left link host now tree dying below stop
  · exact emptiesLast cover self left link host now tree dying below stop

/-- The frame of the function. -/
structure EraseSaved (cell : Word) (r : Nat → Word) (heap : Memory) : Prop where
  /-- The return address. -/
  s1 : readLE heap (r 2 - 8#64) 8 = r 1
  /-- The caller's register 8. -/
  s8 : readLE heap (r 2 - 16#64) 8 = r 8
  /-- The caller's register 9. -/
  s9 : readLE heap (r 2 - 24#64) 8 = r 9
  /-- The caller's register 18. -/
  s18 : readLE heap (r 2 - 32#64) 8 = r 18
  /-- The caller's register 19. -/
  s19 : readLE heap (r 2 - 40#64) 8 = r 19
  /-- The caller's register 20. -/
  s20 : readLE heap (r 2 - 48#64) 8 = r 20
  /-- The caller's register 21. -/
  s21 : readLE heap (r 2 - 56#64) 8 = r 21
  /-- The caller's register 22. -/
  s22 : readLE heap (r 2 - 64#64) 8 = r 22
  /-- The caller's register 23. -/
  s23 : readLE heap (r 2 - 72#64) 8 = r 23
  /-- The caller's register 24. -/
  s24 : readLE heap (r 2 - 80#64) 8 = r 24
  /-- The caller's register 25. -/
  s25 : readLE heap (r 2 - 88#64) 8 = r 25
  /-- The copy of the guard. -/
  sg : readLE heap (r 2 - 104#64) 8 = readLE heap cell 8

/-- The frame survives a call that keeps its bytes. -/
theorem EraseSaved.copied (h : EraseSaved cell r mid)
    (frame : Copy mid heap (r 2 - 112#64) (r 2 - 112#64) 112) (guard : Copy mid heap cell cell 8) :
    EraseSaved cell r heap := by
  obtain ⟨s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, sg⟩ := h
  constructor <;> rv_fact

set_option maxRecDepth 65536 in
/-- The end of the function. -/
theorem eraseExit (host : Host p lib cell heap) (link : Linked p CoreBlockRV64.image heap)
    (stack : Owned p.readable p.writable 16 (r 2 - 4096#64, 4096)) (saved : EraseSaved cell r heap)
    (u2 : u 2 = r 2 - 112#64) (u25 : u 25 = cell) (kept : Keeps [3, 4, 26, 27] u r)
    (next : ∀ q, q 2 = r 2 → Keeps CoreSha.saved q r →
      Leads p lib ⟨r 1 &&& 18446744073709551614#64, q, heap⟩ post) :
    Leads p lib ⟨eraseDone 0, u, heap⟩ post := by
  have start : eraseDone 0 = 6560690#64 := rfl
  rw [start]
  have code' := link .setErase
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host
  obtain ⟨s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, sg⟩ := saved
  rv_run code'
  rv_run code'
  exact next _ (by rv_fact) (by rv_keeps)

/-- The nodes stay while the function writes its frame. -/
theorem Dying.steady {xs : List Word} {c : Nat} (h : Dying p H S xs m)
    (step : Since H [] [S] c m heap) : Dying p H S xs heap ∧ ∀ x ∈ xs, Copy m heap x x 72 := by
  have all : Dying p H S (xs ++ []) m := by simpa using h
  exact ⟨all.rest (ys := []) step, all.copy (ys := []) step⟩

/-- A part of the stack that the other calls do not use keeps its bytes. -/
theorem Dying.frame {xs : List Word} {c : Nat} {T b : Word × Nat} (h : Dying p H S xs m)
    (step : Since H (nodes xs) [T] c m heap) (part : Part b S) (gap : Apart T b) :
    Copy m heap b.1 b.1 b.2 := by
  intro i lt
  refine step.keeps.byte (taken_part h.mine part) ?_ lt
  intro q made
  rcases List.mem_append.mp made with made | made
  · obtain ⟨y, old, rfl⟩ := List.mem_map.mp made
    exact ((h.clear y old).mono part).symm.reads
  · obtain rfl : q = T := by simpa using made
    exact gap.reads

set_option maxRecDepth 65536 in
/-- The function around the first loop. -/
theorem erases (loop : t ≠ .leaf → Empties p lib H cell t) : Erases p lib H cell t := by
  intro m r q S link host back tree dying below
  have code' := link .setErase
  have linked := link
  have host' := host
  obtain ⟨S', part, gap, below'⟩ := below.2
  obtain ⟨stack, inside⟩ := below.1
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host'
  have later : Later p m m := .refl
  rv_run code' 46 330
  refine leads_pause (known := fun fin => EraseSaved cell r fin ∧
    Changes [(r 2 - 112#64, 112)] m fin ∧ Later p m fin ∧ Host p lib cell fin ∧
      Linked p CoreBlockRV64.image fin) ⟨?_, by region, by assumption, by assumption, linked⟩ ?_
  · constructor <;> rv_fact
  rintro fin ⟨saved, stores, later, host, link⟩
  have frame : Part (r 2 - 112#64, 112) S := Part.trans (by region) inside
  have first : Since H [] [S] 0 m fin := (Since.changes stores (by
    simpa using taken_part dying.mine frame)).parts fun q mem => ⟨S, by simp, by
      rw [List.mem_singleton.mp mem]
      exact frame⟩
  obtain ⟨dying', copies⟩ := dying.steady first
  have tree' := tree.copied fun x mem i lt => copies x mem i (by omega)
  -- The end after the nodes have been returned.
  have done (w : Nat → Word) (heap : Memory) (kept : Keeps (eraseHeld 0) w
      (put (put (put (put r 25 cell) 21 (r 10)) 15 0#64) 2 (r 2 + 18446744073709551504#64)))
      (step : Since H (nodes t.list) [S'] 0 fin heap) (same : Frozen p fin heap) :
      Leads p lib ⟨eraseDone 0, w, heap⟩ (Handed H ⟨coreRV64SetEraseBase, r, m⟩
        (nodes t.list ++ [S]) fun _ heap => Since H (nodes t.list) [S] 0 m heap) := by
    have held : Keeps [2, 3, 4, 25, 26, 27] w
      (put (put (put (put r 25 cell) 21 (r 10)) 15 0#64) 2 (r 2 + 18446744073709551504#64)) := kept
    clear kept
    have all := first.before step fun q mem => ⟨S, by simp, by
      rw [List.mem_singleton.mp mem]
      exact part⟩
    refine eraseExit (host.frozen same) (link.frozen same) stack
      (saved.copied (dying'.frame step frame gap) (fixed_copy same guardFixed)) (by rv_fact)
      (by rv_fact) (by rv_keeps) fun q q2 kept => handed_back back rfl q2 kept all.keeps all
  refine leads_branch (fun none => ?_) fun more => ?_
  · rw [none] at tree
    have leaf := tree.empty
    subst leaf
    exact done _ fin (fun _ _ => rfl) .refl .refl
  · have start : eraseHead 0 = 6560406#64 := rfl
    rw [← start]
    refine loop ?_ 0 fin _ q S' _ link host tree' more (dying'.stack part) ?_ fun w heap kept
      step same => done w heap kept step same
    · rintro rfl
      exact more tree
    · have deep : Below p ((t.height + (0 : Fin 9).val) / 9) S' (r 2 - 112#64) :=
        below'.less (by change (t.height + 0) / 9 ≤ _; omega)
      simp only [subLiteral] at deep
      exact deep

/-- The function and its loops for every tree. -/
theorem erases_all (cover : lib.Covers (heapLibrary H)) (t : Shape) :
    Erases p lib H cell t ∧ Empties p lib H cell t := by
  induction t with
  | leaf => exact ⟨erases fun ne => absurd rfl ne, fun _ _ _ _ _ _ _ _ tree ne => absurd tree ne⟩
  | node red l x r left right =>
    have loops : Empties p lib H cell (.node red l x r) := empties cover right.1 right.2 left.2
    exact ⟨erases fun _ => loops, loops⟩

/-- `_Rb_tree::_M_erase` returns all nodes of a set of outpoints. -/
theorem leads_setErase {h : Word} {key : Word → OutPoint} {m1 : Memory} {c : Nat}
    {R : List (Word × Nat)} (host : Host p lib cell m) (link : Linked p CoreBlockRV64.image m)
    (cover : lib.Covers (heapLibrary H)) (back : (r 1).toNat % 2 = 0)
    (set : SetAt p H h t key m1 m) (before : Since H [] R c m1 m)
    (root : r 10 = readLE m (h + 8#64) 8)
    (stack : Owned p.readable p.writable 16 (r 2 - 4544#64, 4544))
    (mine : H.Owned m1 (r 2 - 4544#64) 4544) (small : t.list.length + 1 < 2 ^ 18) :
    Leads p lib ⟨coreRV64SetEraseBase, r, m⟩ (Handed H ⟨coreRV64SetEraseBase, r, m⟩
      (nodes t.list ++ [(r 2 - 4544#64, 4544)]) fun _ heap =>
        Since H (nodes t.list) [(r 2 - 4544#64, 4544)] 0 m heap) := by
  obtain ⟨n, balanced⟩ := set.tree.balanced
  have low := Shape.height_le (k := 17) balanced set.tree.black small
  refine (erases_all cover t).1 m r h _ link host back (root ▸ set.tree.tree)
    ⟨before.owned mine, set.tree.tree.nonzero, set.own, set.live, fun x mem => set.gap mine mem,
      set.apart⟩ ((below_four stack).less (by omega))

end BtcLean.Impl.ISA.RV64.Chain
