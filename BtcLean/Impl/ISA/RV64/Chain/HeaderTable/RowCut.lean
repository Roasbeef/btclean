import BtcLean.Impl.ISA.RV64.Chain.HeaderTable.RowPlace

/-!
# A hash table without one of its nodes

The function that removes a node changes the link that leads to the node, the word of the bucket
of the next node and the word of its own bucket. This module says what the table is after these
writes, without any register.

Checked claims:

* `Chained.cut`: the list without the node.
* `bucketed_append`, `Bucketed.turn`: the groups behind another node.
* `RowAt.cut`: the table without the node.
* `RowAt.removed`: the same from the ranges that the program has written.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {p : Permissions} {S : List (Word × Nat)} {b l x y a : Word} {n i : Nat}
  {hs fs xs ys : List Word} {slot : Word → Nat} {word word' : Nat → Word} {gs ks : Groups}
  {m heap : Memory}

/-- The list without the node `x`. -/
theorem Chained.cut (list : Chained m l (xs ++ x :: ys)) (nodup : (l :: (xs ++ ys)).Nodup)
    (link : readLE heap (xs.getLastD l) 8 = readLE m x 8)
    (keep : ∀ y ∈ l :: (xs ++ ys), y ≠ xs.getLastD l → readLE heap y 8 = readLE m y 8) :
    Chained heap l (xs ++ ys) := by
  induction xs generalizing l with
  | nil =>
    rw [List.getLastD_nil] at link keep
    rw [List.nil_append] at list nodup keep ⊢
    cases ys with
    | nil => exact link.trans list.2
    | cons y ys =>
      refine ⟨link.trans list.2.1, list.2.2.same fun z mem => keep z (.tail _ mem) fun eq => ?_⟩
      exact (List.nodup_cons.mp nodup).1 (eq ▸ mem)
  | cons z xs ih =>
    rw [List.getLastD_cons] at link keep
    have ne : l ≠ xs.getLastD z := fun eq => by
      refine (List.nodup_cons.mp nodup).1 ?_
      rw [eq]
      rcases List.eq_nil_or_concat xs with rfl | ⟨zs, w, rfl⟩ <;> simp
    exact ⟨(keep l (.head _) ne).trans list.1, ih list.2 (List.nodup_cons.mp nodup).2 link
      fun y mem => keep y (.tail _ mem)⟩

/-- Two lists of groups. -/
theorem bucketed_append : Bucketed word slot l (ks ++ gs) ↔
    Bucketed word slot l ks ∧ Bucketed word slot (ks.nodes.getLastD l) gs := by
  induction ks generalizing l with
  | nil => simp [Groups.nodes, Bucketed]
  | cons e ks ih =>
    simp only [List.cons_append, Bucketed, ih, Groups.nodes, List.flatMap_cons, last_append,
      and_assoc]

/-- The last node of a list. -/
theorem last_near (l : Word) (xs : List Word) : xs.getLastD l ∈ l :: xs := by
  rcases List.eq_nil_or_concat xs with rfl | ⟨ys, y, rfl⟩ <;> simp

/-- The last node of a list that is not empty. -/
theorem last_mem (some : xs ≠ []) (l : Word) : xs.getLastD l ∈ xs := by
  rcases List.eq_nil_or_concat xs with rfl | ⟨ys, y, rfl⟩
  · exact absurd rfl some
  · simp

/-- The groups behind another node. The word of the first group leads to this node. -/
theorem Bucketed.turn (h : Bucketed word slot x gs) (head : ∀ i ∈ gs.used.head?, word' i = a)
    (same : ∀ i ∈ gs.used.tail, word' i = word i) : Bucketed word' slot a gs := by
  cases gs with
  | nil => trivial
  | cons e gs =>
    obtain ⟨i, g⟩ := e
    obtain ⟨-, some, all, rest⟩ := h
    refine ⟨head i (by simp [Groups.used]), some, all, ?_⟩
    have last : g.getLastD a = g.getLastD x := by
      cases g with
      | nil => exact absurd rfl some
      | cons z g => rw [List.getLastD_cons, List.getLastD_cons]
    rw [last]
    exact rest.congr same

/-- A bucket in use has a node. -/
theorem Bucketed.node (h : Bucketed word slot l gs) (mem : i ∈ gs.used) :
    ∃ y ∈ gs.nodes, slot y = i := by
  induction gs generalizing l with
  | nil => simp [Groups.used] at mem
  | cons e gs ih =>
    obtain ⟨j, g⟩ := e
    obtain ⟨-, some, all, rest⟩ := h
    rcases List.mem_cons.mp mem with rfl | mem
    · obtain ⟨y, at_⟩ := List.exists_mem_of_ne_nil g some
      exact ⟨y, by simp [Groups.nodes, at_], all y at_⟩
    · obtain ⟨y, at_, eq⟩ := ih rest mem
      exact ⟨y, List.mem_append_right _ at_, eq⟩

/-- The first node of the first group. -/
theorem Bucketed.head (h : Bucketed word slot l gs) (mem : i ∈ gs.used.head?) :
    ∃ y ∈ gs.nodes.head?, slot y = i := by
  cases gs with
  | nil => simp [Groups.used] at mem
  | cons e gs =>
    obtain ⟨j, g⟩ := e
    obtain ⟨-, some, all, -⟩ := h
    obtain rfl : j = i := by simpa [Groups.used] using mem
    cases g with
    | nil => exact absurd rfl some
    | cons z g => exact ⟨z, by simp [Groups.nodes], all z (.head _)⟩

/-- The node `x` has the nodes `hs` in front of it and the nodes `fs` behind it. The word at `a`
leads to it. -/
theorem RowAt.cut (row : RowAt m b l n slot (hs ++ x :: fs))
    (inside : ∀ y ∈ hs ++ x :: fs, slot y < n) (nodup : (l :: (hs ++ x :: fs)).Nodup)
    (at_ : hs.getLastD l = a) (link : readLE heap a 8 = readLE m x 8)
    (keep : ∀ y ∈ l :: (hs ++ fs), y ≠ a → readLE heap y 8 = readLE m y 8)
    (next : ∀ y ∈ fs.head?, slot y ≠ slot x → bucketWord heap b (slot y) = a)
    (gone : bucketWord m b (slot x) = a → (∀ y ∈ fs.head?, slot y ≠ slot x) →
      bucketWord heap b (slot x) = 0#64)
    (stay : ¬(bucketWord m b (slot x) = a ∧ ∀ y ∈ fs.head?, slot y ≠ slot x) →
      bucketWord heap b (slot x) = bucketWord m b (slot x))
    (same : ∀ i < n, i ≠ slot x → (∀ y ∈ fs.head?, i ≠ slot y) →
      bucketWord heap b i = bucketWord m b i) : RowAt heap b l n slot (hs ++ fs) := by
  obtain ⟨chain, gs, eq, once, placed, empty⟩ := row
  have order : (l :: (hs ++ x :: fs)).Perm (x :: l :: (hs ++ fs)) :=
    (List.perm_middle.cons l).trans (.swap ..)
  obtain ⟨out, fewer⟩ := List.nodup_cons.mp (order.nodup_iff.mp nodup)
  refine ⟨chain.cut fewer (at_ ▸ link) (at_ ▸ keep), ?_⟩
  have mem : x ∈ gs.nodes := by simp [← eq]
  obtain ⟨⟨i, g⟩, group, mine⟩ := List.mem_flatMap.mp mem
  obtain ⟨g1, g2, rfl⟩ := List.append_of_mem group
  obtain ⟨xs, ys, rfl⟩ := List.append_of_mem mine
  have split : hs ++ x :: fs =
      (Groups.nodes g1 ++ xs) ++ x :: (ys ++ Groups.nodes g2) := by
    simp only [eq, Groups.nodes, List.flatMap_append, List.flatMap_cons, List.append_assoc,
      List.cons_append]
  simp only [List.mem_cons, List.mem_append, not_or] at out
  obtain ⟨rfl, -, rfl⟩ := (List.append_cons_inj_of_notMem out.2.1 out.2.2).mp split
  obtain ⟨one, first, -, all, rest⟩ := bucketed_append.mp placed
  have here : slot x = i := all x (by simp)
  subst here
  rw [Groups.used, List.map_append, List.map_cons] at once
  obtain ⟨new, few⟩ := List.nodup_cons.mp (List.nodup_middle.mp once)
  rw [List.mem_append, not_or] at new
  have lt : slot x < n := inside x (by simp)
  have used1 (j : Nat) (mem : j ∈ Groups.used g1) :
      j < n ∧ j ≠ slot x ∧ j ∉ Groups.used g2 := by
    refine ⟨?_, fun eq => new.1 (eq ▸ mem),
      fun other => (List.nodup_append.mp few).2.2 _ mem _ other rfl⟩
    obtain ⟨y, at_, rfl⟩ := one.node mem
    exact inside y (by simp [at_])
  have used2 (j : Nat) (mem : j ∈ Groups.used g2) : j < n ∧ j ≠ slot x := by
    refine ⟨?_, fun eq => new.2 (eq ▸ mem)⟩
    obtain ⟨y, at_, rfl⟩ := rest.node mem
    exact inside y (by simp [at_])
  have mine2 (y : Word) (mem : y ∈ (Groups.nodes g2).head?) : slot y ∈ Groups.used g2 :=
    rest.mem (List.mem_of_mem_head? mem)
  have empties (j : Nat) (bound : j < n) (ne : j ≠ slot x) (o1 : j ∉ Groups.used g1)
      (o2 : j ∉ Groups.used g2) : bucketWord m b j = 0#64 := by
    refine empty j bound ?_
    simp only [Groups.used, List.map_append, List.map_cons, List.mem_append, List.mem_cons, not_or]
    exact ⟨o1, ne, o2⟩
  have nodes (g : List Word) : Groups.nodes (g1 ++ (slot x, g) :: g2) =
      Groups.nodes g1 ++ (g ++ Groups.nodes g2) := by
    simp only [Groups.nodes, List.flatMap_append, List.flatMap_cons]
  have tails : ∀ j ∈ (Groups.used g2).tail, ∀ y ∈ (Groups.nodes g2).head?, j ≠ slot y := by
    intro j mem y at_ eq
    cases g2 with
    | nil => simp [Groups.used] at mem
    | cons e g2 =>
      obtain ⟨i, g⟩ := e
      obtain ⟨-, some, all, -⟩ := rest
      cases g with
      | nil => exact absurd rfl some
      | cons z g =>
        obtain rfl : z = y := by simpa [Groups.nodes] using at_
        rw [all z (.head _)] at eq
        have twice := (List.nodup_append.mp few).2.1
        exact (List.nodup_cons.mp twice).1 (eq ▸ mem)
  by_cases bare : xs = [] ∧ ys = []
  · obtain ⟨rfl, rfl⟩ := bare
    simp only [List.append_nil, List.nil_append] at *
    have word : bucketWord m b (slot x) = a := first.trans at_
    have other : ∀ y ∈ (Groups.nodes g2).head?, slot y ≠ slot x :=
      fun y mem => (used2 _ (mine2 y mem)).2
    refine ⟨g1 ++ g2, by simp [Groups.nodes], ?_, bucketed_append.mpr ⟨one.congr fun j mem => ?_,
      ?_⟩, fun j bound out => ?_⟩
    · rwa [Groups.used, List.map_append]
    · obtain ⟨bound, ne, off⟩ := used1 j mem
      exact same j bound ne fun y at_ eq => off (eq ▸ mine2 y at_)
    · rw [at_]
      refine Bucketed.turn (x := x) rest (fun j mem => ?_) fun j mem => ?_
      · obtain ⟨y, top, rfl⟩ := rest.head mem
        exact next y top (other y top)
      · obtain ⟨bound, ne⟩ := used2 j (List.mem_of_mem_tail mem)
        exact same j bound ne (tails j mem)
    · rw [Groups.used, List.map_append, List.mem_append, not_or] at out
      by_cases eq : j = slot x
      · rw [eq]
        exact gone word other
      · exact (same j bound eq fun y at_ eq => out.2 (eq ▸ mine2 y at_)).trans
          (empties j bound eq out.1 out.2)
  · have kept : bucketWord heap b (slot x) = bucketWord m b (slot x) := by
      refine stay fun ⟨word, other⟩ => ?_
      cases ys with
      | cons y ys => exact other y (by simp) (all y (by simp))
      | nil =>
        have some : xs ≠ [] := fun eq => bare ⟨eq, rfl⟩
        rw [last_append] at at_
        have at1 : a ∈ xs := at_ ▸ last_mem some _
        have at2 : a ∈ l :: Groups.nodes g1 := by
          rw [← word, first]
          exact last_near _ _
        have apart : (l :: Groups.nodes g1 ++ (xs ++ Groups.nodes g2)).Nodup := by
          simpa using fewer
        exact (List.nodup_append.mp apart).2.2 a at2 a (List.mem_append_left _ at1) rfl
    refine ⟨g1 ++ (slot x, xs ++ ys) :: g2, by simp [nodes], ?_, bucketed_append.mpr
      ⟨one.congr fun j mem => ?_, kept.trans first, by simpa using bare, fun y mem => all y ?_,
        ?_⟩, fun j bound free => ?_⟩
    · rwa [Groups.used, List.map_append, List.map_cons]
    · obtain ⟨bound, ne, off⟩ := used1 j mem
      refine same j bound ne fun y top hit => ?_
      cases ys with
      | nil => exact off (hit ▸ mine2 y top)
      | cons z ys =>
        obtain rfl : z = y := by simpa using top
        exact ne (hit.trans (all z (by simp)))
    · simp only [List.mem_append, List.mem_cons] at mem ⊢
      tauto
    · cases ys with
      | nil =>
        rw [List.append_nil, ← last_append, at_]
        rw [last_append] at rest
        refine Bucketed.turn (x := x) rest (fun j mem => ?_) fun j mem => ?_
        · obtain ⟨y, top, rfl⟩ := rest.head mem
          exact next y top (used2 _ (mine2 y top)).2
        · obtain ⟨bound, ne⟩ := used2 j (List.mem_of_mem_tail mem)
          exact same j bound ne (tails j mem)
      | cons y ys =>
        have ends : (xs ++ x :: y :: ys).getLastD ((Groups.nodes g1).getLastD l) =
            (xs ++ y :: ys).getLastD ((Groups.nodes g1).getLastD l) := by
          simp only [last_append, List.getLastD_cons]
        rw [ends] at rest
        refine rest.congr fun j mem => ?_
        obtain ⟨bound, ne⟩ := used2 j mem
        refine same j bound ne fun z at_ eq => ne ?_
        obtain rfl : y = z := by simpa using at_
        exact eq.trans (all y (by simp))
    · simp only [Groups.used, List.map_append, List.map_cons, List.mem_append, List.mem_cons,
        not_or] at free
      refine (same j bound free.2.1 fun y top hit => ?_).trans
        (empties j bound free.2.1 free.1 free.2.2)
      cases ys with
      | nil => exact free.2.2 (hit ▸ mine2 y top)
      | cons z ys =>
        obtain rfl : z = y := by simpa using top
        exact free.2.1 (hit.trans (all z (by simp)))

/-- The program has written the word at `a`, words of the array that belong to the removal, and
other memory. -/
theorem RowAt.removed (zone : LinkZone p l b n (hs ++ x :: fs))
    (row : RowAt m b l n slot (hs ++ x :: fs)) (inside : ∀ y, slot y < n)
    (at_ : hs.getLastD l = a) (changes : Changes S m heap)
    (off : ∀ q ∈ S, q = (a, 8) ∨
      ((∀ y ∈ l :: (hs ++ x :: fs), Apart q (y, 8)) ∧ Apart q (b, 8 * n)) ∨
      (q = bucketCell b (slot x) ∧ bucketWord m b (slot x) = a ∧
        ∀ y ∈ fs.head?, slot y ≠ slot x) ∨
      ∃ y ∈ fs.head?, slot y ≠ slot x ∧ q = bucketCell b (slot y))
    (link : readLE heap a 8 = readLE m x 8)
    (next : ∀ y ∈ fs.head?, slot y ≠ slot x → bucketWord heap b (slot y) = a)
    (gone : bucketWord m b (slot x) = a → (∀ y ∈ fs.head?, slot y ≠ slot x) →
      bucketWord heap b (slot x) = 0#64) : RowAt heap b l n slot (hs ++ fs) := by
  have near : a ∈ l :: (hs ++ x :: fs) := by
    have := last_near l hs
    rw [at_] at this
    simp only [List.mem_cons, List.mem_append] at this ⊢
    tauto
  have more (y : Word) (mem : y ∈ l :: (hs ++ fs)) : y ∈ l :: (hs ++ x :: fs) := by
    simp only [List.mem_cons, List.mem_append] at mem ⊢
    tauto
  refine row.cut (fun y _ => inside y) zone.once at_ link (fun y mem ne => ?_) next gone
    (fun no => ?_) fun i lt ne two => ?_
  · refine zone.link_kept changes (more y mem) fun q at' => ?_
    rcases off q at' with rfl | ⟨far, -⟩ | ⟨rfl, -⟩ | ⟨z, -, -, rfl⟩
    · exact .inl ⟨a, near, ne.symm, rfl⟩
    · exact .inr (.inr (far y (more y mem)))
    · exact .inr (.inl ⟨_, inside x, rfl⟩)
    · exact .inr (.inl ⟨_, inside z, rfl⟩)
  · refine zone.word_kept changes (inside x) fun q at' => ?_
    rcases off q at' with rfl | ⟨-, far⟩ | ⟨rfl, yes⟩ | ⟨z, -, other, rfl⟩
    · exact .inl ⟨a, near, rfl⟩
    · exact .inr (.inr far)
    · exact absurd yes no
    · exact .inr (.inl ⟨_, inside z, other, rfl⟩)
  · refine zone.word_kept changes lt fun q at' => ?_
    rcases off q at' with rfl | ⟨-, far⟩ | ⟨rfl, -⟩ | ⟨z, top, -, rfl⟩
    · exact .inl ⟨a, near, rfl⟩
    · exact .inr (.inr far)
    · exact .inr (.inl ⟨_, inside x, ne.symm, rfl⟩)
    · exact .inr (.inl ⟨_, inside z, (two z top).symm, rfl⟩)

end BtcLean.Impl.ISA.RV64.Chain
