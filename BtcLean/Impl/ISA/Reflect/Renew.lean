import BtcLean.Impl.ISA.Reflect.Storage

/-!
  # The next iteration of a loop

  A description of the state at the head of a loop uses free words and base
  addresses. The next iteration has the same description with other words and
  addresses. `pull` translates a description for the new iteration into one
  for the old iteration. The words 1, 2, and so on become given expressions,
  and the bases move by given distances. One memory range can be new in each
  iteration, such as the block of a message.

  Checked claims:

  * if the translated description holds for the old iteration, the original
    one holds for the new iteration
-/

namespace BtcLean.Impl.ISA.Reflect

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)

/-- The names 1 to `n` are free. -/
def Table.opens (t : Table) (n : Nat) : Bool := (List.range n).all fun k =>
  match t.look (k + 1) with
  | .input => true
  | _ => false

/-- The words and addresses of the next iteration. Words without an expression take the
values of `fresh`. -/
def Assignment.renew (A : Assignment) (t : Table) (shift : List Nat) (news : List Expr)
    (fresh : Nat → BitVec 32) : Assignment where
  free k := if 0 < k ∧ k ≤ news.length then A.den t (nth (.const 0) (k - 1) news) else fresh k
  base b := match b with
    | 0 => 0
    | b + 1 => A.base (b + 1) + BitVec.ofNat 64 (nth 0 (b + 1) shift)
  origin := rfl

variable {t : Table} {A : Assignment} {shift : List Nat} {news : List Expr}
  {fresh : Nat → BitVec 32} {w : Word}

private theorem free_name {k : Nat} (opens : t.opens news.length = true) (pos : 0 < k)
    (le : k ≤ news.length) : t.value (A.renew t shift news fresh).free k =
      A.den t (nth (.const 0) (k - 1) news) := by
  rw [Table.value_free pos]
  · exact ite_eq_left ⟨pos, le⟩
  rw [Table.opens, List.all_eq_true] at opens
  have h := opens (k - 1) (List.mem_range.mpr (by omega))
  rw [show k - 1 + 1 = k by omega] at h
  split at h
  · assumption
  · contradiction

/-- The expression for a sum that consists of one name. -/
def Expr.pick (n : Nat) : Nat → List Expr → Option Expr
  | _, [] => none
  | k, e :: es => match n.beq (1 <<< (64 * k)) with
    | true => some e
    | false => pick n (k + 1) es

private theorem pick_nth {n : Nat} {e : Expr} : ∀ {k : Nat} {es : List Expr},
    Expr.pick n k es = some e →
      ∃ i, i < es.length ∧ n = 1 <<< (64 * (k + i)) ∧ nth (.const 0) i es = e
  | _, [], h => by contradiction
  | k, a :: es, h => by
    unfold Expr.pick at h
    split at h
    · cases h
      exact ⟨0, by simp, Nat.eq_of_beq_eq_true ‹_›, rfl⟩
    · obtain ⟨i, lt, eq, at_⟩ := pick_nth h
      exact ⟨i + 1, by simpa using lt, by rw [eq]; congr 2; omega, at_⟩

/-- Translate a word for the old iteration. Only constants and single names are supported. -/
def Expr.pull (news : List Expr) : Expr → Option Expr
  | .sum n => match Nat.blt n 0x10000000000000000 with
    | true => some (.sum n)
    | false => pick n 1 news
  | .bits (.leaf c) => some (.bits (.leaf c))
  | .bits _ => none

private theorem pull_den {e e' : Expr} (opens : t.opens news.length = true)
    (room : news.length < capacity) (h : e.pull news = some e') :
    (A.renew t shift news fresh).den t e = A.den t e' := by
  unfold Expr.pull at h
  split at h
  · rename_i n
    split at h
    · cases h
      have small := Nat.blt_eq.mp ‹Nat.blt n _ = true›
      simp only [Assignment.den, Expr.den, sumValue]
      rw [show capacity = 1023 + 1 from rfl, laneSum_small small, laneSum_small small,
        Table.value_zero, Table.value_zero]
    · obtain ⟨i, lt, rfl, at_⟩ := pick_nth h
      simp only [Assignment.den, Expr.den, sumValue]
      rw [laneSum_unit (by omega), Nat.zero_add, free_name opens (by omega) (by omega),
        show 1 + i - 1 = i by omega, at_]
      rfl
  · cases h
    rfl
  · contradiction

/-- Translate a register value for the old iteration. -/
def Value.pull (shift : List Nat) (news : List Expr) : Value → Option Value
  | .top => some .top
  | .word m e => match e.pull news with
    | some e => some (.word m e)
    | none => none
  | .addr b off => some (.addr b ((off + nth 0 b shift) % 0x10000000000000000))

private theorem base_renew (first : nth 0 0 shift = 0) (b : Nat) :
    (A.renew t shift news fresh).base b = A.base b + BitVec.ofNat 64 (nth 0 b shift) := by
  cases b with
  | zero =>
    rw [first, A.origin]
    rfl
  | succ b => rfl

/-- The translated value holds for the old iteration if the original one holds for the new
iteration, and conversely. -/
theorem Value.pull_holds {v v' : Value} (opens : t.opens news.length = true)
    (room : news.length < capacity) (first : nth 0 0 shift = 0)
    (h : v.pull shift news = some v') (held : v'.Holds t A w) :
    v.Holds t (A.renew t shift news fresh) w := by
  cases v with
  | top => trivial
  | word m e =>
    unfold Value.pull at h
    dsimp only at h
    split at h
    · rename_i e' eq
      cases h
      rw [Value.Holds, pull_den opens room eq]
      exact held
    · contradiction
  | addr b off =>
    cases h
    rw [Value.Holds] at held ⊢
    have wrap (n : Nat) : BitVec.ofNat 64 (n % 0x10000000000000000) = BitVec.ofNat 64 n :=
      BitVec.eq_of_toNat_eq (by simp)
    rw [held, base_renew first, wrap, BitVec.ofNat_add, BitVec.add_assoc,
      BitVec.add_comm (BitVec.ofNat 64 off)]

/-- Translate four bytes for the old iteration. -/
def Half.pull (news : List Expr) : Half → Option Half
  | .none => .some .none
  | .some e => match e.pull news with
    | .some e => .some (.some e)
    | .none => .none
  | .part _ _ => .none

private theorem Half.pull_holds {h h' : Half} {x : BitVec 32} (opens : t.opens news.length = true)
    (room : news.length < capacity) (eq : h.pull news = .some h') (held : h'.Holds t A x) :
    h.Holds t (A.renew t shift news fresh) x := by
  cases h with
  | none => trivial
  | some e =>
    unfold Half.pull at eq
    dsimp only at eq
    split at eq
    · cases eq
      rw [Half.Holds, pull_den opens room ‹_›]
      exact held
    · contradiction
  | part m b => contradiction

/-- Translate eight bytes for the old iteration. -/
def Cell.pull (shift : List Nat) (news : List Expr) : Cell → Option Cell
  | .whole v => match v.pull shift news with
    | some v => some (.whole v)
    | none => none
  | .pair l h => match l.pull news, h.pull news with
    | some l, some h => some (.pair l h)
    | _, _ => none

/-- The translated cell holds for the old iteration if the original one holds for the new
iteration. -/
theorem Cell.pull_holds {c c' : Cell} (opens : t.opens news.length = true)
    (room : news.length < capacity) (first : nth 0 0 shift = 0)
    (eq : c.pull shift news = some c') (held : c'.Holds t A w) :
    c.Holds t (A.renew t shift news fresh) w := by
  cases c with
  | whole v =>
    unfold Cell.pull at eq
    dsimp only at eq
    split at eq
    · cases eq
      exact Value.pull_holds opens room first ‹_› held
    · contradiction
  | pair l h =>
    unfold Cell.pull at eq
    dsimp only at eq
    split at eq
    · cases eq
      exact ⟨Half.pull_holds opens room ‹_› held.1, Half.pull_holds opens room ‹_› held.2⟩
    · contradiction

/-- Translate each element of a list. -/
def pullAll {α : Type} (f : α → Option α) : List α → Option (List α)
  | [] => some []
  | a :: rest => match f a, pullAll f rest with
    | some a, some rest => some (a :: rest)
    | _, _ => none

/-- An element of a translated list is the translation of the element. -/
theorem pullAll_nth {α : Type} {f : α → Option α} (d : α) :
    ∀ {l l' : List α}, pullAll f l = some l' → ∀ j,
      f (nth d j l) = some (nth d j l') ∨ nth d j l = d
  | [], _, _, j => .inr (by cases j <;> rfl)
  | a :: rest, _, h, j => by
    unfold pullAll at h
    split at h
    · cases h
      cases j with
      | zero => exact .inl ‹_›
      | succ j => exact pullAll_nth d ‹_› j
    · contradiction

/-- Translate the cells of all ranges except one. -/
def Cells.pull (shift : List Nat) (news : List Expr) : Nat → Cells → Option Cells
  | _, [] => some []
  | 0, _ :: rest => match pullAll (pullAll (Cell.pull shift news)) rest with
    | some rest => some ([] :: rest)
    | none => none
  | skip + 1, row :: rest =>
    match pullAll (Cell.pull shift news) row, pull shift news skip rest with
    | some row, some rest => some (row :: rest)
    | _, _ => none

private theorem Cells.pull_nth : ∀ {skip : Nat} {cells cells' : Cells},
    Cells.pull shift news skip cells = some cells' → ∀ i, i ≠ skip →
      pullAll (Cell.pull shift news) (nth [] i cells) = some (nth [] i cells') ∨
        nth [] i cells = []
  | _, [], _, _, i, _ => .inr (by cases i <;> rfl)
  | 0, _ :: rest, _, h, i, ne => by
    unfold Cells.pull at h
    split at h
    · cases h
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ne
      exact pullAll_nth [] ‹_› i
    · contradiction
  | skip + 1, row :: rest, _, h, i, ne => by
    unfold Cells.pull at h
    split at h
    · cases h
      cases i with
      | zero => exact .inl ‹_›
      | succ i => exact Cells.pull_nth ‹_› i (by omega)
    · contradiction

/-- All ranges except one keep their addresses. -/
def stays (shift : List Nat) (skip : Nat) (shapes : List Shape) : Bool :=
  (List.range shapes.length).all fun i => i.beq skip ||
    (nth 0 (nth default i shapes).base shift).beq 0

private theorem nth_getElem {α : Type} (d : α) : ∀ {l : List α} {i : Nat} {a : α},
    l[i]? = some a → nth d i l = a
  | [], i, _, h => by simp at h
  | b :: rest, 0, _, h => by simpa [nth] using h
  | b :: rest, i + 1, _, h => nth_getElem d (l := rest) (by simpa using h)

/-- A range that keeps its address starts at the same place in the next iteration. -/
theorem start_renew {shapes : List Shape} {skip i : Nat} {s : Shape} (first : nth 0 0 shift = 0)
    (keep : stays shift skip shapes = true) (at_ : shapes[i]? = some s) (ne : i ≠ skip) :
    s.start (A.renew t shift news fresh) = s.start A := by
  rw [stays, List.all_eq_true] at keep
  have lt : i < shapes.length := (List.getElem?_eq_some_iff.mp at_).1
  have h := keep i (List.mem_range.mpr lt)
  rw [Bool.or_eq_true, nth_getElem default at_] at h
  rcases h with same | zero
  · exact absurd (Nat.eq_of_beq_eq_true same) ne
  · rw [Shape.start, Shape.start, base_renew first, Nat.eq_of_beq_eq_true zero]
    simp

/-- The original cells hold in the new iteration if the translated ones hold in the old
iteration and the new range has its contents. -/
theorem Cells.pull_holds {shapes : List Shape} {skip : Nat} {cells cells' : Cells} {m : Memory}
    (opens : t.opens news.length = true) (room : news.length < capacity)
    (first : nth 0 0 shift = 0) (keep : stays shift skip shapes = true)
    (eq : cells.pull shift news skip = some cells') (held : cells'.Holds t A shapes m)
    (new : ∀ s, shapes[skip]? = some s → ∀ j, 8 * j < s.size →
      (nth unknown j (nth [] skip cells)).Holds t (A.renew t shift news fresh)
        (readLE (s.view (A.renew t shift news fresh) m) (BitVec.ofNat 64 (8 * j)) 8)) :
    cells.Holds t (A.renew t shift news fresh) shapes m := by
  intro i s at_ j inside
  by_cases ne : i = skip
  · subst ne
    exact new s at_ j inside
  · have old := held i s at_ j inside
    have view : s.view (A.renew t shift news fresh) m = s.view A m := by
      unfold Shape.view
      rw [start_renew first keep at_ ne]
    rw [view]
    rcases Cells.pull_nth eq i ne with row | none
    · rcases pullAll_nth unknown row j with cell | none
      · exact Cell.pull_holds opens room first cell old
      · rw [none]
        trivial
    · rw [none, show nth unknown j ([] : List Cell) = unknown by cases j <;> rfl]
      trivial

end BtcLean.Impl.ISA.Reflect
