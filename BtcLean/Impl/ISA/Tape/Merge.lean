import BtcLean.Impl.ISA.Tape.Storage

/-!
  # The state after a branch over a few instructions

  A branch depends on a word of the run. The symbolic run follows both ways to the point where
  they meet. Then it chooses the contents of each register and of each part of the memory.

  Checked claims:
  * The merged description fits the state after the way that the machine takes.
-/

namespace BtcLean.Impl.ISA.Tape

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Reflect (nth Shape)

/-- The first alternative if a word is not zero, and the second one otherwise. -/
def side {α : Type} (z : Word) (a b : α) : α := match z == 0 with
  | true => b
  | false => a

/-- Combine two lists and continue the log. -/
def zip {α : Type} (f : Log → α → α → Log × α) : Log → List α → List α → Log × List α
  | t, a :: as, b :: bs => Log.next (f t a b) fun t c => Log.next (zip f t as bs) fun t cs =>
      (t, c :: cs)
  | t, _, _ => (t, [])

/-- Choose the contents. -/
def Content.merge (t : Log) (i : Nat) (a b : Content) : Log × Content := match a.beq b with
  | true => (t, a)
  | false => match a.operand, b.operand with
    | some x, some y => record t (.choose (.node i) x y)
    | _, _ => (t, .top)

/-- Choose the contents of eight bytes with equal parts. -/
def Slot.choose (t : Log) (i : Nat) (a b : Slot) : Log × Slot := match a.width.beq b.width with
  | true => Log.next (zip (Content.merge · i) t a.parts b.parts) fun t parts =>
      (t, ⟨a.width, parts⟩)
  | false => (t, .unknown)

/-- The number of bytes of the parts that are known. -/
def Slot.grain (s : Slot) : Nat := match s.parts with
  | [.low _] => 4
  | _ => s.width

/-- Divide the bytes into two halves. -/
def Slot.halves (t : Log) (s : Slot) : Log × Slot := match s.width.beq 4 with
  | true => (t, s)
  | false => Log.next (s.divide t 4 2) fun t parts => (t, ⟨4, parts⟩)

/-- Choose the contents of eight bytes. -/
def Slot.merge (t : Log) (i : Nat) (a b : Slot) : Log × Slot :=
  match (a.grain.beq 4 || b.grain.beq 4) && !(a.width.beq 4 && b.width.beq 4) with
  | true => Log.next (a.halves t) fun t a => Log.next (b.halves t) fun t b => a.choose t i b
  | false => a.choose t i b

/-- Choose the contents of the memory. -/
def Slots.merge (t : Log) (i : Nat) (a b : Slots) : Log × Slots :=
  zip (zip (Slot.merge · i)) t a b

variable {W : World} {t t' : Log} {i : Nat} {a b : Content} {z w : Word} {shapes : List Shape}
  {m : Memory}

section

variable {α β : Type} {f : Log → α → α → Log × α}

theorem zip_grows (grow : ∀ (t : Log) (a b : α), t.Grows (f t a b).1) (t : Log)
    (as bs : List α) : t.Grows (zip f t as bs).1 := by
  induction as generalizing t bs with
  | nil => exact .refl
  | cons a as ih =>
    cases bs with
    | nil => exact .refl
    | cons b bs => exact .next (grow t a b) (.next (ih _ bs) .refl)

/-- The word `i` of a log. -/
structure Knows (W : World) (t : Log) (i : Nat) (z : Word) : Prop where
  /-- The size of the log is correct. -/
  sound : t.Sound W.inputs
  /-- The word has this value. -/
  word : pick (t.words W.calls W.inputs) i = some z

theorem Knows.later (h : Knows W t i z) (more : t.Grows t') : Knows W t' i z :=
  ⟨more.sound h.sound, more.extends _ _ h.word⟩

/-- The elements of a combined list. -/
theorem zip_holds {d : α} {P : Log → β → α → Prop} (top : ∀ t b, P t b d)
    (grow : ∀ (t : Log) (a b : α), t.Grows (f t a b).1)
    (later : ∀ (t t' : Log) (b : β) (a : α), t.Grows t' → P t b a → P t' b a)
    (one : ∀ (t : Log) (a a' : α) (b : β), Knows W t i z → P t b (side z a a') →
      P (f t a a').1 b (f t a a').2) :
    ∀ (as bs : List α) (t : Log) (j : Nat) (b : β), Knows W t i z →
      P t b (side z (nth d j as) (nth d j bs)) → P (zip f t as bs).1 b (nth d j (zip f t as bs).2)
  | [], _, _, j, _, _, _ => by
    have : nth d j [] = d := by cases j <;> rfl
    change P _ _ (nth d j [])
    rw [this]
    exact top _ _
  | _ :: _, [], _, j, _, _, _ => by
    have : nth d j [] = d := by cases j <;> rfl
    change P _ _ (nth d j [])
    rw [this]
    exact top _ _
  | a :: as, a' :: bs, t, j, b, known, h => by
    have known' := known.later (grow t a a')
    cases j with
    | zero => exact later _ _ _ _ (zip_grows grow _ as bs) (one t a a' b known h)
    | succ j =>
      exact zip_holds top grow later one as bs _ j b known' (later _ _ _ _ (grow t a a') h)

end

theorem Content.merge_grows : t.Grows (a.merge t i b).1 := by
  unfold merge
  repeat' split
  all_goals first | exact .refl | exact record_grows

/-- The chosen contents describe the word. -/
theorem Content.merge_holds (known : Knows W t i z) (h : (side z a b).Holds W t w) :
    (a.merge t i b).2.Holds W (a.merge t i b).1 w := by
  unfold merge
  split
  · rename_i same
    rw [← eq_of_beq same] at h
    unfold side at h
    split at h <;> exact h
  · split
    · rename_i x y hx hy
      refine (record_gives known.sound ?_).holds
      rw [Operation.value]
      rw [show Operand.value _ (.node i) = some z from known.word]
      dsimp only
      unfold side at h
      split at h
      · rename_i zero
        rw [zero]
        exact operand_value hy h
      · rename_i zero
        rw [zero]
        exact operand_value hx h
    · trivial

theorem Slot.choose_grows {a b : Slot} : t.Grows (a.choose t i b).1 := by
  unfold choose
  split
  · exact .next (zip_grows (fun _ _ _ => Content.merge_grows) _ _ _) .refl
  · exact .refl

theorem Slot.halves_grows {a : Slot} : t.Grows (a.halves t).1 := by
  unfold halves
  split
  · exact .refl
  · exact .next divide_grows .refl

theorem Slot.merge_grows {a b : Slot} : t.Grows (a.merge t i b).1 := by
  unfold merge
  split
  · exact .next halves_grows (.next halves_grows choose_grows)
  · exact choose_grows

/-- The two halves describe the bytes. -/
theorem Slot.halves_holds {a : Slot} (sound : t.Sound W.inputs) (h : a.Holds W t w) :
    (a.halves t).2.Holds W (a.halves t).1 w := by
  unfold halves
  split
  · exact h
  · obtain ⟨-, -, -, parts⟩ := divide_gives (width := 4) (n := 2) sound h (by decide) (by decide)
    unfold Log.next
    refine ⟨show 0 < 4 by decide, fun j lt => ?_⟩
    change 4 * j + 4 ≤ 8 at lt
    exact parts j (by omega)

/-- The chosen parts describe the bytes. -/
theorem Slot.choose_holds {a b : Slot} (known : Knows W t i z) (h : (side z a b).Holds W t w) :
    (a.choose t i b).2.Holds W (a.choose t i b).1 w := by
  unfold choose
  split
  · rename_i same
    have same := Nat.eq_of_beq_eq_true same
    have pos : 0 < a.width := by
      have := h.1
      unfold side at this
      split at this
      · rwa [same]
      · exact this
    refine ⟨pos, fun j lt => ?_⟩
    change a.width * j + a.width ≤ 8 at lt
    refine zip_holds (d := Content.top) (P := fun t w c => c.Holds W t w)
      (fun _ _ => trivial)
      (fun _ _ _ => Content.merge_grows) (fun _ _ _ _ more h => h.later more.extends)
      (fun _ _ _ _ => Content.merge_holds) _ _ _ _ _ known ?_
    unfold side at h ⊢
    split at h
    · have := h.2 j (same ▸ lt)
      rwa [← same] at this
    · exact h.2 j lt
  · exact Slots.unknown_holds

/-- The chosen parts describe the bytes. -/
theorem Slot.merge_holds {a b : Slot} (known : Knows W t i z) (h : (side z a b).Holds W t w) :
    (a.merge t i b).2.Holds W (a.merge t i b).1 w := by
  unfold merge
  split
  · have one : t.Grows (a.halves t).1 := halves_grows
    have two : (a.halves t).1.Grows (b.halves (a.halves t).1).1 := halves_grows
    refine choose_holds ((known.later one).later two) ?_
    unfold side at h ⊢
    split at h
    · exact halves_holds (one.sound known.sound) (h.later one.extends)
    · exact (halves_holds known.sound h).later two.extends
  · exact choose_holds known h

theorem Slots.merge_grows {a b : Slots} : t.Grows (a.merge t i b).1 :=
  zip_grows (zip_grows fun _ _ _ => Slot.merge_grows) _ _ _

/-- The chosen slots describe the memory. -/
theorem Slots.merge_holds {a b : Slots} (known : Knows W t i z)
    (h : (side z a b).Holds W t shapes m) :
    (a.merge t i b).2.Holds W (a.merge t i b).1 shapes m := by
  intro k s range j inside
  refine zip_holds (d := []) (P := fun t (w : Nat → Option Word) (row : List Slot) =>
    ∀ j x, w j = some x → (nth .unknown j row).Holds W t x) ?_ (zip_grows fun _ _ _ =>
    Slot.merge_grows) (fun t t' w row more h j x eq => ?_) ?_ a b t k
    (fun j => if 8 * j < s.size then some (readLE (s.view W.place m) (BitVec.ofNat 64 (8 * j)) 8)
      else none) known ?_ j _ (ite_eq_left inside)
  · intro t b j x _
    have : nth Slot.unknown j [] = .unknown := by cases j <;> rfl
    rw [this]
    exact unknown_holds
  · exact Slot.Holds.later (s := nth .unknown j row) (h j x eq) more.extends
  · intro t row row' b known h j x eq
    refine zip_holds (d := .unknown) (P := fun t w (c : Slot) => c.Holds W t w)
      (fun _ _ => unknown_holds)
      (fun _ _ _ => Slot.merge_grows) (fun _ _ _ _ more h => h.later more.extends)
      (fun _ _ _ _ => Slot.merge_holds) _ _ _ _ _ known ?_
    have := h j x eq
    unfold side at this ⊢
    split at this <;> exact this
  · intro j x eq
    split at eq
    · cases eq
      unfold side at h ⊢
      split at h <;> exact h k s range j ‹_›
    · contradiction

end BtcLean.Impl.ISA.Tape
