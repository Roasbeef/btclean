import BtcLean.Impl.ISA.Tape.Operation

/-!
  # The operations that a symbolic run wrote down

  Checked claims:
  * A new operation has the number that the log assigns to it, and earlier words stay the same.
-/

namespace BtcLean.Impl.ISA.Tape

open BtcLean.Impl.Btcd.RiscV (Word)

/-- The operations of a run, the last one first. -/
structure Log where
  /-- The operations. -/
  ops : List Operation
  /-- The number of inputs and operations. -/
  size : Nat
  deriving Repr, Inhabited, Lean.ToExpr

namespace Log

/-- The words of a log. -/
def words (F : Calls) (inputs : List Word) (t : Log) : List Word := Tape.words F inputs t.ops

/-- The size is correct. -/
def Sound (inputs : List Word) (t : Log) : Prop := t.size = inputs.length + t.ops.length

/-- Write down an operation. -/
def write (t : Log) (op : Operation) : Log := ⟨op :: t.ops, t.size + 1⟩

/-- Continue with a log and another result. -/
def next {α β : Type} (r : Log × α) (f : Log → α → β) : β := match r with
  | (t, x) => f t x

/-- One log continues another one. -/
def Extends (F : Calls) (inputs : List Word) (t t' : Log) : Prop :=
  ∀ i x, pick (t.words F inputs) i = some x → pick (t'.words F inputs) i = some x

/-- The second log starts with the operations of the first one. -/
def Grows (t t' : Log) : Prop :=
  ∃ ops, t'.ops = ops ++ t.ops ∧ t'.size = ops.length + t.size

variable {F : Calls} {inputs : List Word} {t t' t'' : Log} {op : Operation} {x : Word}

theorem Extends.refl : Extends F inputs t t := fun _ _ => id

theorem Extends.trans (one : Extends F inputs t t') (two : Extends F inputs t' t'') :
    Extends F inputs t t'' := fun i x h => two i x (one i x h)

theorem words_length : (t.words F inputs).length = inputs.length + t.ops.length := by
  unfold words
  induction t.ops with
  | nil => rfl
  | cons op rest ih =>
    rw [Tape.words, List.length_cons, ih, List.length_cons]
    rfl

theorem write_extends : Extends F inputs t (t.write op) := fun _ _ => pick_cons

theorem Sound.write (h : t.Sound inputs) : (t.write op).Sound inputs := by
  unfold Sound at h ⊢
  rw [Log.write, h, List.length_cons]
  rfl

/-- The new word. -/
theorem write_last (h : t.Sound inputs) (value : op.value F (t.words F inputs) = some x) :
    pick ((t.write op).words F inputs) t.size = some x := by
  unfold words Log.write
  rw [Tape.words]
  change pick ((op.value F (t.words F inputs)).getD 0 :: t.words F inputs) t.size = _
  rw [value, h, ← words_length (F := F)]
  exact pick_last

theorem Grows.refl : t.Grows t := ⟨[], rfl, (Nat.zero_add _).symm⟩

theorem Grows.trans : t.Grows t' → t'.Grows t'' → t.Grows t''
  | ⟨xs, one, size⟩, ⟨ys, two, size'⟩ => ⟨ys ++ xs, by rw [two, one, List.append_assoc],
    by rw [size', size, List.length_append, Nat.add_assoc]⟩

theorem write_grows : t.Grows (t.write op) := ⟨[op], rfl, Nat.add_comm _ _⟩

/-- The steps of a computation. -/
theorem Grows.next {α β : Type} {r : Log × α} {f : Log → α → Log × β} (one : t.Grows r.1)
    (two : r.1.Grows (f r.1 r.2).1) : t.Grows (Log.next r f).1 := one.trans two

/-- A longer log has all words of the shorter one. -/
theorem Grows.extends (h : t.Grows t') : t.Extends F inputs t' := by
  obtain ⟨ops, eq, -⟩ := h
  unfold Extends words
  rw [eq]
  clear eq
  induction ops with
  | nil => exact fun _ _ => id
  | cons op ops ih => exact fun i x found => pick_cons (ih i x found)

/-- Its size is correct, too. -/
theorem Grows.sound (h : t.Grows t') (sound : t.Sound inputs) : t'.Sound inputs := by
  obtain ⟨ops, eq, size⟩ := h
  unfold Sound at sound ⊢
  rw [size, eq, sound, List.length_append]
  omega

end Log

end BtcLean.Impl.ISA.Tape
