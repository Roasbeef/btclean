import BtcLean.Impl.ISA.Symbolic.Storage

/-!
  # The arithmetic of a hash round

  The specification of a hash function gives formulas for each round. A term
  is such a formula. It has a value for concrete words, and it can be
  computed on expressions. So one proof covers the formulas of every hash
  function.

  Checked claims:
  * Computing a term on expressions gives an expression for its value.
-/

namespace BtcLean.Impl.ISA.Symbolic

/-- A formula over the words of an argument list. -/
inductive Term where
  /-- An argument. -/
  | arg (i : Nat)
  /-- A constant. -/
  | const (c : Nat)
  /-- The sum modulo 2^32. -/
  | add (a b : Term)
  /-- The exclusive disjunction. -/
  | xor (a b : Term)
  /-- The conjunction. -/
  | and (a b : Term)
  /-- The disjunction. -/
  | or (a b : Term)
  /-- The complement. -/
  | not (a : Term)
  /-- The rotation to the right. -/
  | rotate (n : Nat) (a : Term)
  /-- The shift to the right. -/
  | shift (n : Nat) (a : Term)

namespace Term

/-- The value of a term. A missing argument is zero. -/
def value (args : List (BitVec 32)) : Term → BitVec 32
  | arg i => nth 0 i args
  | const c => BitVec.ofNat 32 c
  | add a b => a.value args + b.value args
  | xor a b => a.value args ^^^ b.value args
  | and a b => a.value args &&& b.value args
  | or a b => a.value args ||| b.value args
  | not a => ~~~a.value args
  | rotate n a => (a.value args).rotateRight n
  | shift n a => a.value args >>> n

/-- An expression for a term. -/
def run (t : Table) (args : List Expr) : Term → Result Expr
  | arg i => .ok (nth (.const 0) i args)
  | const c => .ok (.const c)
  | add a b => (a.run t args).bind fun x => (b.run t args).bind (t.add x)
  | xor a b => (a.run t args).bind fun x => (b.run t args).bind (t.bitwise Nat.xor x)
  | and a b => (a.run t args).bind fun x => (b.run t args).bind (t.bitwise Nat.land x)
  | or a b => (a.run t args).bind fun x => (b.run t args).bind (t.bitwise Nat.lor x)
  | not a => (a.run t args).bind (t.bitwise Nat.xor (.const Bits.ones))
  | rotate n a => (a.run t args).bind (t.turn n Bits.ones)
  | shift n a => (a.run t args).bind (t.turn n (Bits.ones >>> n))

/-- The low bits of a rotated word are the shifted word. -/
theorem shift_mask {n : Nat} (y : BitVec 32) (lt : n < 32) :
    BitVec.ofNat 32 (Bits.ones >>> n) &&& y.rotateRight n = y >>> n := by
  interval_cases n <;> simp only [Bits.ones] <;> bv_decide

/-- A term computed on expressions has the value of the term. -/
theorem run_den {t : Table} {A : Assignment} (ready : t.Ready) {args : List Expr} {f : Term} :
    ∀ {e : Expr}, f.run t args = .ok e → A.den t e = f.value (args.map (A.den t)) := by
  induction f with
  | arg i =>
    intro e h
    cases h
    change _ = nth 0 i (args.map (A.den t))
    induction args generalizing i with
    | nil => cases i <;> rfl
    | cons a rest ih =>
      cases i with
      | zero => rfl
      | succ i => exact ih i
  | const c =>
    intro e h
    cases h
    rfl
  | add a b left right =>
    intro e h
    obtain ⟨x, hx, h⟩ := Result.of_bind h
    obtain ⟨y, hy, h⟩ := Result.of_bind h
    rw [Assignment.den, Table.add_den ready h, value, ← left hx, ← right hy]
    rfl
  | xor a b left right =>
    intro e h
    obtain ⟨x, hx, h⟩ := Result.of_bind h
    obtain ⟨y, hy, h⟩ := Result.of_bind h
    rw [Assignment.den, Table.bitwise_den .xor h, value, ← left hx, ← right hy]
    rfl
  | and a b left right =>
    intro e h
    obtain ⟨x, hx, h⟩ := Result.of_bind h
    obtain ⟨y, hy, h⟩ := Result.of_bind h
    rw [Assignment.den, Table.bitwise_den .and h, value, ← left hx, ← right hy]
    rfl
  | or a b left right =>
    intro e h
    obtain ⟨x, hx, h⟩ := Result.of_bind h
    obtain ⟨y, hy, h⟩ := Result.of_bind h
    rw [Assignment.den, Table.bitwise_den .or h, value, ← left hx, ← right hy]
    rfl
  | not a ih =>
    intro e h
    obtain ⟨x, hx, h⟩ := Result.of_bind h
    rw [Assignment.den, Table.bitwise_den .xor h, value, ← ih hx]
    change BitVec.allOnes 32 ^^^ _ = _
    exact BitVec.allOnes_xor
  | rotate n a ih =>
    intro e h
    obtain ⟨x, hx, h⟩ := Result.of_bind h
    rw [Assignment.den, (Table.turn_den h).2, value, ← ih hx]
    change BitVec.allOnes 32 &&& _ = _
    exact BitVec.allOnes_and
  | shift n a ih =>
    intro e h
    obtain ⟨x, hx, h⟩ := Result.of_bind h
    obtain ⟨lt, den⟩ := Table.turn_den (free := A.free) h
    rw [Assignment.den, den, value, ← ih hx]
    exact shift_mask _ lt

end Term

/-- Repeat a computation for the elements of a list. -/
def Result.fold {α β : Type} (f : β → α → Result β) : List α → β → Result β
  | [], b => .ok b
  | a :: rest, b => (f b a).bind (fold f rest)

/-- If each step keeps a relation to a pure computation, the whole loop does. -/
theorem Result.fold_sound {α β γ : Type} {R : β → γ → Prop} {f : β → α → Result β}
    {g : γ → α → γ} (one : ∀ a b c b', R b c → f b a = .ok b' → R b' (g c a)) {l : List α} :
    ∀ {b c b'}, R b c → Result.fold f l b = .ok b' → R b' (l.foldl g c) := by
  induction l with
  | nil =>
    intro b c b' h eq
    cases eq
    exact h
  | cons a rest ih =>
    intro b c b' h eq
    obtain ⟨d, first, rest⟩ := Result.of_bind eq
    exact ih (one a b c d h first) rest

end BtcLean.Impl.ISA.Symbolic
