import Mathlib.Tactic.Common

/-!
  # Reading an instruction from a byte sequence

  A field of an instruction consumes bytes from the front of a list. An
  x86-64 instruction has no length field. Its length is the number of bytes
  that its fields consume.

  Checked claims:
  * `Local`: a parser that succeeds has the same result for every sequence
    that starts with the bytes that it consumed. The rules at the end give
    this property for composed parsers.
-/

namespace BtcLean.Impl.ISA.X86.Wide

/-- A parser returns a result and the remaining bytes. -/
abbrev Parser := StateT (List (BitVec 8)) Option

/-- One byte. -/
def byte : Parser Nat
  | [] => none
  | x :: xs => some (x.toNat, xs)

/-- A little-endian number of `k` bytes. -/
def little : Nat → Parser Nat
  | 0 => pure 0
  | k + 1 => do
    let low ← byte
    return low + 256 * (← little k)

/-- A little-endian number of `k` bytes with its sign extended to 64 bits. -/
def signed (k : Nat) : Parser (BitVec 64) := do
  return (BitVec.ofNat (8 * k) (← little k)).signExtend 64

/-- Go on only if the condition holds. -/
def check (c : Bool) : Parser Unit := if c then pure () else failure

/-- The result depends only on the consumed bytes. -/
def Local {α : Type} (p : Parser α) : Prop :=
  ∀ bytes a rest, p bytes = some (a, rest) →
    ∃ front, bytes = front ++ rest ∧ ∀ more, p (front ++ more) = some (a, more)

variable {α β : Type}

/-- A parser that reads nothing. -/
theorem Local.pure (a : α) : Local (pure a : Parser α) := by
  intro bytes b rest h
  cases h
  exact ⟨[], rfl, fun _ => rfl⟩

/-- A parser that always fails. -/
theorem Local.failure : Local (failure : Parser α) := fun _ _ _ h => by cases h

/-- One byte. -/
theorem Local.byte : Local byte := by
  intro bytes a rest h
  cases bytes with
  | nil => cases h
  | cons x xs =>
    cases h
    exact ⟨[x], rfl, fun _ => rfl⟩

/-- Two parsers in sequence. -/
theorem Local.bind {p : Parser α} {f : α → Parser β} (h : Local p) (k : ∀ a, Local (f a)) :
    Local (p >>= f) := by
  intro bytes b rest run
  change (p bytes).bind (fun x => f x.1 x.2) = _ at run
  obtain ⟨⟨a, middle⟩, one, two⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨front, rfl, first⟩ := h _ _ _ one
  obtain ⟨back, rfl, second⟩ := k a _ _ _ two
  refine ⟨front ++ back, (List.append_assoc ..).symm, fun more => ?_⟩
  change (p _).bind (fun x => f x.1 x.2) = _
  rw [List.append_assoc, first]
  exact second more

/-- A condition. -/
theorem Local.check (c : Bool) : Local (check c) := by
  cases c
  · exact .failure
  · exact .pure ()

/-- A little-endian number. -/
theorem Local.little (k : Nat) : Local (little k) := by
  induction k with
  | zero => exact .pure 0
  | succ k ih => exact .bind .byte fun _ => .bind ih fun _ => .pure _

/-- A signed number. -/
theorem Local.signed (k : Nat) : Local (signed k) := .bind (.little k) fun _ => .pure _

/-- Two sequences with the same consumed front have the same result. -/
theorem Local.unique {p : Parser α} (h : Local p) {bytes other : List (BitVec 8)} {a b : α}
    {more : List (BitVec 8)} (one : p bytes = some (a, [])) (two : p other = some (b, []))
    (front : bytes = other ++ more) : a = b ∧ bytes = other := by
  obtain ⟨own, eq, all⟩ := h _ _ _ two
  rw [List.append_nil] at eq
  subst eq
  rw [front, all more] at one
  cases one
  exact ⟨rfl, by rw [front, List.append_nil]⟩

end BtcLean.Impl.ISA.X86.Wide
