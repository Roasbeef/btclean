import BtcLean.Impl.ISA.X86.Wide.Status

/-!
  # Symbolic condition flags

  The checker knows the flags of an operation on known numbers, and those of a
  difference of equal words. The other flags are unknown.

  Checked claims:
  * A condition that the description decides has this value on the machine.
-/

namespace BtcLean.Impl.ISA.X86.Reflect

/-- What is known about the flags. -/
inductive Marks where
  /-- Nothing. -/
  | none
  /-- The zero flag. -/
  | zero (z : Bool)
  /-- All four flags. -/
  | full (carry zero sign overflow : Bool)
  deriving Repr, Inhabited, Lean.ToExpr

namespace Marks

/-- The flags fit the description. -/
def Holds (f : Flags) : Marks → Prop
  | none => True
  | zero z => f.zero = some z
  | full c z s o => f = .full c z s o

/-- The value of a condition, if it is known. -/
def test (cc : Nat) : Marks → Option Bool
  | none => .none
  | zero z => match cc with
    | 4 => some z
    | 5 => some (!z)
    | _ => .none
  | full c z s o => (Flags.full c z s o).test cc

/-- The description of a computed status. -/
def of (s : Wide.Status) : Marks := .full s.carry s.zero s.sign s.overflow

/-- The second description follows from the first. -/
def fits : Marks → Marks → Bool
  | _, none => true
  | zero a, zero b => a == b
  | full c z s o, full c' z' s' o' => c == c' && z == z' && s == s' && o == o'
  | _, _ => false

variable {f : Flags} {m m' : Marks} {cc : Nat} {b : Bool}

/-- A computed status fits its description. -/
theorem of_holds (s : Wide.Status) : (of s).Holds s.record := rfl

/-- A decided condition has its value on the machine. -/
theorem test_holds (h : m.Holds f) (eq : m.test cc = some b) : f.test cc = some b := by
  cases m with
  | none => contradiction
  | zero z =>
    unfold test at eq
    dsimp only at eq
    split at eq
    · exact h.trans eq
    · cases eq
      change f.zero.map _ = _
      rw [h]
      rfl
    · contradiction
  | full c z s o =>
    rw [h]
    exact eq

/-- A weaker description fits the same flags. -/
theorem fits_holds (eq : m.fits m' = true) (h : m.Holds f) : m'.Holds f := by
  unfold fits at eq
  split at eq
  · trivial
  · rwa [← eq_of_beq eq]
  · simp only [Bool.and_eq_true, beq_iff_eq] at eq
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := eq
    exact h
  · contradiction

end Marks

end BtcLean.Impl.ISA.X86.Reflect
