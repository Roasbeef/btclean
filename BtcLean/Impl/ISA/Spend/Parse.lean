import BtcLean.Script.SigOps.Count

/-!
  # Complete Script tokenization

  Token.readAll stops both at the end of a script and at the first
  malformed push. Summing the encoded widths distinguishes the two
  outcomes without a second parser. This test says nothing about
  execution, minimal encodings or size limits.

  Checked claims:
  * An empty script parses.
  * A nonempty script parses exactly when its first token can be read
    and the suffix after that whole token also parses.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script

/-- The tokens returned by the independent reader account for every byte. -/
def Parses (bytes : List UInt8) : Prop :=
  ((Token.readAll bytes).map Token.byteSize).sum = bytes.length

/-- The empty script has no malformed token. -/
theorem parses_nil : Parses [] := by
  simp [Parses, Token.readAll]

/-- A script starting with an opcode parses exactly when that opcode
and its full operand can be read and the remaining script parses. -/
theorem parses_cons (op : UInt8) (tail : List UInt8) :
    Parses (op :: tail) ↔ ∃ token rest, Token.read op tail = some (token, rest) ∧ Parses rest := by
  cases h : Token.read op tail with
  | none => simp [Parses, Token.readAll_of_read_none h]
  | some pair =>
    obtain ⟨token, rest⟩ := pair
    have sum := (Token.read_consumes h).2.2.2
    simp only [Parses, Token.readAll_of_read_some h, List.map_cons, List.sum_cons,
      ← sum, Nat.add_right_inj, Option.some.injEq, Prod.mk.injEq]
    constructor
    · exact fun valid => ⟨_, _, ⟨rfl, rfl⟩, valid⟩
    · rintro ⟨_, _, ⟨rfl, rfl⟩, valid⟩
      exact valid

/-- At a live cursor in a complete suffix the independent reader
succeeds and leaves another complete suffix. -/
theorem Parses.read {bytes : List UInt8} {pos : Nat} (valid : Parses (bytes.drop pos))
    (lt : pos < bytes.length) :
    ∃ token rest, Token.read bytes[pos] (bytes.drop (pos + 1)) = some (token, rest) ∧
      Parses rest := by
  rw [List.drop_eq_getElem_cons lt, parses_cons] at valid
  exact valid

end BtcLean.Impl.ISA.Spend
