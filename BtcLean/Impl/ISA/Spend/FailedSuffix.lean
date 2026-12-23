import BtcLean.Impl.ISA.Spend.PushSequence
import BtcLean.Impl.ISA.Spend.PushOnly
import BtcLean.Script.Interpreter.Properties

/-!
  # Complete tokens before a failed unlocking read

  The independent reader stops at the first failed token. Its output
  list alone cannot distinguish a complete script from one followed
  by a truncated push. Keep the byte count as well as the token list.

  Checked claims:
  * Appending bytes to a complete script preserves all its token reads.
  * An incomplete next token changes completeness and push-only status
    while leaving the preceding list of tokens unchanged.
  * A malformed script has no successful tokens exactly when the first
    read fails.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script

variable {bytes tail : List UInt8} {tokens : List Token} {op : UInt8}

/-- Appending a suffix to a complete script appends exactly the tokens
read from that suffix to the original token list. -/
theorem Parses.readAll_append (complete : Parses bytes) (more : List UInt8) :
    Token.readAll (bytes ++ more) = Token.readAll bytes ++ Token.readAll more := by
  induction bytes using (measure (List.length (α := UInt8))).wf.induction with
  | h bytes ih =>
  cases bytes with
  | nil => simp [Token.readAll]
  | cons first rest =>
    obtain ⟨token, after, read, valid⟩ := (parses_cons ..).mp complete
    rw [List.cons_append, Token.readAll_of_read_some (Interpreter.Token.read_append read),
      Token.readAll_of_read_some read, List.cons_append,
      ih after (Token.read_progress read) valid]

/-- A complete script followed by a truncated token has exactly its
original tokens but fails both the parser and the push-only check. -/
theorem Parses.failedSuffix (complete : Parses bytes) (bad : Token.read op tail = none) :
    Token.readAll (bytes ++ op :: tail) = Token.readAll bytes ∧
    ¬Parses (bytes ++ op :: tail) ∧ isPushOnly (bytes ++ op :: tail) = false := by
  have same := complete.readAll_append (op :: tail)
  rw [Token.readAll_of_read_none bad, List.append_nil] at same
  have stopped : ¬Parses (bytes ++ op :: tail) := by
    intro all
    unfold Parses at complete all
    rw [same, List.length_append, List.length_cons] at all
    omega
  exact ⟨same, stopped, Bool.eq_false_iff.mpr fun yes => stopped (parses_of_isPushOnly yes)⟩

/-- If a malformed script has no complete tokens, the first byte exists
and selects an unsuccessful token read. The converse holds too. -/
theorem readAll_nil_iff_firstFailure (bad : ¬Parses bytes) :
    Token.readAll bytes = [] ↔
      ∃ op tail, bytes = op :: tail ∧ Token.read op tail = none := by
  constructor
  · intro empty
    cases bytes with
    | nil => exact (bad parses_nil).elim
    | cons first rest =>
      refine ⟨first, rest, rfl, ?_⟩
      cases h : Token.read first rest with
      | none => rfl
      | some pair =>
        obtain ⟨token, after⟩ := pair
        rw [Token.readAll_of_read_some h] at empty
        contradiction
  · rintro ⟨first, rest, rfl, failed⟩
    exact Token.readAll_of_read_none failed

/-- A complete sequence of bounded positive pushes followed by one
truncated token supplies exactly the successful reads and their bounds,
and fails to consume the whole input. -/
theorem PushSequence.failedSuffix (seq : PushSequence bytes tokens)
    (bad : Token.read op tail = none) :
    Token.readAll (bytes ++ op :: tail) = tokens ∧ ¬Parses (bytes ++ op :: tail) ∧
    ∀ t ∈ Token.readAll (bytes ++ op :: tail), 0 < t.data.length ∧ t.data.length ≤ 520 := by
  obtain ⟨same, stopped, _⟩ := seq.parses.failedSuffix bad
  rw [same, seq.readAll]
  exact ⟨rfl, stopped, seq.bounds⟩

end BtcLean.Impl.ISA.Spend
