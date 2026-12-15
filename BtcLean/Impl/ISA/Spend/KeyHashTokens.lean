import BtcLean.Impl.ISA.Spend.KeyHashCodeBytes
import BtcLean.Impl.ISA.Spend.KeyHashDeletion

/-!
  # Token boundaries after legacy signature removal

  A separator count of zero alone also admits a malformed push.
  Complete parsing rules out that case and gives a successful read
  at every live cursor, including a 20-byte push containing 0xab.

  Checked claims:
  * Each successful read advances by exactly the encoded token width.
  * Complete parsing and a zero separator count yield a sequence of
    non-separator reads ending at the exact script length.
  * The independent legacy separator filter leaves the traversed suffix unchanged.
  * The four-byte and 25-byte P2PKH script codes have the stated
    token starts and admit that entire sequence.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script BtcLean.Script.Interpreter

variable {bytes rest hash sig : List UInt8} {i : Nat} {tok : Token}

/-- Each step reads one whole non-separator token at its actual offset.
The final cursor must be exactly at the end of the program. -/
inductive SeparatorTrace (bytes : List UInt8) : Nat → Type where
  /-- The final cursor points just past the last byte. -/
  | done : SeparatorTrace bytes bytes.length
  /-- The next read starts at the suffix left by this successful read. -/
  | next {i : Nat} {tok : Token} {rest : List UInt8} (lt : i < bytes.length)
      (read : Token.read bytes[i] (bytes.drop (i + 1)) = some (tok, rest))
      (skip : tok.opcode ≠ 171) (more : SeparatorTrace bytes (bytes.length - rest.length)) :
      SeparatorTrace bytes i

/-- The suffix at this cursor admits a complete trace of non-separator reads. -/
def SeparatorFree (bytes : List UInt8) (i : Nat) : Prop :=
  Nonempty (SeparatorTrace bytes i)

/-- Subtracting the unread suffix length advances by the entire token
and yields the first byte of that suffix, or the exact end cursor. -/
theorem tokenCursor (lt : i < bytes.length)
    (read : Token.read bytes[i] (bytes.drop (i + 1)) = some (tok, rest)) :
    bytes.length - rest.length = i + tok.byteSize ∧
      i < bytes.length - rest.length ∧ rest = bytes.drop (bytes.length - rest.length) := by
  obtain ⟨_, _, tail, width⟩ := Token.read_consumes read
  have step := Token.read_progress read
  rw [← List.drop_eq_getElem_cons lt, List.length_drop] at width step
  rw [← List.drop_eq_getElem_cons lt, List.drop_drop] at tail
  have pos : bytes.length - rest.length = i + tok.byteSize := by omega
  exact ⟨pos, by omega, by rw [pos]; exact tail⟩

/-- A complete suffix with no counted separators can be traversed
from its starting cursor to exhaustion, skipping no token. -/
theorem SeparatorFree.of_parses {i : Nat} (bound : i ≤ bytes.length)
    (valid : Parses (bytes.drop i))
    (none : Sighash.countCodeSeparators (bytes.drop i) = 0) : SeparatorFree bytes i := by
  rcases bound.eq_or_lt with rfl | lt
  · exact ⟨.done⟩
  obtain ⟨tok, rest, read, more⟩ := valid.read lt
  obtain ⟨_, progress, tail⟩ := tokenCursor lt read
  rw [List.drop_eq_getElem_cons lt, Sighash.countCodeSeparators] at none
  split at none
  · rename_i bad
    rw [read] at bad
    cases bad
  rename_i _ _ good
  rw [read] at good
  cases good
  obtain ⟨suffix⟩ := of_parses (Nat.sub_le bytes.length rest.length)
    (by rw [← tail]; exact more) (by rw [← tail]; omega)
  refine ⟨.next lt read ?_ suffix⟩
  rw [(Token.read_consumes read).1]
  change bytes[i] ≠ Sighash.opCodeSeparator
  intro sep
  rw [ite_eq_left sep] at none
  omega
termination_by bytes.length - i
decreasing_by omega

/-- Removing separators copies every byte of a completely traversed
suffix, including any separator bytes inside pushed data. -/
theorem SeparatorFree.unchanged (path : SeparatorFree bytes i) :
    Sighash.removeCodeSeparators (bytes.drop i) = bytes.drop i := by
  obtain ⟨steps⟩ := path
  induction steps with
  | done => simp [Sighash.removeCodeSeparators]
  | @next pos token suffix lt read skip _ ih =>
    have keep : bytes[pos] ≠ Sighash.opCodeSeparator := by
      rw [← (Token.read_consumes read).1]
      exact skip
    rw [← (tokenCursor lt read).2.2] at ih
    rw [List.drop_eq_getElem_cons lt, Sighash.removeCodeSeparators]
    split
    · rename_i bad
      rw [read] at bad
      cases bad
    rename_i _ _ good
    rw [read] at good
    cases good
    rw [ite_eq_right keep, ih, (Token.read_consumes read).2.2.1, List.take_append_drop]

private theorem short_tokens :
    Token.readAll [118, 169, 136, 172] = [⟨118, []⟩, ⟨169, []⟩, ⟨136, []⟩, ⟨172, []⟩] := by
  iterate 4 rw [Token.readAll_of_read_some (Token.read_of_lt (by decide) _)]
  rw [Token.readAll]

/-- Once the matching push is removed, four opcodes start at offsets
zero through three. Otherwise the 21-byte push advances from 2 to 23. -/
theorem keyHashCode_cursors (size : hash.length = 20) :
    (((Token.readAll (keyHashCode hash sig)).map Token.byteSize).scanl (· + ·) 0).dropLast =
      if sig = hash then [0, 1, 2, 3] else [0, 1, 2, 23, 24] := by
  unfold keyHashCode
  split
  · rw [short_tokens]
    rfl
  exact keyHashCursors_eq size

/-- Both script codes have a complete sequence of non-separator
tokens. A separator byte inside the retained push is payload. -/
theorem keyHashCode_tokens (size : hash.length = 20) :
    SeparatorFree (keyHashCode hash sig) 0 := by
  apply SeparatorFree.of_parses (Nat.zero_le _)
  · rw [List.drop_zero, keyHashCode]
    split
    · rw [Parses, short_tokens]
      rfl
    exact keyHashParses size
  rw [List.drop_zero]
  exact (keyHashCode_separators size).1

end BtcLean.Impl.ISA.Spend
