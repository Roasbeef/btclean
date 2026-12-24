import BtcLean.Impl.ISA.Spend.NextCursor
import BtcLean.Script.Interpreter.FindAndDelete

/-!
  # Signature removal as a walk over opcode boundaries

  btcd removes a signature with two offsets into the script, the current
  opcode boundary and the start of the bytes not yet copied, and a flag that
  records a removal. The Script rule is a recursion on list suffixes. This
  module gives the loop invariant that connects them.

  Checked claims:
  * The invariant holds at offset zero with an empty output.
  * It survives a copy, a removed occurrence and a step to the next opcode.
  * When no opcode follows, the output and the remaining bytes form the
    result of the Script rule.
  * The result is shorter than the script exactly if the flag is set.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script

variable {code pattern out : List UInt8} {pos cut next : Nat} {changed : Bool}

/-- The script bytes between two offsets. -/
def scriptChunk (code : List UInt8) (cut pos : Nat) : List UInt8 :=
  (code.take pos).drop cut

/-- The number of bytes between two offsets inside the script. -/
theorem scriptChunk_length (inside : pos ≤ code.length) :
    (scriptChunk code cut pos).length = pos - cut := by
  rw [scriptChunk, List.length_drop, List.length_take, min_eq_left inside]

/-- An interval holds the script byte at each of its offsets. -/
theorem scriptChunk_get {i : Nat} (lt : i < (scriptChunk code cut pos).length)
    (inside : cut + i < code.length) : (scriptChunk code cut pos)[i] = code[cut + i] := by
  simp [scriptChunk]

/-- No bytes lie between equal offsets. -/
theorem scriptChunk_self : scriptChunk code pos pos = [] :=
  List.drop_eq_nil_of_le (List.length_take_le _ _)

/-- An interval extends the bytes before its start. -/
theorem take_scriptChunk (order : cut ≤ pos) :
    code.take cut ++ scriptChunk code cut pos = code.take pos := by
  have parts := List.take_append_drop cut (code.take pos)
  rwa [List.take_take, min_eq_left order] at parts

/-- An interval followed by the rest of the script is the rest from its start. -/
theorem scriptChunk_drop (order : cut ≤ pos) (inside : pos ≤ code.length) :
    scriptChunk code cut pos ++ code.drop pos = code.drop cut := by
  have parts := congrArg (List.drop cut) (List.take_append_drop pos code)
  rwa [List.drop_append_of_le_length (by rw [List.length_take]; omega)] at parts

/-- The rule after all occurrences at the front are gone. -/
private def keepToken (pattern : List UInt8) : List UInt8 → List UInt8
  | [] => []
  | op :: tail => match Token.read op tail with
    | none => op :: tail
    | some (_, rest) =>
      (op :: tail).take ((op :: tail).length - rest.length) ++ findAndDeleteFrom pattern rest

private theorem from_keepToken (bytes : List UInt8) :
    findAndDeleteFrom pattern bytes = keepToken pattern (dropRepeatedPrefix pattern bytes) := by
  rw [findAndDeleteFrom]
  split <;> rename_i front
  · rw [front, keepToken]
  rw [front, keepToken]
  split <;> rename_i read <;> rw [read]

/-- The rule removes an occurrence at the front and continues after it. -/
theorem findAndDeleteFrom_hit {bytes : List UInt8} (some : pattern ≠ [])
    (hit : pattern <+: bytes) :
    findAndDeleteFrom pattern bytes = findAndDeleteFrom pattern (bytes.drop pattern.length) := by
  rw [from_keepToken, from_keepToken, dropRepeatedPrefix,
    dite_eq_left ⟨some, List.isPrefixOf_iff_prefix.mpr hit⟩]

private theorem from_miss {bytes : List UInt8} (miss : ¬pattern <+: bytes) :
    findAndDeleteFrom pattern bytes = keepToken pattern bytes := by
  rw [from_keepToken, dropRepeatedPrefix,
    dite_eq_right fun h => miss (List.isPrefixOf_iff_prefix.mp h.2)]

/-- Without an occurrence at the boundary, the rule copies one whole token
and continues at the next boundary. -/
theorem findAndDeleteFrom_next (miss : ¬pattern <+: code.drop pos)
    (step : nextCursor code pos = some next) :
    findAndDeleteFrom pattern (code.drop pos) =
      scriptChunk code pos next ++ findAndDeleteFrom pattern (code.drop next) := by
  have order := nextCursor_bounds step
  have inside : pos < code.length := by omega
  rw [nextCursor_read inside, Option.map_eq_some_iff] at step
  obtain ⟨⟨token, rest⟩, read, size⟩ := step
  have suffix := (Token.read_consumes read).2.2.1
  have width := (Token.read_consumes read).2.2.2
  dsimp only at size
  rw [← List.drop_eq_getElem_cons inside] at suffix width
  rw [List.length_drop] at width
  have tail : rest = code.drop next := by
    rw [suffix, List.drop_drop]
    congr 1
    omega
  rw [from_miss miss, List.drop_eq_getElem_cons inside, keepToken, read]
  dsimp only
  rw [← List.drop_eq_getElem_cons inside, tail, List.length_drop, List.length_drop]
  congr 1
  rw [scriptChunk, List.drop_take]
  congr 1
  omega

/-- Without an occurrence or a complete token, the rule keeps all remaining
bytes. -/
theorem findAndDeleteFrom_last (miss : ¬pattern <+: code.drop pos)
    (stop : nextCursor code pos = none) :
    findAndDeleteFrom pattern (code.drop pos) = code.drop pos := by
  rw [from_miss miss]
  by_cases inside : pos < code.length
  · rw [nextCursor_read inside, Option.map_eq_none_iff] at stop
    rw [List.drop_eq_getElem_cons inside, keepToken, stop]
  rw [List.drop_eq_nil_of_le (by omega), keepToken]

/-- The loop state at one offset. The output holds the retained bytes before
the cut, and the bytes from the cut to the current boundary are retained but
not yet copied. -/
structure Deletion (code pattern : List UInt8) (pos cut : Nat) (out : List UInt8)
    (changed : Bool) : Prop where
  /-- The two offsets are ordered and lie in the script. -/
  order : cut ≤ pos ∧ pos ≤ code.length
  /-- The output, the pending bytes and the rule on the rest give the result. -/
  whole : out ++ scriptChunk code cut pos ++ findAndDeleteFrom pattern (code.drop pos) =
    findAndDelete code pattern
  /-- Until the first removal, the output is a prefix of the script. -/
  same : changed = false → out = code.take cut
  /-- A removal makes the output shorter than the consumed bytes. -/
  less : changed = true → out.length < cut

/-- The output never exceeds the consumed bytes. -/
theorem Deletion.room (d : Deletion code pattern pos cut out changed) : out.length ≤ cut := by
  cases changed
  · rw [d.same rfl, List.length_take]
    exact min_le_left _ _
  exact (d.less rfl).le

/-- The loop starts at the first opcode with an empty output. -/
theorem Deletion.start (some : pattern ≠ []) : Deletion code pattern 0 0 [] false where
  order := ⟨le_rfl, Nat.zero_le _⟩
  whole := by simp [scriptChunk, findAndDelete, some]
  same _ := rfl
  less h := nomatch h

/-- Copying the pending bytes moves the cut to the current boundary. -/
theorem Deletion.copy (d : Deletion code pattern pos cut out changed) :
    Deletion code pattern pos pos (out ++ scriptChunk code cut pos) changed where
  order := ⟨le_rfl, d.order.2⟩
  whole := by rw [scriptChunk_self, List.append_nil]; exact d.whole
  same h := by rw [d.same h, take_scriptChunk d.order.1]
  less h := by
    have short := d.less h
    have order := d.order
    rw [List.length_append, scriptChunk_length order.2]
    omega

/-- An occurrence at the boundary is skipped and sets the flag. -/
theorem Deletion.hit (d : Deletion code pattern pos pos out changed) (some : pattern ≠ [])
    (hit : pattern <+: code.drop pos) :
    Deletion code pattern (pos + pattern.length) (pos + pattern.length) out true where
  order := by
    have fit := hit.length_le
    have order := d.order
    rw [List.length_drop] at fit
    exact ⟨le_rfl, by omega⟩
  whole := by
    have before := d.whole
    rw [scriptChunk_self, findAndDeleteFrom_hit some hit, List.drop_drop] at before
    rwa [scriptChunk_self]
  same h := nomatch h
  less _ := by
    have room := d.room
    have wide := List.length_pos_iff.mpr some
    omega

/-- Without an occurrence, the loop advances to the next opcode and leaves
the token pending. -/
theorem Deletion.advance (d : Deletion code pattern pos pos out changed)
    (miss : ¬pattern <+: code.drop pos) (step : nextCursor code pos = some next) :
    Deletion code pattern next pos out changed where
  order := ⟨(nextCursor_bounds step).1.le, (nextCursor_bounds step).2⟩
  whole := by
    have before := d.whole
    rw [scriptChunk_self, List.append_nil, findAndDeleteFrom_next miss step] at before
    rwa [List.append_assoc]
  same := d.same
  less := d.less

/-- Without an occurrence or a next opcode, the remaining bytes complete the
result. -/
theorem Deletion.last (d : Deletion code pattern pos pos out changed)
    (miss : ¬pattern <+: code.drop pos) (stop : nextCursor code pos = none) :
    out ++ code.drop pos = findAndDelete code pattern := by
  have before := d.whole
  rwa [scriptChunk_self, List.append_nil, findAndDeleteFrom_last miss stop] at before

/-- A result without a removal is the script itself. -/
theorem Deletion.kept (d : Deletion code pattern pos pos out false)
    (miss : ¬pattern <+: code.drop pos) (stop : nextCursor code pos = none) :
    findAndDelete code pattern = code := by
  rw [← d.last miss stop, d.same rfl, List.take_append_drop]

/-- A result with a removal is shorter than the script. -/
theorem Deletion.shorter (d : Deletion code pattern pos pos out true)
    (miss : ¬pattern <+: code.drop pos) (stop : nextCursor code pos = none) :
    (findAndDelete code pattern).length < code.length := by
  have short := d.less rfl
  have inside := d.order.2
  rw [← d.last miss stop, List.length_append, List.length_drop]
  omega

end BtcLean.Impl.ISA.Spend
