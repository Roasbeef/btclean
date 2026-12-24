import BtcLean.Impl.ISA.Spend.KeyHashTokens
import BtcLean.Impl.ISA.Spend.ScriptDeletion

/-!
  # Separator removal as a walk over opcode boundaries

  btcd drops OP_CODESEPARATOR from a script code with one cursor. Until the
  first separator it copies nothing. At the first separator it copies all
  bytes before it, and from then on it appends every other token. The Script
  rule is a recursion on list suffixes. This module gives the loop invariant
  that connects them, for scripts that parse completely.

  Checked claims:
  * The invariant holds at offset zero with nothing removed.
  * It survives a skipped separator and a kept token.
  * At the end of the script the output is the result of the Script rule.
  * The result is shorter than the script exactly if a separator was found.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script BtcLean.Script.Interpreter
open BtcLean.Script.Sighash (removeCodeSeparators opCodeSeparator)

variable {code out rest : List UInt8} {pos : Nat} {tok : Token} {changed : Bool}

/-- The loop state at one opcode boundary. -/
structure Stripping (code : List UInt8) (pos : Nat) (out : List UInt8) (changed : Bool) :
    Prop where
  /-- The cursor lies in the script. -/
  inside : pos ≤ code.length
  /-- The rest of the script parses. -/
  parses : Parses (code.drop pos)
  /-- The output and the rule on the rest give the result. -/
  whole : out ++ removeCodeSeparators (code.drop pos) = removeCodeSeparators code
  /-- Until the first separator, the output is a prefix of the script. -/
  same : changed = false → out = code.take pos
  /-- A separator makes the output shorter than the consumed bytes. -/
  less : changed = true → out.length < pos

/-- The output never exceeds the consumed bytes. -/
theorem Stripping.room (d : Stripping code pos out changed) : out.length ≤ pos := by
  cases changed
  · rw [d.same rfl]
    exact List.length_take_le _ _
  exact (d.less rfl).le

/-- The loop starts at the first opcode with an empty output. -/
theorem Stripping.start (parses : Parses code) : Stripping code 0 [] false where
  inside := Nat.zero_le _
  parses := parses
  whole := rfl
  same _ := rfl
  less h := nomatch h

/-- The rule reads one token and keeps it unless it is a separator. -/
private theorem step (lt : pos < code.length)
    (read : Token.read code[pos] (code.drop (pos + 1)) = some (tok, rest)) :
    removeCodeSeparators (code.drop pos) =
      (if tok.opcode = 171 then [] else scriptChunk code pos (pos + tok.byteSize)) ++
        removeCodeSeparators (code.drop (pos + tok.byteSize)) := by
  obtain ⟨width, _, tail⟩ := tokenCursor lt read
  rw [width] at tail
  have name := (Token.read_consumes read).1
  rw [List.drop_eq_getElem_cons lt, removeCodeSeparators]
  split
  · rename_i bad
    rw [read] at bad
    cases bad
  rename_i _ _ good
  rw [read] at good
  cases good
  rw [← tail, name, show opCodeSeparator = 171 from rfl, ← List.drop_eq_getElem_cons lt,
    scriptChunk, List.drop_take, Nat.add_sub_cancel_left]

/-- The next boundary keeps the cursor facts. -/
private theorem next (d : Stripping code pos out changed) (lt : pos < code.length)
    (read : Token.read code[pos] (code.drop (pos + 1)) = some (tok, rest)) :
    pos < pos + tok.byteSize ∧ pos + tok.byteSize ≤ code.length ∧
      Parses (code.drop (pos + tok.byteSize)) := by
  obtain ⟨width, more, tail⟩ := tokenCursor lt read
  obtain ⟨_, _, again, parses⟩ := d.parses.read lt
  rw [read] at again
  cases again
  rw [width] at more tail
  exact ⟨more, by omega, by rw [← tail]; exact parses⟩

/-- A separator leaves the output and moves the cursor over it. -/
theorem Stripping.skip (d : Stripping code pos out changed) (lt : pos < code.length)
    (read : Token.read code[pos] (code.drop (pos + 1)) = some (tok, rest))
    (sep : tok.opcode = 171) : Stripping code (pos + tok.byteSize) out true where
  inside := (next d lt read).2.1
  parses := (next d lt read).2.2
  whole := by
    have before := d.whole
    rwa [step lt read, ite_eq_left sep, List.nil_append] at before
  same h := nomatch h
  less _ := d.room.trans_lt (next d lt read).1

/-- Any other token is appended to the output. -/
theorem Stripping.keep (d : Stripping code pos out changed) (lt : pos < code.length)
    (read : Token.read code[pos] (code.drop (pos + 1)) = some (tok, rest))
    (other : tok.opcode ≠ 171) :
    Stripping code (pos + tok.byteSize) (out ++ scriptChunk code pos (pos + tok.byteSize))
      changed where
  inside := (next d lt read).2.1
  parses := (next d lt read).2.2
  whole := by
    have before := d.whole
    rwa [step lt read, ite_eq_right other, ← List.append_assoc] at before
  same h := by rw [d.same h, take_scriptChunk (Nat.le_add_right _ _)]
  less h := by
    have short := d.less h
    rw [List.length_append, scriptChunk_length (next d lt read).2.1]
    omega

/-- At the end of the script the output is the whole result. -/
theorem Stripping.last (d : Stripping code code.length out changed) :
    out = removeCodeSeparators code := by
  have before := d.whole
  rwa [List.drop_length, removeCodeSeparators, List.append_nil] at before

/-- Without a separator the result is the script. -/
theorem Stripping.kept (d : Stripping code code.length out false) :
    removeCodeSeparators code = code := by
  rw [← d.last, d.same rfl, List.take_length]

/-- With a separator the result is shorter than the script. -/
theorem Stripping.shorter (d : Stripping code code.length out true) :
    (removeCodeSeparators code).length < code.length := by
  rw [← d.last]
  exact d.less rfl

end BtcLean.Impl.ISA.Spend
