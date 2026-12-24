import BtcLean.Impl.ISA.Spend.ScriptCodeBytes
import BtcLean.Impl.ISA.Spend.MultisigScript

/-!
  # FindAndDelete keeps a script code free of separators

  The deletion removes whole tokens. A script in which every token parses
  and none is OP_CODESEPARATOR therefore keeps both properties.

  Checked claims:
  * A token reads the same before any other suffix.
  * Deleting the push of a signature from such a script leaves such a script.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script BtcLean.Script.Interpreter BtcLean.Serialize
open BtcLean.Script.Sighash (countCodeSeparators opCodeSeparator)

/-- A token reads the same when other bytes replace the unread suffix. -/
theorem read_replace {op : UInt8} {tail rest : List UInt8} {tok : Token}
    (read : Token.read op tail = some (tok, rest)) (other : List UInt8) :
    Token.read op (tail.take (tail.length - rest.length) ++ other) = some (tok, other) := by
  unfold Token.read at read ⊢
  cases field : decodeBitVecLE (Token.lengthFieldSize op) tail with
  | none => simp [field] at read
  | some pair =>
    obtain ⟨bits, body⟩ := pair
    have input := decodeBitVecLE_canonical _ _ _ _ field
    rw [field] at read
    simp only [Option.bind_eq_bind, Option.bind_some] at read
    generalize count : (Token.directPushLength op).getD bits.toNat = n at read
    by_cases fit : n ≤ body.length
    · rw [ite_eq_left (by simp [fit])] at read
      cases read
      have cut : tail.take (tail.length - (body.drop n).length) =
          encodeBitVecLE _ bits ++ body.take n := by
        rw [input, List.length_append, List.length_drop,
          show (encodeBitVecLE (Token.lengthFieldSize op) bits).length + body.length -
            (body.length - n) = (encodeBitVecLE (Token.lengthFieldSize op) bits).length + n by
              omega, List.take_length_add_append]
      rw [cut, List.append_assoc, decodeBitVecLE_encodeBitVecLE]
      simp only [Option.bind_eq_bind, Option.bind_some, count]
      have width : (body.take n).length = n := by simp [fit]
      rw [List.take_left' width, List.drop_left' width, ite_eq_left width]
      rfl
    rw [ite_eq_right (by simp; omega)] at read
    cases read

/-- Every token parses and none is OP_CODESEPARATOR. -/
def Clean (bytes : List UInt8) : Prop := Parses bytes ∧ countCodeSeparators bytes = 0

/-- A clean script starts with a token that is no separator and stays clean. -/
theorem clean_cons {op : UInt8} {tail rest : List UInt8} {tok : Token}
    (read : Token.read op tail = some (tok, rest)) :
    Clean (op :: tail) ↔ op ≠ opCodeSeparator ∧ Clean rest := by
  unfold Clean
  rw [parses_cons, countCodeSeparators, read]
  constructor
  · rintro ⟨⟨_, _, eq, valid⟩, none⟩
    cases eq
    split at none
    · rename_i bad
      cases bad
    rename_i _ _ good
    cases good
    split at none
    · omega
    exact ⟨‹_›, valid, by omega⟩
  rintro ⟨keep, valid, none⟩
  exact ⟨⟨_, _, rfl, valid⟩, by simp [keep, none]⟩

/-- A clean script has a complete trace of tokens without separators. -/
theorem Clean.separatorFree {bytes : List UInt8} (h : Clean bytes) : SeparatorFree bytes 0 :=
  .of_parses (Nat.zero_le _) (by simpa using h.1) (by simpa using h.2)

/-- Removing leading copies of one push keeps the rest clean. -/
theorem Clean.dropped {signature bytes : List UInt8} (small : signature.length ≤ 520)
    (h : Clean bytes) : Clean (dropRepeatedPrefix (pushEncoding signature) bytes) := by
  induction bytes using dropRepeatedPrefix.induct (pushEncoding signature) with
  | case1 bytes found ih =>
    rw [dropRepeatedPrefix, dite_eq_left found]
    apply ih
    obtain ⟨more, rfl⟩ := List.isPrefixOf_iff_prefix.mp found.2
    rw [List.drop_left]
    obtain ⟨op, tail, eq, _, read⟩ := read_pushEncoding small
    rw [eq] at h
    exact ((clean_cons (Token.read_append (extra := more) read)).mp h).2
  | case2 bytes no =>
    rw [dropRepeatedPrefix, dite_eq_right no]
    exact h

/-- Deleting a signature's push keeps a script clean. -/
theorem Clean.deletedFrom {signature : List UInt8} (small : signature.length ≤ 520)
    (bytes : List UInt8) (h : Clean bytes) :
    Clean (findAndDeleteFrom (pushEncoding signature) bytes) := by
  induction size : bytes.length using Nat.strongRecOn generalizing bytes with
  | _ n ih =>
    have shorter := dropRepeatedPrefix_length_le (pushEncoding signature) bytes
    have kept := h.dropped small
    rw [findAndDeleteFrom]
    split
    · exact ⟨parses_nil, by simp [countCodeSeparators]⟩
    rename_i op tail eq
    rw [eq] at kept shorter
    split
    · exact kept
    rename_i tok rest read
    have progress := Token.read_progress read
    obtain ⟨keep, more⟩ := (clean_cons read).mp kept
    have deleted := ih rest.length (by omega) rest more rfl
    rw [show (op :: tail).length - rest.length = tail.length - rest.length + 1 by
      simp only [List.length_cons] at progress ⊢; omega, List.take_succ_cons, List.cons_append]
    exact (clean_cons (read_replace read _)).mpr ⟨keep, deleted⟩

/-- The script code of a clean legacy script is clean. -/
theorem Clean.scriptCode {script signature : List UInt8} {version : SigVersion}
    (small : signature.length ≤ 520) (h : Clean script) :
    Clean (ecdsaScriptCode version script signature) := by
  unfold ecdsaScriptCode findAndDelete
  split
  · split
    · exact h
    exact h.deletedFrom small
  exact h

end BtcLean.Impl.ISA.Spend
