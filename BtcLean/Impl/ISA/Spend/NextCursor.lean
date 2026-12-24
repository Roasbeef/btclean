import BtcLean.Impl.ISA.Prefix
import BtcLean.Script.Interpreter.Skip

/-!
  # The next opcode boundary of an arbitrary script

  Signature removal walks a script from one opcode boundary to the next.
  btcd computes the boundary from a byte offset, and the Script reader from
  a list suffix. This module relates the two for every opcode and offset.

  Checked claims:
  * An opcode above 78 ends after one byte.
  * A direct push and the three PUSHDATA forms end after their payload, or
    have no end if the length field or the payload is cut short.
  * A returned boundary lies strictly after the offset and within the script.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Script BtcLean.Serialize

variable {code : List UInt8} {pos k n : Nat} {op : UInt8} {m : Memory} {src : Word}

/-- The offset just after the token at `pos`. It is absent at the end of the
script and for a truncated push. -/
def nextCursor (code : List UInt8) (pos : Nat) : Option Nat :=
  match code.drop pos with
  | [] => none
  | op :: tail => (Token.read op tail).map fun result => code.length - result.2.length

/-- The machine result: the offset, or minus one if there is none. -/
def cursorWord : Option Nat → Word
  | none => -1
  | some n => word n

/-- No token starts at the end of the script. -/
theorem nextCursor_end (last : code.length ≤ pos) : nextCursor code pos = none := by
  rw [nextCursor, List.drop_eq_nil_of_le last]

/-- Before the end, the boundary comes from reading the opcode at `pos`. -/
theorem nextCursor_read (inside : pos < code.length) :
    nextCursor code pos = (Token.read code[pos] (code.drop (pos + 1))).map
      fun result => code.length - result.2.length := by
  rw [nextCursor, List.drop_eq_getElem_cons inside]

/-- Each boundary is a later offset of the same script. -/
theorem nextCursor_bounds (next : nextCursor code pos = some n) :
    pos < n ∧ n ≤ code.length := by
  by_cases inside : pos < code.length
  swap
  · rw [nextCursor_end (by omega)] at next
    cases next
  rw [nextCursor_read inside, Option.map_eq_some_iff] at next
  obtain ⟨⟨token, rest⟩, read, rfl⟩ := next
  have less := Token.read_progress read
  rw [List.length_cons, List.length_drop] at less
  dsimp only
  omega

/-- An opcode above 78 occupies one byte. -/
theorem nextCursor_single (inside : pos < code.length) (high : 78 < code[pos].toNat) :
    nextCursor code pos = some (pos + 1) := by
  rw [nextCursor_read inside, Interpreter.Token.read_of_lt high, Option.map_some,
    List.length_drop]
  congr 1
  omega

/-- A direct push ends after the number of bytes in its opcode. -/
theorem nextCursor_direct (inside : pos < code.length) (small : code[pos].toNat ≤ 75) :
    nextCursor code pos = if pos + 1 + code[pos].toNat ≤ code.length then
      some (pos + 1 + code[pos].toNat) else none := by
  rw [nextCursor_read inside, read_direct small, List.length_drop]
  by_cases fit : pos + 1 + code[pos].toNat ≤ code.length
  · rw [ite_eq_left fit, ite_eq_left (by omega), Option.map_some, List.drop_drop,
      List.length_drop]
    congr 1
    omega
  rw [ite_eq_right fit, ite_eq_right (by omega), Option.map_none]

/-- A PUSHDATA token ends after its length field and payload. The field is
read from memory, where the script starts at `src`. -/
theorem nextCursor_prefixed (inside : pos < code.length) (form : Prefix code[pos] k)
    (script : ∀ i (hi : i < code.length), m (src + word i) = code[i].toBitVec) :
    let value := (readLE m (src + word (pos + 1)) k).toNat
    (pos + 1 + k ≤ code.length → value < 2 ^ 32) ∧
      nextCursor code pos = if pos + 1 + k ≤ code.length ∧
        pos + 1 + k + value ≤ code.length then some (pos + 1 + k + value) else none := by
  dsimp only
  obtain ⟨_, field, direct, _, most⟩ := form.width
  rw [nextCursor_read inside]
  generalize code[pos] = op at field direct form
  by_cases fit : pos + 1 + k ≤ code.length
  · obtain ⟨v, parsed⟩ := decodeBitVecLE_of_le_length k (code.drop (pos + 1))
      (by rw [List.length_drop]; omega)
    have raw : ∀ i (hi : i < (code.drop (pos + 1)).length),
        m (src + word (pos + 1) + word i) = (code.drop (pos + 1))[i].toBitVec := by
      intro i hi
      rw [BitVec.add_assoc, word, word, ← BitVec.ofNat_add, List.getElem_drop]
      exact script _ _
    have bound : v.toNat < 2 ^ 32 := v.isLt.trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
    have same : (readLE m (src + word (pos + 1)) k).toNat = v.toNat := by
      rw [read_field_eq raw parsed, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [same]
    refine ⟨fun _ => bound, ?_⟩
    unfold Token.read
    subst k
    rw [parsed, direct]
    simp only [Option.getD_none, Option.bind_eq_bind, Option.bind_some, List.length_take,
      List.length_drop, List.drop_drop]
    by_cases room : pos + 1 + Token.lengthFieldSize op + v.toNat ≤ code.length
    · rw [ite_eq_left (by omega), ite_eq_left ⟨fit, room⟩]
      simp only [Option.pure_def, Option.map_some, List.length_drop, Option.some.injEq]
      omega
    rw [ite_eq_right (by omega), ite_eq_right (by omega), Option.map_none]
  refine ⟨fun h => (fit h).elim, ?_⟩
  have fail : Token.read op (code.drop (pos + 1)) = none := by
    cases read : Token.read op (code.drop (pos + 1)) with
    | none => rfl
    | some pair =>
      have count := (Token.read_consumes read).2.2.2
      have name := (Token.read_consumes read).1
      rw [Token.byteSize, name, field, List.length_cons, List.length_drop] at count
      omega
  rw [fail, ite_eq_right (by omega), Option.map_none]

end BtcLean.Impl.ISA.Spend
