import BtcLean.Impl.ISA.Core.ScriptRange
import BtcLean.Script.Sighash.Legacy

/-!
  # Copying a script code without OP_CODESEPARATOR

  Core's serializer reads one opcode after the other. It writes the bytes
  between two separators at once. A read that fails ends the scan. The bytes
  that it consumed are written as well.

  Checked claims:
  * One read moves the reference count and the reference copy by one token.
  * The pieces written by the scan add up to the reference copy, for every
    script, including scripts that do not parse.
-/

namespace BtcLean.Impl.ISA.Core

open BtcLean.Script BtcLean.Serialize
open BtcLean.Script.Sighash (countCodeSeparators removeCodeSeparators opCodeSeparator)

variable {bytes code out rest : List UInt8} {tok : Token}

/-- A failed read ends both reference scans. -/
theorem separators_none (read : Scan.read bytes = none) :
    countCodeSeparators bytes = 0 ∧
      removeCodeSeparators bytes = bytes.take (failedAdvance bytes) := by
  cases bytes with
  | nil => simp [countCodeSeparators, removeCodeSeparators]
  | cons op tail =>
    replace read : Token.read op tail = none := read
    constructor
    · rw [countCodeSeparators]
      split
      · rfl
      · rename_i good
        rw [read] at good
        cases good
    · rw [removeCodeSeparators]
      split
      · rw [failedAdvance]
        split
        · rw [Nat.add_comm, List.take_succ_cons]
        · rfl
      · rename_i good
        rw [read] at good
        cases good

/-- A read token moves both reference scans to the next boundary. -/
theorem separators_some (read : Scan.read bytes = some (tok, rest)) :
    rest = bytes.drop tok.byteSize ∧ 0 < tok.byteSize ∧ tok.byteSize ≤ bytes.length ∧
    countCodeSeparators bytes =
      (if tok.opcode = opCodeSeparator then 1 else 0) + countCodeSeparators rest ∧
    removeCodeSeparators bytes =
      (if tok.opcode = opCodeSeparator then [] else bytes.take tok.byteSize) ++
        removeCodeSeparators rest ∧
    (tok.opcode = opCodeSeparator → tok.byteSize = 1) := by
  cases bytes with
  | nil => cases read
  | cons op tail =>
    replace read : Token.read op tail = some (tok, rest) := read
    obtain ⟨name, -, drop, size⟩ := Token.read_consumes read
    have shorter := Token.read_progress read
    rw [List.length_cons] at size shorter
    refine ⟨drop, by omega, by rw [List.length_cons]; omega, ?_, ?_, fun sep => ?_⟩
    · rw [countCodeSeparators]
      split
      · rename_i bad
        rw [read] at bad
        cases bad
      · rename_i _ _ good
        rw [read] at good
        cases good
        rw [name]
    · rw [removeCodeSeparators]
      split
      · rename_i bad
        rw [read] at bad
        cases bad
      · rename_i _ _ good
        rw [read] at good
        cases good
        rw [name]
    · obtain rfl : op = 0xab := name.symm.trans sep
      have decoded : decodeBitVecLE (Token.lengthFieldSize 0xab) tail = some (0, tail) := rfl
      have parsed : Token.read 0xab tail = some (⟨0xab, []⟩, tail) := by
        simp [Token.read, decoded, Token.directPushLength]
      rw [parsed] at read
      cases read
      rfl

/-- The bytes between two positions. -/
def piece (code : List UInt8) (a b : Nat) : List UInt8 := (code.drop a).take (b - a)

/-- What the scan has written when it stands at `pos`. The bytes since
`start` are still to be written. -/
structure Copying (code out : List UInt8) (start pos : Nat) : Prop where
  /-- The open piece ends at the cursor. -/
  order : start ≤ pos
  /-- The cursor lies in the script. -/
  inside : pos ≤ code.length
  /-- The output, the open piece and the rest give the result. -/
  whole : out ++ piece code start pos ++ removeCodeSeparators (code.drop pos) =
    removeCodeSeparators code
  /-- The output is not longer than the consumed bytes. -/
  room : out.length ≤ start

variable {start pos : Nat}

private theorem piece_self : piece code pos pos = [] := by simp [piece]

private theorem piece_append {a b c : Nat} (one : a ≤ b) (two : b ≤ c) :
    piece code a b ++ piece code b c = piece code a c := by
  unfold piece
  rw [show c - a = (b - a) + (c - b) by omega, List.take_add, List.drop_drop,
    show a + (b - a) = b by omega]

/-- The bytes of a piece. -/
theorem piece_length {a b : Nat} (fit : b ≤ code.length) : (piece code a b).length = b - a := by
  rw [piece, List.length_take, List.length_drop]
  omega

/-- Nothing has been written at the start. -/
theorem Copying.zero (code : List UInt8) : Copying code [] 0 0 :=
  ⟨le_rfl, Nat.zero_le _, by simp [piece], le_rfl⟩

/-- A kept token extends the open piece. -/
theorem Copying.keep (h : Copying code out start pos)
    (read : Scan.read (code.drop pos) = some (tok, rest)) (other : tok.opcode ≠ opCodeSeparator) :
    Copying code out start (pos + tok.byteSize) := by
  obtain ⟨tail, more, fit, -, copy, -⟩ := separators_some read
  rw [List.length_drop] at fit
  refine ⟨h.order.trans (Nat.le_add_right _ _), by omega, ?_, h.room⟩
  have whole := h.whole
  rw [copy, ite_eq_right other, tail, List.drop_drop, ← List.append_assoc,
    show (code.drop pos).take tok.byteSize = piece code pos (pos + tok.byteSize) by
      rw [piece, Nat.add_sub_cancel_left], List.append_assoc out,
    piece_append h.order (Nat.le_add_right _ _)] at whole
  exact whole

/-- A separator closes the open piece. The next piece starts behind it. -/
theorem Copying.skip (h : Copying code out start pos)
    (read : Scan.read (code.drop pos) = some (tok, rest)) (sep : tok.opcode = opCodeSeparator) :
    Copying code (out ++ piece code start pos) (pos + 1) (pos + 1) ∧ tok.byteSize = 1 := by
  obtain ⟨tail, more, fit, -, copy, one⟩ := separators_some read
  rw [List.length_drop] at fit
  have one := one sep
  refine ⟨⟨le_rfl, by omega, ?_, ?_⟩, one⟩
  · have whole := h.whole
    rw [copy, ite_eq_left sep, tail, List.drop_drop, one, List.nil_append] at whole
    rwa [piece_self, List.append_nil]
  · rw [List.length_append, piece_length h.inside]
    have := h.order
    have := h.room
    omega

/-- A failed read closes the last piece, behind the bytes that it consumed. -/
theorem Copying.last (h : Copying code out start pos)
    (read : Scan.read (code.drop pos) = none) :
    pos + failedAdvance (code.drop pos) ≤ code.length ∧
      out ++ piece code start (pos + failedAdvance (code.drop pos)) =
        removeCodeSeparators code := by
  have fit : failedAdvance (code.drop pos) ≤ (code.drop pos).length := by
    cases code.drop pos with
    | nil => exact le_rfl
    | cons op tail =>
      rw [failedAdvance, List.length_cons]
      split <;> omega
  rw [List.length_drop] at fit
  have inside := h.inside
  refine ⟨by omega, ?_⟩
  have whole := h.whole
  rw [(separators_none read).2,
    show (code.drop pos).take (failedAdvance (code.drop pos)) =
      piece code pos (pos + failedAdvance (code.drop pos)) by
        rw [piece, Nat.add_sub_cancel_left], List.append_assoc,
    piece_append h.order (Nat.le_add_right _ _)] at whole
  exact whole

/-- Nothing is left when the open piece starts at the end. -/
theorem Copying.done (h : Copying code out code.length pos) : out = removeCodeSeparators code := by
  have eq : pos = code.length := le_antisymm h.inside h.order
  have whole := h.whole
  rwa [eq, piece_self, List.append_nil, List.drop_length, removeCodeSeparators,
    List.append_nil] at whole

/-- The count of separators before the cursor. -/
theorem count_step (read : Scan.read (code.drop pos) = some (tok, rest)) {n : Nat}
    (before : n + countCodeSeparators (code.drop pos) = countCodeSeparators code) :
    (n + if tok.opcode = opCodeSeparator then 1 else 0) +
      countCodeSeparators (code.drop (pos + tok.byteSize)) = countCodeSeparators code ∧
    pos + tok.byteSize ≤ code.length ∧ 0 < tok.byteSize := by
  obtain ⟨tail, more, fit, count, -⟩ := separators_some read
  rw [List.length_drop] at fit
  rw [count, tail, List.drop_drop] at before
  exact ⟨by omega, by omega, more⟩

/-- There are at most as many separators as bytes. -/
theorem separators_le (code : List UInt8) : countCodeSeparators code ≤ code.length := by
  induction size : code.length using Nat.strongRecOn generalizing code with
  | _ n ih =>
    cases read : Scan.read code with
    | none => rw [(separators_none read).1]; exact Nat.zero_le _
    | some pair =>
      obtain ⟨tail, more, fit, count, -⟩ := separators_some read
      have := ih pair.2.length (by rw [tail, List.length_drop]; omega) pair.2 rfl
      rw [tail, List.length_drop] at this
      rw [count, tail]
      split <;> omega

end BtcLean.Impl.ISA.Core
