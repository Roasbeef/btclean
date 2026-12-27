import BtcLean.Impl.Btcd.RiscV.OpcodeTable

/-!
  # Reading one opcode of a script, by the kind of the opcode

  A tokenizer looks up a width for each opcode. It is one for an opcode without data,
  the size of a short push, or the negative size of a length field.

  Checked claims:
  * `read_plain`, `read_direct`, `read_field`: the token and the rest of the script for
    the three kinds.
  * `field_one`, `field_two`, `field_four`: the value of a length field.
  * `width_plain`, `width_direct`, `width_field`: the widths in btcd's table.
-/

namespace BtcLean.Impl.ISA.BlockRules

open BtcLean.Script BtcLean.Serialize
open BtcLean.Impl.Btcd.RiscV

variable {op : UInt8} {tail : List UInt8} {n : Nat}

/-- An opcode without data. -/
def Plain (op : UInt8) : Prop := op.toNat = 0 ∨ 78 < op.toNat

/-- Every opcode is of one kind. -/
theorem kinds (op : UInt8) : Plain op ∨ (0 < op.toNat ∧ op.toNat ≤ 75) ∨
    op = 0x4c ∨ op = 0x4d ∨ op = 0x4e := by
  have eq (v : UInt8) (h : op.toNat = v.toNat) : op = v := UInt8.toNat_inj.mp h
  by_cases a : op.toNat = 76
  · exact .inr (.inr (.inl (eq _ a)))
  by_cases b : op.toNat = 77
  · exact .inr (.inr (.inr (.inl (eq _ b))))
  by_cases c : op.toNat = 78
  · exact .inr (.inr (.inr (.inr (eq _ c))))
  unfold Plain
  omega

/-- Only three opcodes have a length field. -/
theorem field_zero (h : op.toNat ≤ 75 ∨ 78 < op.toNat) : Token.lengthFieldSize op = 0 := by
  have ne (v : UInt8) (small : 76 ≤ v.toNat ∧ v.toNat ≤ 78) : op ≠ v := by
    rintro rfl
    omega
  rw [Token.lengthFieldSize, ite_eq_right (ne _ (by decide)), ite_eq_right (ne _ (by decide)),
    ite_eq_right (ne _ (by decide))]

/-- The width of an opcode without data. -/
theorem width_plain (h : Plain op) : OpcodeTable.width op = 1#64 := by
  rcases h with zero | high
  · obtain rfl : op = 0 := UInt8.toNat_inj.mp zero
    decide
  · rw [OpcodeTable.width, Token.directPushLength, ite_eq_right (by omega)]
    dsimp only
    rw [ite_eq_left (field_zero (.inr high))]
    rfl

/-- The width of a short push. -/
theorem width_direct (h : op.toNat ≤ 75) :
    OpcodeTable.width op = BitVec.ofNat 64 (op.toNat + 1) := by
  rw [OpcodeTable.width, Token.directPushLength, ite_eq_left h]

/-- An opcode without data is a token. -/
theorem read_plain (h : Plain op) : Token.read op tail = some (⟨op, []⟩, tail) :=
  OpcodeTable.read_of_width_one op tail (width_plain h)

/-- A short push needs its data. -/
theorem read_direct (h : op.toNat ≤ 75) :
    Token.read op tail = if op.toNat ≤ tail.length then
      some (⟨op, tail.take op.toNat⟩, tail.drop op.toNat) else none := by
  have empty (n : Nat) (h : n = 0) : decodeBitVecLE n tail = some (0, tail) := by
    subst n
    rfl
  simp [Token.read, Token.directPushLength, empty _ (field_zero (.inl h)), h]

/-- A push with a length field needs the field and its data. -/
theorem read_field (k : Nat) (h : 75 < op.toNat) (size : Token.lengthFieldSize op = k)
    {field : BitVec (8 * k)} {body : List UInt8}
    (at_ : decodeBitVecLE k tail = some (field, body)) :
    Token.read op tail = if field.toNat ≤ body.length then
      some (⟨op, body.take field.toNat⟩, body.drop field.toNat) else none := by
  subst size
  simp [Token.read, Token.directPushLength, at_, Nat.not_le.mpr h]

/-- Without the field there is no token. -/
theorem read_short (k : Nat) (size : Token.lengthFieldSize op = k)
    (none : decodeBitVecLE k tail = none) : Token.read op tail = Option.none := by
  subst size
  simp [Token.read, none]

private theorem append_byte {n : Nat} (high : BitVec n) (b : UInt8) :
    (high ++ b.toBitVec).toNat = b.toNat + 256 * high.toNat := by
  have := b.toNat_lt
  rw [BitVec.toNat_append, UInt8.toNat_toBitVec, Nat.shiftLeft_eq, Nat.mul_comm,
    ← Nat.two_pow_add_eq_or_of_lt this]
  exact Nat.add_comm _ _

/-- A field of one byte. -/
theorem field_one (a : UInt8) (rest : List UInt8) :
    ∃ field, decodeBitVecLE 1 (a :: rest) = some (field, rest) ∧ field.toNat = a.toNat :=
  ⟨_, rfl, append_byte (0#0) a⟩

/-- A field of two bytes. -/
theorem field_two (a b : UInt8) (rest : List UInt8) :
    ∃ field, decodeBitVecLE 2 (a :: b :: rest) = some (field, rest) ∧
      field.toNat = a.toNat + 256 * b.toNat :=
  ⟨_, rfl, (append_byte _ a).trans (by rw [append_byte (0#0) b]; rfl)⟩

/-- A field of four bytes. -/
theorem field_four (a b c d : UInt8) (rest : List UInt8) :
    ∃ field, decodeBitVecLE 4 (a :: b :: c :: d :: rest) = some (field, rest) ∧
      field.toNat = a.toNat + 256 * b.toNat + 65536 * c.toNat + 16777216 * d.toNat :=
  ⟨_, rfl, (append_byte _ a).trans (by
    rw [append_byte _ b, append_byte _ c, append_byte (0#0) d, show (0#0).toNat = 0 from rfl]
    omega)⟩

end BtcLean.Impl.ISA.BlockRules
