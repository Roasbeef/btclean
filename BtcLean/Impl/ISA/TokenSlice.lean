import BtcLean.Impl.ISA.Success

/-!
  # The tokenizer's exact Go data slice

  Step forwards all three slice fields to executeOpcode. A width-one
  token has a nil slice. For a prefixed empty push at the end of
  capacity, Go keeps the pointer to the length field.

  Checked claims:
  * The linked one-byte, direct and prefixed publication results
    each give the pointer, length and capacity for the token read
    by the independent parser.
-/

namespace BtcLean.Impl.ISA.Tokenizer

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Script

/-- The published pointer is nil for a width-one opcode. Otherwise
it skips the opcode and the length field when capacity permits. -/
def sliceBase (data : Word) (pos cap : Nat) (op : UInt8) : Word :=
  if OpcodeTable.width op = 1 then 0 else payloadBase data pos (Token.lengthFieldSize op) cap

/-- The data capacity extends to the end of the original backing
slice after excluding the opcode and any explicit length field. -/
def sliceCapacity (pos cap : Nat) (op : UInt8) : Word :=
  if OpcodeTable.width op = 1 then 0 else word (cap - (pos + 1 + Token.lengthFieldSize op))

/-- The tokenizer's data header has the exact pointer, length and
capacity for the independently read token. -/
def SliceHeader (m : Memory) (tok data : Word) (pos cap : Nat) (token : Token) : Prop :=
  readLE m (tok + 48) 8 = sliceBase data pos cap token.opcode ∧
  readLE m (tok + 56) 8 = word token.data.length ∧
  readLE m (tok + 64) 8 = sliceCapacity pos cap token.opcode

variable {m out : Memory} {tok data slot base hits flag : Word} {bytes rest : List UInt8}
  {pos cap n k : Nat} {token : Token} {op : UInt8}

/-- A width-one token publishes a nil data slice, including OP_0. -/
theorem sliceHeader_one
    (parsed : Token.read op (bytes.drop (pos + 1)) = some (token, rest))
    (one : OpcodeTable.width op = 1)
    (result : OneResult m out tok data slot base hits bytes pos op) :
    SliceHeader out tok data pos cap token := by
  obtain ⟨read, _, _, _, _, ptr, len, size, _⟩ := result
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (read.symm.trans parsed))
  simp only [SliceHeader, sliceBase, sliceCapacity, one, ite_true]
  exact ⟨ptr, len, size⟩

/-- A direct push publishes the bytes immediately after its opcode
with the remaining backing capacity. -/
theorem sliceHeader_direct
    (parsed : Token.read op (bytes.drop (pos + 1)) = some (token, rest))
    (lo : 1 ≤ op.toNat) (small : op.toNat ≤ 75)
    (result : PushResult m out tok data slot base hits flag bytes pos cap (pos + 1) n op) :
    SliceHeader out tok data pos cap token := by
  obtain ⟨read, _, _, _, ptr, len, size, _⟩ := result
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (read.symm.trans parsed))
  have wider : OpcodeTable.width op ≠ 1 := by
    intro eq
    have h := direct_positive lo small
    rw [eq] at h
    exact (by decide : ¬1 < (1 : Word).toInt) h
  have zero : Token.lengthFieldSize op = 0 := by
    have ne (x : UInt8) (h : 75 < x.toNat) : op ≠ x := by
      intro eq
      rw [eq] at small
      omega
    simp [Token.lengthFieldSize, ne 0x4c (by decide), ne 0x4d (by decide), ne 0x4e (by decide)]
  simp only [SliceHeader, sliceBase, sliceCapacity, ite_eq_right wider, zero,
    payloadBase, Nat.add_zero, show word 0 = 0 from rfl, ite_self]
  exact ⟨ptr.trans (BitVec.add_zero _).symm, len, size⟩

/-- Each PUSHDATA prefix publishes the linked slice, including
the guarded pointer adjustment at zero remaining capacity. -/
theorem sliceHeader_prefixed
    (parsed : Token.read op (bytes.drop (pos + 1)) = some (token, rest))
    (pref : Prefix op k)
    (result : SliceResult m out tok data slot base hits flag bytes pos cap (pos + 1 + k) n op
      (payloadBase data pos k cap)) :
    SliceHeader out tok data pos cap token := by
  obtain ⟨read, _, _, _, ptr, len, size, _⟩ := result
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (read.symm.trans parsed))
  have wider : OpcodeTable.width op ≠ 1 := by
    rcases pref with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  simp only [SliceHeader, sliceBase, sliceCapacity, ite_eq_right wider, pref.width.2.1]
  exact ⟨ptr, len, size⟩

end BtcLean.Impl.ISA.Tokenizer
