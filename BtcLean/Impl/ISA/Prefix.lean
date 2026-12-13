import BtcLean.Impl.ISA.Push

/-!
  # Little-endian fields in linked Script tokenizers

  The script reader consumes a list. The two machines read from the
  represented slice and compare the low 32 bits as a signed Go length.

  Checked claims:
  * Machine reads agree with the little-endian codec.
  * PUSHDATA1, PUSHDATA2 and PUSHDATA4 use the negated width stored in
    the linked record. The Lean read succeeds iff field and payload fit.
  * The two signed checks agree with the natural length bound.
  * A zero-capacity slice keeps the previous base address.
-/

namespace BtcLean.Impl.ISA.Tokenizer

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Tokenizer (ScriptView signed32)
open BtcLean.Script BtcLean.Serialize

private theorem read_cons (m : Memory) (a : Word) (n : Nat) :
    readLE m a (n + 1) = (readLE m (a + 1) n <<< 8) ||| (m a).zeroExtend 64 := by
  induction n with
  | zero => rw [readByte, readLE]; simp
  | succ n ih =>
    rw [readLE, ih, readLE, BitVec.shiftLeft_or_distrib, ← BitVec.shiftLeft_add,
      Nat.mul_succ, BitVec.add_assoc, show (1 : Word) + BitVec.ofNat 64 n =
        BitVec.ofNat 64 (n + 1) by rw [BitVec.add_comm, BitVec.ofNat_add]; rfl]
    rw [BitVec.or_assoc, BitVec.or_assoc, BitVec.or_comm ((m a).zeroExtend 64)]

private theorem word_byte (x : BitVec 8) : word x.toNat = x.zeroExtend 64 := by
  simp [word]

private theorem word_shift (n : Nat) : word (n <<< 8) = word n <<< 8 := by
  rw [Nat.shiftLeft_eq, word, BitVec.ofNat_mul, BitVec.shiftLeft_eq_mul_twoPow]
  rfl

/-- Any successful little-endian decoding agrees with a memory read of the
same bytes, with high bits truncated to the machine word. -/
theorem read_field_eq {m : Memory} {a : Word} {n : Nat} {bytes rest : List UInt8}
    {v : BitVec (8 * n)}
    (contents : ∀ (i : Nat) (hi : i < bytes.length), m (a + word i) = bytes[i].toBitVec)
    (decoded : decodeBitVecLE n bytes = some (v, rest)) :
    readLE m a n = word v.toNat := by
  induction n generalizing a bytes rest with
  | zero =>
    simp only [decodeBitVecLE, Option.some.injEq, Prod.mk.injEq] at decoded
    rw [← decoded.1]
    rfl
  | succ n ih =>
    cases bytes with
    | nil => simp [decodeBitVecLE, decodeByte] at decoded
    | cons b bs =>
      simp only [decodeBitVecLE, decodeByte, Option.bind_eq_bind, Option.bind_some,
        Option.pure_def] at decoded
      cases h : decodeBitVecLE n bs with
      | none => simp [h] at decoded
      | some pair =>
        obtain ⟨hi, tail⟩ := pair
        simp only [h, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at decoded
        have first : m a = b.toBitVec := by
          have e := contents 0 (by simp)
          rw [show a + word 0 = a from BitVec.add_zero _] at e
          exact e
        have more : ∀ (i : Nat) (h : i < bs.length), m (a + 1 + word i) = bs[i].toBitVec := by
          intro i hi
          rw [BitVec.add_assoc, BitVec.add_comm (1 : Word)]
          rw [show word i + 1 = word (i + 1) from BitVec.ofNat_add_ofNat i 1]
          exact contents (i + 1) (by simpa using hi)
        rw [read_cons, ih more h, first, ← decoded.1, BitVec.toNat_append]
        rw [show word (hi.toNat <<< 8 ||| b.toBitVec.toNat) =
          word (hi.toNat <<< 8) ||| word b.toBitVec.toNat from BitVec.ofNat_or,
          word_shift, word_byte]

/-- The script opcode selects a one-, two- or four-byte length field. -/
def Prefix (op : UInt8) (k : Nat) : Prop :=
  (op = 0x4c ∧ k = 1) ∨ (op = 0x4d ∧ k = 2) ∨ (op = 0x4e ∧ k = 4)

/-- The signed width stored in the Go table is the negated field size.
The Lean reader takes its payload length from the field for these opcodes. -/
theorem Prefix.width {op : UInt8} {k : Nat} (p : Prefix op k) :
    OpcodeTable.width op = -word k ∧ Token.lengthFieldSize op = k ∧
    Token.directPushLength op = none ∧ 1 ≤ k ∧ k ≤ 4 := by
  rcases p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- The decoded length read at a live cursor, before checking the signed
32-bit conversion or comparing it to the number of remaining bytes. -/
def payloadLen (m : Memory) (data : Word) (pos k : Nat) : Nat :=
  (readLE m (data + word (pos + 1)) k).toNat

/-- With a complete length field the machine reads an unsigned 32-bit
quantity and the Lean parser accepts exactly when the payload fits.
A truncated field fails before any payload is read. -/
theorem read_prefixed {m : Memory} {tok data : Word} {bytes : List UInt8} {pos k : Nat}
    {op : UInt8} (view : ScriptView m tok data bytes pos) (p : Prefix op k) :
    let n := payloadLen m data pos k
    let start := pos + 1 + k
    (k ≤ bytes.length - (pos + 1) → n < 2 ^ 32) ∧
    Token.read op (bytes.drop (pos + 1)) =
      if k ≤ bytes.length - (pos + 1) ∧ n ≤ bytes.length - start then
        some (⟨op, (bytes.drop start).take n⟩, bytes.drop (start + n))
      else none := by
  dsimp only
  obtain ⟨_, field, direct, _, max⟩ := p.width
  generalize tailEq : bytes.drop (pos + 1) = tail
  have length : tail.length = bytes.length - (pos + 1) := by rw [← tailEq, List.length_drop]
  by_cases fit : k ≤ bytes.length - (pos + 1)
  · obtain ⟨v, parsed⟩ := decodeBitVecLE_of_le_length k tail (by omega)
    have raw : ∀ (i : Nat) (hi : i < tail.length),
        m (data + word (pos + 1) + word i) = tail[i].toBitVec := by
      subst tail
      intro i hi
      rw [BitVec.add_assoc, word, word, ← BitVec.ofNat_add, List.getElem_drop]
      exact view.contents _ _
    have bound : v.toNat < 2 ^ 32 := lt_of_lt_of_le v.isLt (by
      apply Nat.pow_le_pow_right (by decide)
      omega)
    have size : payloadLen m data pos k = v.toNat := by
      rw [payloadLen, read_field_eq raw parsed, word, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]
    refine ⟨fun _ => size.symm ▸ bound, ?_⟩
    unfold Token.read
    rw [size]
    subst k
    rw [parsed, direct, ← tailEq]
    simp [fit, List.drop_drop]
  · have fail : decodeBitVecLE (Token.lengthFieldSize op) tail = none := by
      cases hd : decodeBitVecLE (Token.lengthFieldSize op) tail with
      | none => rfl
      | some pair =>
        obtain ⟨v, rest⟩ := pair
        have h := congrArg List.length (decodeBitVecLE_canonical _ _ _ _ hd)
        rw [List.length_append, encodeBitVecLE_length, field] at h
        omega
    exact ⟨fun h => (fit h).elim, by simp [Token.read, fail, fit]⟩

/-- The two signed Go checks reject every length with bit 31 set. On the
represented script domain they accept exactly the lengths that fit. -/
theorem signed_payload {n remaining : Nat} (fits : n < 2 ^ 32) (short : remaining < 2 ^ 31) :
    (signed32 (word n) ≤ signed32 (word remaining) ∧ 0 ≤ signed32 (word n)) ↔
      n ≤ remaining := by
  have small (x : Nat) (h : x < 2 ^ 32) : ((word x).truncate 32).toNat = x := by
    simp [word, BitVec.truncate]
    omega
  unfold signed32
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond ((word remaining).truncate 32),
    small n fits, small remaining (by omega)]
  split_ifs <;> omega

/-- A nonnegative length in the int32 range is unchanged by MOVSXD or ADDIW. -/
theorem extend_small {n : Nat} (fit : n < 2 ^ 31) :
    ((word n).truncate 32).signExtend 64 = word n := by
  have repr : ((word n).truncate 32).toInt = (n : Int) := by
    rw [word, BitVec.truncate, BitVec.setWidth_ofNat_of_le (by decide), ← BitVec.ofInt_natCast]
    apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega
  rw [BitVec.signExtend, repr, BitVec.ofInt_natCast]

private theorem offsetMask (x y : Word) (ne : y ≠ 0) (fit : y < 0x8000000000000000) :
    x &&& (-y).sshiftRight 63 = x := by
  bv_decide

/-- Go keeps the old base when a subslice has zero capacity. Every positive
remaining capacity selects the new offset. -/
theorem guarded_offset (off : Word) {remaining : Nat} (bound : remaining < 2 ^ 63) :
    off &&& (-(word remaining)).sshiftRight 63 =
      if remaining = 0 then 0 else off := by
  by_cases z : remaining = 0
  · subst remaining
    rw [ite_eq_left rfl]
    exact BitVec.and_zero
  rw [ite_eq_right z]
  apply offsetMask
  · intro eq
    have h := congrArg BitVec.toNat eq
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h
    change remaining = 0 at h
    exact z h
  · change (BitVec.ofNat 64 remaining).toNat < 2 ^ 63
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : remaining < 2 ^ 64)]

/-- Slice bounds written as a word decrement are natural subtraction when
the original byte index is live. -/
theorem remainder {pos size : Nat} (lt : pos < size) :
    word (size - pos) + (-1) = word (size - (pos + 1)) := by
  rw [BitVec.add_neg_eq_sub, ← Nat.sub_sub]
  exact word_sub (by omega : 1 ≤ size - pos)

/-- All three PUSHDATA widths are negative signed Go words. -/
theorem Prefix.negative {op : UInt8} {k : Nat} (p : Prefix op k) :
    (-word k).toInt < 0 := by
  rcases p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

end BtcLean.Impl.ISA.Tokenizer
