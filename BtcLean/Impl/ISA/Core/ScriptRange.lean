import BtcLean.Impl.ISA.Prefix
import BtcLean.Impl.ISA.Scan

/-!
  # The unread script range in Core

  The two Linux binaries compare the current pointer with the end.
  RV64 uses SUBW. The x86-64 code subtracts 64-bit pointers and tests
  the low 32 bits of the difference. This representation records the
  nonwrapping range and its byte contents, independently of the
  iterator object or the optional output vector.

  Checked claims:
  * The end comparison and signed and unsigned differences measure
    the unread suffix for any script shorter than 2^31 bytes.
  * Skipping a prefix retains the end pointer and represents the tail.
  * Reading a length from memory gives the same value as the Lean codec.
  * Exhaustion, a short length field and a short payload give distinct
    cursor equations. Successful reads skip the entire token.
-/

namespace BtcLean.Impl.ISA.Core

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word Prefix extend_small read_field_eq)
open BtcLean.Script BtcLean.Serialize

/-- A half-open range of script bytes whose length fits in a signed int. -/
structure ScriptRange (m : Memory) (p stop : Word) (bytes : List UInt8) : Prop where
  /-- The end pointer is the cursor plus the length without wraparound. -/
  span : stop.toNat = p.toNat + bytes.length
  /-- The difference fits in a signed 32-bit register. -/
  bound : bytes.length < 2 ^ 31
  /-- Each byte in the range equals the corresponding script byte. -/
  contents : ∀ i, ∀ hi : i < bytes.length, m (p + word i) = bytes[i].toBitVec

variable {m out : Memory} {p stop : Word} {bytes tail rest : List UInt8} {op : UInt8}
  {k : Nat}

/-- The three bytes strictly above the direct push range and at most
PUSHDATA4 select exactly the three supported prefix widths. -/
theorem prefix_of_range (lo : 75 < op.toNat) (hi : op.toNat ≤ 78) :
    ∃ k, Prefix op k := by
  have choices : op = 0x4c ∨ op = 0x4d ∨ op = 0x4e := by
    rw [← UInt8.toNat_inj, ← UInt8.toNat_inj, ← UInt8.toNat_inj]
    change op.toNat = 76 ∨ op.toNat = 77 ∨ op.toNat = 78
    omega
  rcases choices with rfl | rfl | rfl
  · exact ⟨1, .inl ⟨rfl, rfl⟩⟩
  · exact ⟨2, .inr (.inl ⟨rfl, rfl⟩)⟩
  · exact ⟨4, .inr (.inr ⟨rfl, rfl⟩)⟩

/-- The caller has reached the end exactly when no bytes remain. -/
theorem ScriptRange.empty (h : ScriptRange m p stop bytes) :
    stop = p ↔ bytes = [] := by
  rw [← BitVec.toNat_inj, h.span]
  simp

/-- At a live cursor, the address of the next byte precedes the end. -/
theorem ScriptRange.live (h : ScriptRange m p stop (op :: tail)) : p.toNat < stop.toNat := by
  rw [h.span, List.length_cons]
  omega

/-- The machine loads the opcode byte at a live cursor. -/
theorem ScriptRange.opcode (h : ScriptRange m p stop (op :: tail)) :
    readLE m p 1 = word op.toNat := by
  have byte := h.contents 0 (by simp)
  rw [show p + word 0 = p from BitVec.add_zero _] at byte
  rw [readByte, byte]
  change op.toBitVec.zeroExtend 64 = word op.toBitVec.toNat
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth_of_le (by decide), word, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by have := op.toBitVec.isLt; omega)]

/-- The full machine difference is the length of the suffix. -/
theorem ScriptRange.distance (h : ScriptRange m p stop bytes) :
    stop - p = word bytes.length := by
  rw [BitVec.sub_eq_iff_eq_add, BitVec.add_comm]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, h.span, word, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by have := h.bound; omega : bytes.length < 2 ^ 64), Nat.mod_eq_of_lt]
  rw [← h.span]
  exact stop.isLt

/-- A 32-bit difference sign-extended by RV64 SUBW is the same length. -/
theorem ScriptRange.subw (h : ScriptRange m p stop bytes) :
    ((stop - p).truncate 32).signExtend 64 = word bytes.length := by
  rw [h.distance, extend_small h.bound]

/-- Reading the low 32 bits of the difference as a signed integer gives the natural length. -/
theorem ScriptRange.signed (h : ScriptRange m p stop bytes) :
    ((stop - p).truncate 32).toInt = (bytes.length : Int) := by
  rw [h.distance, word, BitVec.truncate, BitVec.setWidth_ofNat_of_le (by decide),
    ← BitVec.ofInt_natCast]
  apply BitVec.toInt_ofInt_eq_self (by decide) <;> have := h.bound <;> omega

/-- Zero-extending the low 32 bits of the x86-64 difference gives the same length. -/
theorem ScriptRange.unsigned (h : ScriptRange m p stop bytes) :
    ((stop - p).truncate 32).zeroExtend 64 = word bytes.length := by
  rw [h.distance]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth_of_le (by decide)]
  have := h.bound
  simp [BitVec.truncate, word]
  omega

/-- Advancing by an in-range byte count represents exactly the remaining suffix. -/
theorem ScriptRange.drop (h : ScriptRange m p stop bytes) (le : k ≤ bytes.length) :
    ScriptRange m (p + word k) stop (bytes.drop k) := by
  have span := h.span
  have bound := h.bound
  have endFit := stop.isLt
  constructor
  · rw [List.length_drop, BitVec.toNat_add, word, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [List.length_drop]
    omega
  · intro i hi
    rw [BitVec.add_assoc, word, word, ← BitVec.ofNat_add, List.getElem_drop]
    exact h.contents _ _

/-- The bytes survive any operation preserving reads of the script range. -/
theorem ScriptRange.after (h : ScriptRange m p stop bytes)
    (keep : ∀ i, i < bytes.length → out (p + word i) = m (p + word i)) :
    ScriptRange out p stop bytes :=
  ⟨h.span, h.bound, fun i hi => (keep i hi).trans (h.contents i hi)⟩

/-- A complete prefix yields the unsigned 32-bit length loaded from memory
and the input for the payload test, including the exact unread suffix. -/
theorem ScriptRange.field (h : ScriptRange m p stop bytes) (kind : Prefix op k)
    (fit : k ≤ bytes.length) :
    let n := (readLE m p k).toNat
    n < 2 ^ 32 ∧ Token.read op bytes =
      if n ≤ (bytes.drop k).length then
        some (⟨op, (bytes.drop k).take n⟩, (bytes.drop k).drop n) else none := by
  dsimp only
  obtain ⟨_, width, direct, _, max⟩ := kind.width
  obtain ⟨v, parsed⟩ := decodeBitVecLE_of_le_length k bytes fit
  have bound : v.toNat < 2 ^ 32 := lt_of_lt_of_le v.isLt (by
    apply Nat.pow_le_pow_right (by decide)
    omega)
  rw [read_field_eq h.contents parsed, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨bound, ?_⟩
  subst k
  simp [Token.read, parsed, direct]

/-- A truncated length field makes the Lean reader fail before the payload. -/
theorem short_field (kind : Prefix op k) (short : bytes.length < k) :
    Token.read op bytes = none := by
  have fail : decodeBitVecLE (Token.lengthFieldSize op) bytes = none := by
    cases hd : decodeBitVecLE (Token.lengthFieldSize op) bytes with
    | none => rfl
    | some pair =>
      obtain ⟨v, rest⟩ := pair
      have eq := congrArg List.length (decodeBitVecLE_canonical _ _ _ _ hd)
      rw [List.length_append, encodeBitVecLE_length, kind.width.2.1] at eq
      omega
  simp [Token.read, fail]

/-- A failed call consumes the opcode and a complete length field,
if present. It never advances over a partial field or payload. -/
def failedAdvance : List UInt8 → Nat
  | [] => 0
  | b :: bs => if Token.lengthFieldSize b ≤ bs.length then 1 + Token.lengthFieldSize b else 1

/-- The token reader writes an iterator, a four-byte opcode and a Boolean
result. Even when it fails, the caller observes the updated iterator. -/
def ReadResult (bytes : List UInt8) (p cursor opcode value : Word) : Prop :=
  match Scan.read bytes with
  | none => value = 0 ∧ opcode = 0xff ∧ cursor = p + word (failedAdvance bytes)
  | some (t, _) => value = 1 ∧ opcode = word t.opcode.toNat ∧ cursor = p + word t.byteSize

/-- An empty range returns false without moving the iterator. -/
theorem ReadResult.empty (p : Word) : ReadResult [] p p 0xff 0 := by
  exact ⟨rfl, rfl, (BitVec.add_zero p).symm⟩

/-- A truncated field consumes just the opcode byte. -/
theorem ReadResult.short (kind : Prefix op k) (short : tail.length < k) :
    ReadResult (op :: tail) p (p + 1) 0xff 0 := by
  rw [ReadResult, Scan.read, short_field kind short]
  exact ⟨rfl, rfl, by rw [failedAdvance, kind.width.2.1, ite_eq_right (by omega)]; rfl⟩

/-- A non-push reads one byte and leaves the remaining script alone. -/
theorem ReadResult.single (large : 78 < op.toNat) :
    ReadResult (op :: tail) p (p + 1) (word op.toNat) 1 := by
  have ne (x : UInt8) (small : x.toNat ≤ 78) : op ≠ x := by
    intro eq
    rw [eq] at large
    omega
  have zero : Token.lengthFieldSize op = 0 := by
    simp [Token.lengthFieldSize, ne 0x4c (by decide), ne 0x4d (by decide), ne 0x4e (by decide)]
  have decoded : decodeBitVecLE (Token.lengthFieldSize op) tail = some (0, tail) := by
    rw [zero]
    rfl
  have parsed : Token.read op tail = some (⟨op, []⟩, tail) := by
    simp [Token.read, decoded, Token.directPushLength, show ¬ op.toNat ≤ 75 by omega]
  rw [ReadResult, Scan.read, parsed]
  exact ⟨rfl, rfl, by simp only [Token.byteSize, zero]; rfl⟩

/-- The decoded length and remaining payload check shared by direct
pushes and pushes with a complete length field. -/
def Payload (op : UInt8) (tail : List UInt8) (k n : Nat) : Prop :=
  Token.lengthFieldSize op = k ∧ k ≤ tail.length ∧ n < 2 ^ 32 ∧
    Token.read op tail = if n ≤ (tail.drop k).length then
      some (⟨op, (tail.drop k).take n⟩, (tail.drop k).drop n) else none

/-- A direct push needs no separate length field, including OP_0. -/
theorem Payload.direct (small : op.toNat ≤ 75) :
    Payload op tail 0 op.toNat := by
  have ne (x : UInt8) (large : 75 < x.toNat) : op ≠ x := by
    intro eq
    rw [eq] at small
    omega
  refine ⟨?_, Nat.zero_le _, by omega, ?_⟩
  · simp [Token.lengthFieldSize, ne 0x4c (by decide), ne 0x4d (by decide), ne 0x4e (by decide)]
  · simpa only [List.drop_zero] using Tokenizer.read_direct small tail

/-- PUSHDATA fetches the unsigned payload length from the next k bytes. -/
theorem Payload.prefixed (h : ScriptRange m p stop tail) (kind : Prefix op k)
    (fit : k ≤ tail.length) : Payload op tail k (readLE m p k).toNat :=
  ⟨kind.width.2.1, fit, h.field kind fit⟩

variable {n : Nat}

/-- Failure after reading a length field leaves the cursor at the start
of the missing payload and leaves the invalid opcode marker. -/
theorem Payload.short (h : Payload op tail k n) (short : (tail.drop k).length < n) :
    ReadResult (op :: tail) p (p + word (1 + k)) 0xff 0 := by
  rw [ReadResult, Scan.read, h.2.2.2, ite_eq_right (by omega)]
  exact ⟨rfl, rfl, by rw [failedAdvance, h.1, ite_eq_left h.2.1]⟩

/-- Success advances past all n data bytes even when a byte in the
payload would itself be a signature opcode. -/
theorem Payload.complete (h : Payload op tail k n) (fits : n ≤ (tail.drop k).length) :
    ReadResult (op :: tail) p (p + word (1 + k) + word n) (word op.toNat) 1 := by
  rw [ReadResult, Scan.read, h.2.2.2, ite_eq_left fits]
  refine ⟨rfl, rfl, ?_⟩
  simp only [Token.byteSize, h.1, List.length_take, Nat.min_eq_left fits, BitVec.add_assoc,
    word, BitVec.ofNat_add]

/-- After a successful call, the returned cursor and the unchanged end
pointer represent precisely the suffix for the next iteration. -/
theorem ReadResult.next {cursor opcode value : Word} {t : Token}
    (result : ReadResult (op :: tail) p cursor opcode value)
    (view : ScriptRange m p stop (op :: tail))
    (parsed : Token.read op tail = some (t, rest)) :
    value = 1 ∧ opcode = word op.toNat ∧ ScriptRange m cursor stop rest := by
  rw [ReadResult, Scan.read, parsed] at result
  obtain ⟨rfl, rfl, rfl⟩ := result
  obtain ⟨code, _, suffix, size⟩ := Token.read_consumes parsed
  refine ⟨rfl, by rw [code], ?_⟩
  rw [suffix]
  exact view.drop (by omega)

end BtcLean.Impl.ISA.Core
