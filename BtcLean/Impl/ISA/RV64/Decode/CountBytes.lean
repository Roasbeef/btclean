import BtcLean.Impl.ISA.RV64.Parse.DecodeWord
import BtcLean.Impl.ISA.Symbolic.ByteStrings

/-!
  # Counts in memory

  The function ReadVarIntBuf of btcd loads the bytes of a number one by one and
  puts them together.

  Checked claims:

  * `two_bytes`, `four_join`, `four_bytes`, `eight_bytes`: the result is the word
    in memory.
  * `store_four`, `bytes_four`: a stored word has the bytes from which it was
    loaded.
  * `first_byte`: the first byte is the byte in memory.
  * `count_small`, `count_two`, `count_four`, `count_eight`, `count_short`: the
    CompactSize decoder in terms of the first byte and of the word behind it.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Serialize

variable {m : Memory} {a : Word} {t : List UInt8} {n least : Nat} {h : UInt8}

/-- Two bytes form a word. -/
theorem two_bytes : ((readLE m a 1 ||| readLE m (a + 1#64) 1 <<< 8) <<< 48) >>> 48 =
    readLE m a 2 := by
  simp only [readLE, BitVec.add_zero, BitVec.ofNat_eq_ofNat]
  generalize m a = b₀
  generalize m (a + 1#64) = b₁
  bv_decide

/-- Four bytes form a word. -/
theorem four_join :
    readLE m (a + 3#64) 1 <<< 24 ||| (readLE m (a + 2#64) 1 <<< 16 |||
      (readLE m (a + 1#64) 1 <<< 8 ||| readLE m a 1)) = readLE m a 4 := by
  simp only [readLE, BitVec.add_zero, BitVec.ofNat_eq_ofNat]
  generalize m a = b₀
  generalize m (a + 1#64) = b₁
  generalize m (a + 2#64) = b₂
  generalize m (a + 3#64) = b₃
  bv_decide

/-- The upper half of the register is empty. -/
theorem four_bytes :
    ((readLE m (a + 3#64) 1 <<< 24 ||| (readLE m (a + 2#64) 1 <<< 16 |||
      (readLE m (a + 1#64) 1 <<< 8 ||| readLE m a 1))) <<< 32) >>> 32 = readLE m a 4 := by
  simp only [readLE, BitVec.add_zero, BitVec.ofNat_eq_ofNat]
  generalize m a = b₀
  generalize m (a + 1#64) = b₁
  generalize m (a + 2#64) = b₂
  generalize m (a + 3#64) = b₃
  bv_decide

/-- Eight bytes form a word. -/
theorem eight_bytes :
    readLE m (a + 7#64) 1 <<< 56 ||| (readLE m (a + 6#64) 1 <<< 48 |||
      (readLE m (a + 5#64) 1 <<< 40 ||| (readLE m (a + 4#64) 1 <<< 32 |||
      (readLE m (a + 3#64) 1 <<< 24 ||| (readLE m (a + 2#64) 1 <<< 16 |||
      (readLE m (a + 1#64) 1 <<< 8 ||| readLE m a 1)))))) = readLE m a 8 := by
  simp only [readLE, BitVec.add_zero, BitVec.ofNat_eq_ofNat]
  generalize m a = b₀
  generalize m (a + 1#64) = b₁
  generalize m (a + 2#64) = b₂
  generalize m (a + 3#64) = b₃
  generalize m (a + 4#64) = b₄
  generalize m (a + 5#64) = b₅
  generalize m (a + 6#64) = b₆
  generalize m (a + 7#64) = b₇
  bv_decide

/-- A stored word has the bytes from which it was loaded. -/
theorem store_four {heap : Memory} {b : Word} :
    Copy m (storeLE 4 heap b (readLE m a 4)) b a 4 := by
  intro i lt
  have at_ : (b + BitVec.ofNat 64 i - b).toNat = i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    omega
  simp only [storeLE, at_, lt, ite_true, readLE]
  interval_cases i <;>
    simp only [BitVec.add_zero, BitVec.ofNat_eq_ofNat, Nat.reduceMul]
  all_goals
    generalize m a = b₀
    generalize m (a + 1#64) = b₁
    generalize m (a + 2#64) = b₂
    generalize m (a + 3#64) = b₃
    bv_decide

/-- The word has the bytes of the stream. -/
theorem bytes_four {heap : Memory} {b : Word} (enough : 4 ≤ t.length)
    (copied : Symbolic.Bytes m a (t.take 4)) :
    Symbolic.Bytes (storeLE 4 heap b (readLE m a 4)) b (t.take 4) :=
  copied.copy (by simp [enough]) store_four

/-- A field of 32 bits as a word. -/
theorem field_word (x : UInt32) : x.toBitVec.setWidth 64 = BitVec.ofNat 64 x.toNat := by
  apply BitVec.eq_of_toNat_eq
  simp

/-- A field that was stored and loaded again. -/
theorem stored_word (x : UInt32) :
    ((BitVec.ofNat 64 x.toNat >>> 0).setWidth 32).setWidth 64 = BitVec.ofNat 64 x.toNat := by
  rw [← field_word]
  simp

/-- The first byte in memory. -/
theorem first_byte (copied : Symbolic.Bytes m a ((h :: t).take 1)) :
    readLE m a 1 = BitVec.ofNat 64 h.toNat := by
  have first := copied 0 (by simp)
  simp only [BitVec.add_zero, List.take_succ_cons, List.getElem_cons_zero] at first
  rw [BtcLean.Impl.Btcd.RiscV.readByte, first]
  exact BitVec.eq_of_toNat_eq (by simp)

/-- Bytes with the same word are equal. -/
theorem byte_eq {k : UInt8} (same : BitVec.ofNat 64 k.toNat = BitVec.ofNat 64 h.toNat) :
    h = k := by
  have eq := congrArg BitVec.toNat same
  have one := k.toNat_lt
  have two := h.toNat_lt
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at eq
  exact UInt8.toNat_inj.mp eq.symm

/-- One byte is enough for a small count. -/
theorem count_small (small : h.toNat < 253) :
    CompactSize.decode (h :: t) = some (h.toUInt64, t) := by
  have lt : h < 0xFD := UInt8.lt_iff_toNat_lt.mpr small
  simp [CompactSize.decode, lt]

private theorem fixed (enough : n ≤ t.length) (small : n ≤ 8)
    (copied : Symbolic.Bytes m a (t.take n)) :
    CompactSize.decodeFixedWidth n least t =
      if least ≤ (readLE m a n).toNat then some (⟨readLE m a n⟩, t.drop n) else none := by
  obtain ⟨v, found, value⟩ := Parse.decode_word enough copied
  rw [← readLE_toNat m a small] at value
  have wide : v.setWidth 64 = readLE m a n := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, value, Nat.mod_eq_of_lt (readLE m a n).isLt]
  simp only [CompactSize.decodeFixedWidth, found, Option.bind_eq_bind, Option.bind_some, value,
    wide]
  by_cases one : least ≤ (readLE m a n).toNat <;> simp [guard, one]

/-- A count of two bytes. -/
theorem count_two (enough : 2 ≤ t.length) (copied : Symbolic.Bytes m a (t.take 2)) :
    CompactSize.decode (253 :: t) = if 253 ≤ (readLE m a 2).toNat then
      some (⟨readLE m a 2⟩, t.drop 2) else none :=
  fixed (least := 253) enough (by decide) copied

/-- A count of four bytes. -/
theorem count_four (enough : 4 ≤ t.length) (copied : Symbolic.Bytes m a (t.take 4)) :
    CompactSize.decode (254 :: t) = if 65536 ≤ (readLE m a 4).toNat then
      some (⟨readLE m a 4⟩, t.drop 4) else none :=
  fixed (least := 65536) enough (by decide) copied

/-- A count of eight bytes. -/
theorem count_eight (enough : 8 ≤ t.length) (copied : Symbolic.Bytes m a (t.take 8)) :
    CompactSize.decode (255 :: t) = if 4294967296 ≤ (readLE m a 8).toNat then
      some (⟨readLE m a 8⟩, t.drop 8) else none :=
  fixed (least := 4294967296) enough (by decide) copied

/-- A marker without its number. -/
theorem count_short (mark : (h, n) ∈ [((253 : UInt8), 2), (254, 4), (255, 8)])
    (few : ¬ n ≤ t.length) : CompactSize.decode (h :: t) = none := by
  have short : ∀ least, CompactSize.decodeFixedWidth n least t = none := fun least => by
    simp [CompactSize.decodeFixedWidth, Parse.decode_short (by omega : t.length < n)]
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at mark
  rcases mark with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact short _

end BtcLean.Impl.ISA.RV64.Decode
