import BtcLean.Impl.ISA.Core.ShaCopy
import BtcLean.Impl.ISA.Core.ShaDigest
import BtcLean.Impl.ISA.ShaStream
import Mathlib.Tactic.IntervalCases

/-!
  # The steps of a Go SHA-256 digest

  The methods of btcd's digest compress full blocks and keep the rest in the
  buffer. In between, the two counts of the record do not fit the bytes that
  the state already covers.

  Checked claims:
  * A copy into the buffer adds bytes to the state if no block becomes full.
  * The block function adds the bytes of full blocks to the state.
  * With the right counts, the state is the stream of the message.
-/

namespace BtcLean.Impl.ISA.GoDigest

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core.Sha (chaining rounds slice slice_get slice_length slice_congr rounds_nil
  slice_add slice_changes chaining_changes byte_read)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The chaining words and the buffer of the digest at `d` cover the message. -/
structure Held (m : Memory) (d : Word) (msg : List UInt8) : Prop where
  /-- The chaining words after all full blocks. -/
  words : chaining m d = Sha256.running msg
  /-- The bytes after the full blocks. -/
  tail : slice m (d + 32#64) (msg.length % 64) = Sha256.pending msg

variable {m heap : Memory} {d : Word} {msg input : List UInt8} {n : Nat}

/-- The two ways to go over the blocks of a message agree. -/
theorem rounds_absorb (state : Array UInt32) (bytes : List UInt8) :
    rounds state bytes = Sha256.absorb state bytes := rfl

/-- A byte as a number of 64 bits. -/
theorem byte_zero {a : Word} : readLE m a 1 = 0#64 ↔ m a = 0 := by
  rw [readLE, readLE, Nat.mul_zero, BitVec.shiftLeft_zero, BitVec.add_zero]
  generalize m a = x
  constructor <;> intro h <;> bv_decide

/-- The stream of the digest covers its message. -/
theorem Held.of (h : ShaStream.At m d msg) : Held m d msg := by
  refine ⟨h.words, ?_⟩
  rw [← Sha256.pending_length]
  refine List.ext_getElem (slice_length _ _ _) fun i one two => ?_
  refine UInt8.toBitVec_inj.mp ?_
  rw [slice_get]
  exact h.tail i two

/-- A digest that covers a message and has the right counts. -/
theorem Held.stream (h : Held m d msg) (bound : msg.length < 2 ^ 64)
    (used : readLE m (d + 96#64) 8 = BitVec.ofNat 64 (msg.length % 64))
    (total : readLE m (d + 104#64) 8 = BitVec.ofNat 64 msg.length)
    (variant : readLE m (d + 112#64) 1 = 0#64) : ShaStream.At m d msg := by
  refine ⟨bound, fun j => ?_, fun j lt => ?_, ?_, total, byte_zero.mp variant⟩
  · rw [← h.words]
    simp [chaining]
  · have lt' := lt
    rw [Sha256.pending_length] at lt'
    have := slice_get m (d + 32#64) (i := j) (n := msg.length % 64)
      (by rw [slice_length]; exact lt')
    refine this.symm.trans ?_
    simp only [h.tail]
  · rw [Sha256.pending_length]
    exact used

/-- The bytes in the buffer do not fill a block. -/
theorem Held.short (h : Held m d msg) (small : msg.length % 64 + input.length < 64)
    (words : chaining heap d = chaining m d)
    (old : slice heap (d + 32#64) (msg.length % 64) = slice m (d + 32#64) (msg.length % 64))
    (new : slice heap (d + 32#64 + BitVec.ofNat 64 (msg.length % 64)) input.length = input) :
    Held heap d (msg ++ input) := by
  have len : (Sha256.pending msg ++ input).length < 64 := by
    rw [List.length_append, Sha256.pending_length]
    exact small
  constructor
  · rw [words, h.words, Sha256.running_append, Sha256.absorb_short _ _ len]
  · rw [Sha256.pending_append, List.length_append, show (msg.length + input.length) % 64 =
      msg.length % 64 + input.length by omega, slice_add, old, h.tail]
    refine (congrArg _ new).trans ?_
    generalize Sha256.pending msg ++ input = all at len ⊢
    rw [Sha256.pending, Nat.div_eq_of_lt len]
    rfl

/-- The bytes in the buffer and the new ones are full blocks. -/
theorem Held.full (h : Held m d msg) (whole : (msg.length + input.length) % 64 = 0)
    (words : chaining heap d =
      rounds (chaining m d) (slice m (d + 32#64) (msg.length % 64) ++ input)) :
    Held heap d (msg ++ input) := by
  constructor
  · rw [words, h.tail, h.words, rounds_absorb, Sha256.running_append]
  · have none : Sha256.pending (msg ++ input) = [] := by
      apply List.eq_nil_of_length_eq_zero
      rw [Sha256.pending_length, List.length_append, whole]
    rw [none, List.length_append, whole]
    rfl

/-- The state after changes behind the bytes in the buffer. -/
theorem Held.behind {qs : List (Word × Nat)} (h : Held m d msg) (keep : Changes qs m heap)
    (one : Clear qs d 32) (two : Clear qs (d + 32#64) (msg.length % 64)) : Held heap d msg :=
  ⟨(chaining_changes keep one).trans h.words, (slice_changes keep two).trans h.tail⟩

/-- The state after changes elsewhere. -/
theorem Held.changes {qs : List (Word × Nat)} (h : Held m d msg) (keep : Changes qs m heap)
    (gap : Clear qs d 96) : Held heap d msg := by
  have small : msg.length % 64 < 64 := Nat.mod_lt _ (by decide)
  refine ⟨(chaining_changes keep fun r mem i lt => gap r mem i (by omega)).trans h.words, ?_⟩
  exact (slice_changes keep (gap.field 32 _ (by omega))).trans h.tail

/-- A digest does not depend on changes elsewhere. -/
theorem stream_changes {qs : List (Word × Nat)} (h : ShaStream.At m d msg)
    (keep : Changes qs m heap) (gap : Clear qs d 120) : ShaStream.At heap d msg := by
  refine ((Held.of h).changes keep fun r mem i lt => gap r mem i (by omega)).stream h.bound
    ?_ ?_ ?_
  · rw [← Sha256.pending_length]
    exact (keep.read (gap.field 96 8 (by decide))).trans h.used
  · exact (keep.read (gap.field 104 8 (by decide))).trans h.total
  · exact (keep.read (gap.field 112 1 (by decide))).trans (byte_zero.mpr h.variant)

/-- A stored byte of a word as it is loaded again. -/
private theorem byte_swapped {x : Word} {w : BitVec 32}
    (h : x = ((w.signExtend 64 >>> 0).setWidth 8).setWidth 64) :
    UInt8.ofBitVec (x.setWidth 8) = (UInt32.ofBitVec w).toUInt8 := by
  apply UInt8.toBitVec_inj.mp
  rw [UInt32.toBitVec_toUInt8, h]
  change (_ : BitVec 8) = w.setWidth 8
  bv_decide

/-- A copy of a digest covers the same message. -/
theorem stream_copy {a : Word} (h : ShaStream.At m d msg)
    (same : ∀ i < 120, heap (a + word i) = m (d + word i)) : ShaStream.At heap a msg := by
  have read (off n : Nat) (fits : off + n ≤ 120) :
      readLE heap (a + word off) n = readLE m (d + word off) n := by
    refine Core.Sha.read_moved fun i lt => ?_
    have := same (off + i) (by omega)
    rwa [word, BitVec.ofNat_add, ← BitVec.add_assoc, ← BitVec.add_assoc] at this
  refine ⟨h.bound, fun j => ?_, fun j lt => ?_, ?_, ?_, ?_⟩
  · rw [← h.limbs j, read _ _ (by omega)]
  · rw [← h.tail j lt]
    have small := Sha256.pending_lt msg
    have := same (32 + j) (by omega)
    rwa [word, BitVec.ofNat_add, ← BitVec.add_assoc, ← BitVec.add_assoc] at this
  · exact (read 96 8 (by decide)).trans h.used
  · exact (read 104 8 (by decide)).trans h.total
  · exact (same 112 (by decide)).trans h.variant

/-- Four stored bytes of a word with the most significant byte first. -/
theorem slice_word {a x : Word}
    (b0 : readLE m a 1 = (((x.setWidth 32 >>> 24).signExtend 64 >>> 0).setWidth 8).setWidth 64)
    (b1 : readLE m (a + 1#64) 1 =
      (((x.setWidth 32 >>> 16).signExtend 64 >>> 0).setWidth 8).setWidth 64)
    (b2 : readLE m (a + 2#64) 1 =
      (((x.setWidth 32 >>> 8).signExtend 64 >>> 0).setWidth 8).setWidth 64)
    (b3 : readLE m (a + 3#64) 1 = ((x >>> 0).setWidth 8).setWidth 64) :
    slice m a 4 = Sha256.wordBytes (UInt32.ofBitVec (x.setWidth 32)) := by
  have zero : a + word 0 = a := BitVec.add_zero a
  have b3 : readLE m (a + 3#64) 1 =
      (((x.setWidth 32).signExtend 64 >>> 0).setWidth 8).setWidth 64 := by
    rw [b3]
    bv_decide
  simp only [slice, List.ofFn_succ, List.ofFn_zero, Sha256.wordBytes, Fin.val_zero, Fin.val_succ,
    zero]
  rw [byte_read m a, byte_read m (a + word (0 + 1)), byte_read m (a + word (0 + 1 + 1)),
    byte_read m (a + word (0 + 1 + 1 + 1)), byte_swapped b0]
  exact congrArg₂ _ rfl (congrArg₂ _ (byte_swapped b1) (congrArg₂ _ (byte_swapped b2)
    (congrArg₂ _ (byte_swapped b3) rfl)))

/-- The first bytes of a hash and four more. -/
theorem words_next {old : Memory} {a : Word} {i : Nat} (lt : i < 8)
    (first : slice m a (4 * i) = (Sha256.stateBytes (chaining old d)).take (4 * i))
    (keep : Changes [(a + word (4 * i), 4)] m heap)
    (next : slice heap (a + word (4 * i)) 4 =
      Sha256.wordBytes (UInt32.ofBitVec ((readLE old (d + word (4 * i)) 4).setWidth 32))) :
    slice heap a (4 * (i + 1)) = (Sha256.stateBytes (chaining old d)).take (4 * (i + 1)) := by
  have same : slice heap a (4 * i) = slice m a (4 * i) := by
    refine slice_congr fun j lt' => keep _ (List.forall_mem_singleton.mpr ?_)
    dsimp only [word]
    bv_omega
  rw [Nat.mul_succ, slice_add, next, same, first, ← Core.Sha.chaining_get old d lt]
  interval_cases i <;> rfl

/-- The hash is the state after the padded message. -/
theorem hash_running (msg : List UInt8) : Sha256.sha256 msg =
    Sha256.stateBytes (Sha256.running (msg ++ Sha256.padding msg.length)) := by
  rw [Sha256.running_append, Sha256.sha256_eq_running]

/-- The padded message consists of full blocks. -/
theorem padded_length (msg : List UInt8) :
    (msg ++ Sha256.padding msg.length).length % 64 = 0 := by
  rw [List.length_append]
  simp only [Sha256.padding, Sha256.word64Bytes, List.length_append, List.length_cons,
    List.length_replicate, List.length_nil]
  omega

/-- The number of bytes in front of the length in the padding. -/
def padSize (n : Nat) : Nat := if n % 64 < 56 then 56 - n % 64 else 120 - n % 64

/-- There is at least the byte 0x80, and the padding fits its array. -/
theorem padSize_bounds (n : Nat) : 0 < padSize n ∧ padSize n ≤ 64 := by
  unfold padSize
  split <;> omega

/-- The remainder by the size of a block. -/
theorem rest_word (n : Nat) (small : n < 2 ^ 63) :
    BitVec.ofNat 64 n &&& 63#64 = BitVec.ofNat 64 (n % 64) := by
  refine BitVec.eq_of_toNat_eq ?_
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact (Nat.and_two_pow_sub_one_eq_mod n 6).trans (Nat.mod_eq_of_lt (by omega)).symm

/-- The bytes in front of the length. -/
theorem slice_front {z : Nat} (mark : readLE m a 1 = 128#64)
    (zero : ∀ j < z, m (a + BitVec.ofNat 64 (1 + j)) = 0) :
    slice m a (1 + z) = 128 :: List.replicate z 0 := by
  have parts : slice m a 1 = [128] ∧ slice m (a + word 1) z = List.replicate z 0 := by
    refine ⟨?_, List.eq_replicate_iff.mpr ⟨slice_length _ _ _, fun b mem => ?_⟩⟩
    · refine List.ext_getElem rfl fun i lt _ => ?_
      obtain rfl : i = 0 := Nat.lt_one_iff.mp (by rwa [slice_length] at lt)
      refine UInt8.toBitVec_inj.mp ?_
      rw [slice_get, byte_read m]
      change ((readLE m (a + 0#64) 1).setWidth 8 : BitVec 8) = 128#8
      rw [BitVec.add_zero, mark]
      rfl
    · obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem mem
      have lt' : i < z := by rwa [slice_length] at lt
      refine UInt8.toBitVec_inj.mp ?_
      rw [slice_get, word, word, BitVec.add_assoc, ← BitVec.ofNat_add, zero _ lt']
      rfl
  rw [slice_add, parts.1, parts.2]
  rfl

/-- The padding of a message with `n` bytes that Go writes to an array of
zeros. The range `s` elsewhere may also change. -/
theorem slice_padding {a : Word} {s : Word × Nat} {x : BitVec 64} {t : Nat}
    (size : t = padSize n)
    (zero : ∀ j < 72, m (a + BitVec.ofNat 64 j) = 0)
    (keep : Changes [(a, 1), (a + BitVec.ofNat 64 t, 8), s] m heap)
    (gap : Clear [s] a 72) (mark : readLE heap a 1 = 128#64)
    (bits : x = BitVec.ofNat 64 n <<< 3)
    (last : ∀ i < 8, readLE heap (a + BitVec.ofNat 64 t + BitVec.ofNat 64 i) 1 =
      ((x >>> (56 - 8 * i)).setWidth 8).setWidth 64) :
    slice heap a (t + 8) = Sha256.padding n := by
  have bound := padSize_bounds n
  rw [← size] at bound
  have zeros : (64 - (n + 9) % 64) % 64 + 1 = t := by
    rw [size, padSize]
    split <;> omega
  generalize (64 - (n + 9) % 64) % 64 = z at zeros
  have count : (64 - (n + 9) % 64) % 64 = z := by
    rw [size, padSize] at zeros
    split at zeros <;> omega
  have front : slice heap a t = 128 :: List.replicate z 0 := by
    rw [← zeros, Nat.add_comm z 1]
    refine slice_front mark fun j lt => ?_
    rw [keep, zero _ (by omega)]
    refine List.forall_mem_cons.mpr ⟨?_, List.forall_mem_cons.mpr ⟨?_,
      List.forall_mem_singleton.mpr (gap s (.head _) _ (by omega))⟩⟩ <;>
      dsimp only <;> bv_omega
  have tail : slice heap (a + word t) 8 = Sha256.word64Bytes (UInt64.ofNat (n * 8)) := by
    have same : UInt64.ofNat (n * 8) = UInt64.ofBitVec x := by
      refine UInt64.toBitVec_inj.mp ?_
      rw [bits]
      refine BitVec.eq_of_toNat_eq ?_
      simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    rw [same]
    refine List.ext_getElem rfl fun i lt _ => ?_
    have lt : i < 8 := by rwa [slice_length] at lt
    refine UInt8.toBitVec_inj.mp ?_
    rw [slice_get, byte_read heap]
    refine (congrArg _ (last i lt)).trans ?_
    clear * - lt
    interval_cases i <;> simp [Sha256.word64Bytes]
  rw [slice_add, front, tail, Sha256.padding, count]

end BtcLean.Impl.ISA.GoDigest
