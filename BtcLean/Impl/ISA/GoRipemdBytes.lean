import BtcLean.Impl.ISA.GoDigest
import BtcLean.Impl.ISA.GoShortStream

/-!
  # The bytes that Go writes for RIPEMD-160

  Sum first adds the byte 0x80 and zeros to the digest and then the length. It
  writes both to the same array. At the end, it writes the words of the state.
  The least significant byte of a number comes first.

  Checked claims:
  * The two parts are the padding of the message.
  * Four stored bytes are those of the word in the hash.
-/

namespace BtcLean.Impl.ISA.GoShortDigest

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core (ShortHash)
open BtcLean.Impl.ISA.Core.Sha (slice slice_get slice_length byte_read)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {m : Memory} {a : Word} {n : Nat}

/-- The length of the message in bits. The least significant byte is first. -/
theorem slice_bits {x : BitVec 64} (bits : x = BitVec.ofNat 64 n <<< 3)
    (last : ∀ i < 8, readLE m (a + BitVec.ofNat 64 i) 1 =
      ((x >>> (8 * i)).setWidth 8).setWidth 64) :
    slice m a 8 = (Sha256.word64Bytes (UInt64.ofNat (n * 8))).reverse := by
  have same : UInt64.ofNat (n * 8) = UInt64.ofBitVec x := by
    refine UInt64.toBitVec_inj.mp ?_
    rw [bits]
    refine BitVec.eq_of_toNat_eq ?_
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rw [same]
  refine List.ext_getElem rfl fun i lt _ => ?_
  have lt : i < 8 := by rwa [slice_length] at lt
  refine UInt8.toBitVec_inj.mp ?_
  rw [slice_get, byte_read m]
  refine (congrArg _ (last i lt)).trans ?_
  clear * - lt
  interval_cases i <;> simp [Sha256.word64Bytes]

/-- The two parts are the padding. -/
theorem padding_parts {z : Nat} (size : 1 + z = GoDigest.padSize n) :
    128 :: List.replicate z 0 ++ (Sha256.word64Bytes (UInt64.ofNat (n * 8))).reverse =
      ShortHash.ripemd160.padding n := by
  have count : (64 - (n + 9) % 64) % 64 = z := by
    rw [GoDigest.padSize] at size
    split at size <;> omega
  rw [ShortHash.padding, count]

private theorem byte_low {x : Word} {w : BitVec 32}
    (h : x = ((w.signExtend 64 >>> 0).setWidth 8).setWidth 64) :
    UInt8.ofBitVec (x.setWidth 8) = (UInt32.ofBitVec w).toUInt8 := by
  apply UInt8.toBitVec_inj.mp
  rw [UInt32.toBitVec_toUInt8, h]
  change (_ : BitVec 8) = w.setWidth 8
  bv_decide

/-- Four stored bytes of a word with the least significant byte first. -/
theorem slice_low {x : Word}
    (b0 : readLE m a 1 = ((x >>> 0).setWidth 8).setWidth 64)
    (b1 : readLE m (a + 1#64) 1 =
      (((x.setWidth 32 >>> 8).signExtend 64 >>> 0).setWidth 8).setWidth 64)
    (b2 : readLE m (a + 2#64) 1 =
      (((x.setWidth 32 >>> 16).signExtend 64 >>> 0).setWidth 8).setWidth 64)
    (b3 : readLE m (a + 3#64) 1 =
      (((x.setWidth 32 >>> 24).signExtend 64 >>> 0).setWidth 8).setWidth 64) :
    slice m a 4 = ShortHash.ripemd160.bytes (UInt32.ofBitVec (x.setWidth 32)) := by
  have b0 : readLE m a 1 =
      (((x.setWidth 32).signExtend 64 >>> 0).setWidth 8).setWidth 64 := by
    rw [b0]
    bv_decide
  have zero : a + word 0 = a := BitVec.add_zero a
  simp only [slice, List.ofFn_succ, List.ofFn_zero, ShortHash.bytes, Ripemd160.leWordBytes,
    Fin.val_zero, Fin.val_succ, zero]
  rw [byte_read m a, byte_read m (a + word (0 + 1)), byte_read m (a + word (0 + 1 + 1)),
    byte_read m (a + word (0 + 1 + 1 + 1)), byte_low b0]
  exact congrArg₂ _ rfl (congrArg₂ _ (byte_low b1) (congrArg₂ _ (byte_low b2)
    (congrArg₂ _ (byte_low b3) rfl)))

end BtcLean.Impl.ISA.GoShortDigest
