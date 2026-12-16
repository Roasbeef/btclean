import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterCompactSites
import BtcLean.Impl.ISA.SerializerCompact

/-!
  # The measured byte slices of RV64 WriteCompactSize

  The marker and payload arrive at separate calls on separate
  addresses. The proof reads each slice after its own store and
  joins them in execution order.

  Checked claims:
  * The first slice is the complete short encoding or exactly the marker.
  * The payload slice is the low two or four bytes in wire order.
  * The two slices together equal the independent CompactSize encoding.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access readable writable executable imageIndex)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)
open Core.Legacy (transaction HeaderAt caller)

set_option maxRecDepth 65536

variable {nested : Bool}
variable {r q : Nat → Word} {m heap : Memory} {s t u v w : State}
variable {hash bytes : List UInt8} {ret : Word} {n : Nat}

/-- The short case submits the entire encoding. Otherwise the
first write submits only the marker. -/
def firstChunk (n : Nat) : List UInt8 :=
  if n < 253 then CompactSize.encode (UInt64.ofNat n)
  else if n < 2 ^ 16 then [0xfd] else [0xfe]

/-- The payload consists of the indicated low bytes of the count. -/
def payloadChunk (n : Nat) : List UInt8 :=
  CompactSize.encodeFixedWidth (payloadSize n) (UInt64.ofNat n)

/-- The first one-byte store gives exactly the intended argument. -/
theorem first_argument (m : Memory) (n : Nat) :
    ShaReply.argument (storeLE 1 m (firstSlot n nested) (firstByte n))
      (firstSlot n nested) 1 = firstChunk n := by
  unfold firstSlot firstByte firstChunk
  split_ifs with small medium
  · cases nested <;> exact SerializerCompact.short small rfl
  · cases nested <;> rfl
  cases nested <;> rfl

/-- The first chunk has one byte for all three count widths. -/
theorem first_length (n : Nat) : (firstChunk n).length = 1 := by
  rw [← first_argument (nested := false) (fun _ => 0), ShaReply.argument, List.length_ofFn]
  rfl

/-- The stored two or four bytes give exactly the requested payload. -/
theorem payload_argument (m : Memory) (n : Nat) :
    ShaReply.argument (storeLE (payloadSize n) m (payloadSlot n nested) (word n))
      (payloadSlot n nested) (word (payloadSize n)) = payloadChunk n := by
  unfold payloadChunk payloadSize payloadSlot
  split
  · apply SerializerCompact.read16 (v := UInt16.ofBitVec ((word n).truncate 16))
    let data := word n
    change (readLE (storeLE 2 m (countFrame nested + 10) data)
      (countFrame nested + 10) 2).truncate 16 = data.truncate 16
    have slot (i : Nat) : (countFrame nested + 10 + BitVec.ofNat 64 i - (countFrame nested + 10)) =
        BitVec.ofNat 64 i := by rw [BitVec.add_comm, BitVec.add_sub_cancel]
    simp (config := { decide := true }) only [readLE, storeLE, slot, ↓reduceIte]
    bv_decide
  exact SerializerWord.read32 (v := UInt32.ofBitVec ((word n).truncate 32))
    (readLE_store32 _ _ _)

/-- For every count from 253 through the unsigned word bound the
first slice and payload together are the canonical encoding. -/
theorem join_count (lo : 253 ≤ n) (hi : n < 2 ^ 32) :
    firstChunk n ++ payloadChunk n = CompactSize.encode (UInt64.ofNat n) := by
  have same : (UInt64.ofNat n).toNat = n := Nat.mod_eq_of_lt (by omega)
  have large : ¬ UInt64.ofNat n < 253 := by
    rw [UInt64.lt_iff_toNat_lt, same]
    exact Nat.not_lt.mpr lo
  have bound : UInt64.ofNat n < 2 ^ 32 := UInt64.lt_iff_toNat_lt.mpr (same.trans_lt hi)
  rw [firstChunk, payloadChunk, payloadSize, CompactSize.encode, ite_eq_right (Nat.not_lt.mpr lo),
    ite_eq_right large, ite_eq_left bound]
  have mid : UInt64.ofNat n < 2 ^ 16 ↔ n < 2 ^ 16 := by
    rw [UInt64.lt_iff_toNat_lt, same]; rfl
  simp only [mid]
  split <;> rfl

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
