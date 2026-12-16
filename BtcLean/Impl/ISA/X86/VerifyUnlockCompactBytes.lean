import BtcLean.Impl.ISA.X86.VerifyUnlockCompactFrame
import BtcLean.Impl.ISA.SerializerCompact

/-!
  # The exact bytes passed to the CompactSize writer

  The medium case uses two calls and two different local addresses.
  Only the concatenation of the respective slices is a wire count.

  Checked claims:
  * The first call passes either the single count byte or the FD marker.
  * The next call passes exactly the low two bytes in little-endian order.
  * Their ordered concatenation equals the CompactSize codec output.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.Compact
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u t d ctor back call out : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {n : Nat} {bytes data : List UInt8} {start s w next : State} {scratch : Memory}

open BtcLean.Serialize

/-- The direct arm's one-byte argument is the canonical short encoding. -/
theorem compactDirect (m : Memory) (link : Word) (small : n < 253) :
    ShaReply.argument (writeMem m compactBase (compactBase + 6) 1 (word n) link)
      (compactBase + 6) 1 = CompactSize.encode (UInt64.ofNat n) := by
  exact SerializerCompact.short small rfl

/-- The medium arm's first write contains just its FD marker. -/
theorem compactMarker (m : Memory) (link : Word) :
    ShaReply.argument (writeMem m compactBase (compactBase + 7) 1 253 link)
      (compactBase + 7) 1 = [0xfd] := by
  rfl

/-- The medium arm's second write supplies the count in little-endian order. -/
theorem compactPayload (m : Memory) (link : Word) (n : Nat) :
    ShaReply.argument (writeMem m compactBase (compactBase + 10) 2 (word n) link)
      (compactBase + 10) 2 = CompactSize.encodeFixedWidth 2 (UInt64.ofNat n) := by
  apply SerializerCompact.read16 (v := UInt16.ofBitVec ((word n).truncate 16))
  change (readLE (storeLE 2 m (compactBase + 10) (word n)) (compactBase + 10) 2).truncate 16 =
    (word n).truncate 16
  have two (base v : Word) : (readLE (storeLE 2 m base v) base 2).truncate 16 =
      v.truncate 16 := by
    have addr (i : Nat) : (base + BitVec.ofNat 64 i - base) = BitVec.ofNat 64 i := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel]
    simp (config := { decide := true }) only [readLE, storeLE, addr, ↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    interval_cases i <;> simp
  exact two _ _

/-- Between 253 and 65535 the independently encoded count is the ordered
concatenation of the FD marker and the two-byte payload. -/
theorem compactMedium (large : 253 ≤ n) (small : n < 2 ^ 16) :
    CompactSize.encode (UInt64.ofNat n) =
      [0xfd] ++ CompactSize.encodeFixedWidth 2 (UInt64.ofNat n) := by
  have h : (UInt64.ofNat n).toNat = n := Nat.mod_eq_of_lt (by omega)
  have lo : ¬UInt64.ofNat n < 253 := by
    rw [UInt64.lt_iff_toNat_lt, h]
    exact Nat.not_lt_of_le large
  have hi : UInt64.ofNat n < 2 ^ 16 := UInt64.lt_iff_toNat_lt.mpr (h.trans_lt small)
  rw [CompactSize.encode, ite_eq_right lo, ite_eq_left hi]
  rfl

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
