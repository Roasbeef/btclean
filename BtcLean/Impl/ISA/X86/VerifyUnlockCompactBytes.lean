import BtcLean.Impl.ISA.X86.VerifyUnlockCompactFrame
import BtcLean.Impl.ISA.SerializerCompact

/-!
  # The exact bytes passed to the CompactSize writer

  Both multi-byte cases use two calls and two different local addresses.
  Only the concatenation of the respective slices is a wire count.

  Checked claims:
  * The first call passes the single count byte or an FD or FE marker.
  * The next call passes two or four low bytes in little-endian order.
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
theorem compactDirect (m : Memory) (link : Word) (small : n < 253)
    (nested : Bool := false) :
    ShaReply.argument (writeMem m (countBase nested) (countBase nested + 6) 1 (word n) link)
      (countBase nested + 6) 1 = CompactSize.encode (UInt64.ofNat n) := by
  cases nested <;> exact SerializerCompact.short small rfl

/-- The medium arm's first write contains just its FD marker. -/
theorem compactMarker (m : Memory) (link : Word) (nested : Bool := false) :
    ShaReply.argument (writeMem m (countBase nested) (countBase nested + 7) 1 253 link)
      (countBase nested + 7) 1 = [0xfd] := by
  cases nested <;> rfl

/-- The medium arm's second write supplies the count in little-endian order. -/
theorem compactPayload (m : Memory) (link : Word) (n : Nat)
    (nested : Bool := false) :
    ShaReply.argument (writeMem m (countBase nested) (countBase nested + 10) 2 (word n) link)
      (countBase nested + 10) 2 = CompactSize.encodeFixedWidth 2 (UInt64.ofNat n) := by
  apply SerializerCompact.read16 (v := UInt16.ofBitVec ((word n).truncate 16))
  have two (base v : Word) : (readLE (storeLE 2 m base v) base 2).truncate 16 =
      v.truncate 16 := by
    have addr (i : Nat) : (base + BitVec.ofNat 64 i - base) = BitVec.ofNat 64 i := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel]
    simp (config := { decide := true }) only [readLE, storeLE, addr, ↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    interval_cases i <;> simp
  have disj : DisjointRead (countBase nested - 8) 8 (countBase nested + 10) 2 := by
    cases nested <;> exact separate (by decide) (by decide) (by decide)
  rw [writeMem, disj.read_store]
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

/-- The largest supported count uses a separate FE marker. -/
theorem compactMarker32 (m : Memory) (link : Word) (nested : Bool) :
    ShaReply.argument (writeMem m (countBase nested) (countBase nested + 9) 1 254 link)
      (countBase nested + 9) 1 = [0xfe] := by
  cases nested <;> rfl

/-- The four stored bytes immediately before the second call have
the canonical little-endian count representation. -/
theorem compactPayload32 (m : Memory) (link : Word) (n : Nat) (nested : Bool) :
    ShaReply.argument (writeMem m (countBase nested) (countBase nested + 12) 4 (word n) link)
      (countBase nested + 12) 4 = CompactSize.encodeFixedWidth 4 (UInt64.ofNat n) := by
  apply SerializerWord.read32 (v := UInt32.ofBitVec ((word n).truncate 32))
  have disj : DisjointRead (countBase nested - 8) 8 (countBase nested + 12) 4 := by
    cases nested <;> exact separate (by decide) (by decide) (by decide)
  rw [writeMem, disj.read_store, Btcd.RiscV.readLE_store32]

/-- From 65536 through the transaction bound, FE and the low four
bytes are the exact CompactSize encoding. -/
theorem compactWide (large : 65536 ≤ n) (small : n ≤ 2 ^ 20) :
    CompactSize.encode (UInt64.ofNat n) =
      [0xfe] ++ CompactSize.encodeFixedWidth 4 (UInt64.ofNat n) := by
  have h : (UInt64.ofNat n).toNat = n := Nat.mod_eq_of_lt (by omega)
  have lo : ¬UInt64.ofNat n < 253 := by
    rw [UInt64.lt_iff_toNat_lt, h]
    exact Nat.not_lt_of_le (le_trans (by decide) large)
  have mid : ¬UInt64.ofNat n < 2 ^ 16 := by
    rw [UInt64.lt_iff_toNat_lt, h]
    exact Nat.not_lt_of_le large
  have hi : UInt64.ofNat n < 2 ^ 32 := by
    exact UInt64.lt_iff_toNat_lt.mpr (h.trans_lt (show n < 2 ^ 32 by omega))
  rw [CompactSize.encode, ite_eq_right lo, ite_eq_right mid, ite_eq_left hi]
  rfl

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
