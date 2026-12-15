import BtcLean.Impl.ISA.Initial

/-!
  # Memory effects of the legacy script buffers

  The Go slice allocation clears the requested capacity in bytes.
  Moving bytes uses the source as it stood before the first write.
  Each target supplies the actual call, writable storage, readable
  source, length bound and register effects separately.

  Checked claims:
  * Every allocated byte is zero and every moved byte equals its
    source, even when the source and destination overlap.
  * Disjoint reads survive both operations.
  * Moving bytes directly after a prefix gives their concatenation.
-/

namespace BtcLean.Impl.ISA.LegacyBuffer

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {m : Memory} {dst src n : Word}

/-- Replace exactly the destination range, indexing the supplied
bytes by their offsets from the start of the range. -/
def replace (m : Memory) (dst n : Word) (data : Memory) : Memory :=
  fun x => if (x - dst).toNat < n.toNat then data (x - dst) else m x

/-- The requested capacity of a fresh byte slice starts at zero. -/
def clear (m : Memory) (dst n : Word) : Memory := replace m dst n fun _ => 0

/-- The move copies the incoming bytes even when the ranges overlap. -/
def move (m : Memory) (dst src n : Word) : Memory :=
  replace m dst n fun off => m (src + off)

/-- The destination holds the supplied byte at every in-range offset. -/
theorem replace_byte (data : Memory) (j : Nat) (hj : j < n.toNat) :
    replace m dst n data (dst + word j) = data (word j) := by
  rw [replace, BitVec.add_comm, BitVec.add_sub_cancel, ite_eq_left]
  rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hj.trans n.isLt)]
  exact hj

/-- Only reads intersecting the destination range can change. -/
theorem replace_frame (m : Memory) (dst n : Word) (data : Memory) :
    Framed m (replace m dst n data) dst n.toNat := by
  intro a size gap
  induction size with
  | zero => rfl
  | succ size ih =>
    rw [readLE, readLE, ih (fun j hj => gap j (by omega))]
    simp only [replace, ite_eq_right (Nat.not_lt.mpr (gap size (by omega)))]

/-- Each byte of the supplied allocation is zero. -/
theorem clear_byte (j : Nat) (hj : j < n.toNat) :
    clear m dst n (dst + word j) = 0 :=
  replace_byte (fun _ => 0) j hj

/-- A move preserves the original source byte at the new offset. -/
theorem move_byte (j : Nat) (hj : j < n.toNat) :
    move m dst src n (dst + word j) = m (src + word j) :=
  replace_byte (fun off => m (src + off)) j hj

/-- Every read disjoint from the allocation sees its original value. -/
theorem clear_frame (m : Memory) (dst n : Word) :
    Framed m (clear m dst n) dst n.toNat :=
  replace_frame m dst n (fun _ => 0)

/-- Every read disjoint from the move destination sees its original value. -/
theorem move_frame (m : Memory) (dst src n : Word) :
    Framed m (move m dst src n) dst n.toNat :=
  replace_frame m dst n (fun off => m (src + off))

/-- Appending the measured input at the first byte after an existing
prefix yields exactly the concatenation in address order. -/
theorem move_append {pre bytes : List UInt8}
    (header : ∀ k (hk : k < pre.length), m (dst + word k) = pre[k].toBitVec)
    (source : ∀ k (hk : k < bytes.length), m (src + word k) = bytes[k].toBitVec)
    (length : n.toNat = bytes.length) (bound : pre.length + bytes.length < 2 ^ 64)
    (k : Nat) (hk : k < (pre ++ bytes).length) :
    move m (dst + word pre.length) src n (dst + word k) = (pre ++ bytes)[k].toBitVec := by
  by_cases h : k < pre.length
  · have gap : DisjointRead (dst + word pre.length) n.toNat dst pre.length := by
      intro j hj
      rw [← BitVec.sub_sub, BitVec.add_comm dst _, BitVec.add_sub_cancel]
      simp only [word, BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    rw [(move_frame m _ src n).byte gap h, List.getElem_append_left h]
    exact header k h
  rw [List.length_append] at hk
  have le := Nat.le_of_not_gt h
  have off : dst + word k = dst + word pre.length + word (k - pre.length) := by
    rw [BitVec.add_assoc, word, word, word, ← BitVec.ofNat_add, Nat.add_sub_of_le le]
  rw [off, move_byte _ (by omega), List.getElem_append_right le]
  exact source _ _

end BtcLean.Impl.ISA.LegacyBuffer
