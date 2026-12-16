import BtcLean.Impl.ISA.ShaStream
import BtcLean.Impl.ISA.LegacyBuffer

/-!
  # Publishing an incremental digest state

  Checked claims:
  * All eight little-endian word stores recover exactly the input state.
  * Only the active block prefix is used when reading back the block.
  * Writes to the state, prefix and counters stay inside the receiver.
-/

namespace BtcLean.Impl.ISA.ShaStream

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {m heap : Memory} {ptr src len base : Word} {bytes input : List UInt8} {size : Nat}

private def storeWords (m : Memory) (ptr : Word) (state : Array UInt32) : Nat → Memory
  | 0 => m
  | n + 1 => storeLE 4 (storeWords m ptr state n) (ptr + word (4 * n))
      (state[n]!.toBitVec.zeroExtend 64)

private theorem words_frame (m : Memory) (ptr : Word) (state : Array UInt32) (n : Nat)
    (fit : n ≤ 8) : Framed m (storeWords m ptr state n) ptr 32 := by
  induction n with
  | zero => exact fun _ _ _ => rfl
  | succ n ih =>
    rw [storeWords]
    exact Framed.write (by simp only [word, BitVec.toNat_ofNat]; omega) (ih (by omega))

private theorem words_read (m : Memory) (ptr : Word) (state : Array UInt32) (n : Nat)
    (fit : n ≤ 8) (i : Nat) (hi : i < n) :
    (readLE (storeWords m ptr state n) (ptr + word (4 * i)) 4).truncate 32 =
      state[i]!.toBitVec := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [storeWords]
    by_cases same : i = n
    · subst i
      rw [readLE_store32]
      simp
    · have gap : DisjointRead (ptr + word (4 * n)) 4 (ptr + word (4 * i)) 4 := by
        apply DisjointRead.atOffsets
        intro j
        simp only [word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      rw [gap.read_store]
      exact ih (by omega) (by omega)

/-- Store the eight words, pending block prefix, used count and total count. -/
def publish (m : Memory) (ptr : Word) (state : Array UInt32) (tail : List UInt8)
    (total : Word) : Memory :=
  let limbs := storeWords m ptr state 8
  let block := LegacyBuffer.replace limbs (ptr + 32) (word tail.length)
    fun i => tail[i.toNat]!.toBitVec
  storeLE 8 (storeLE 8 block (ptr + 96) (word tail.length)) (ptr + 104) total

private theorem fits_tail {tail : List UInt8} (fit : tail.length < 64) :
    (word tail.length).toNat = tail.length :=
  Nat.mod_eq_of_lt (show tail.length < 2 ^ 64 by omega)

private theorem active_frame (m : Memory) (ptr : Word) (state : Array UInt32) (tail : List UInt8)
    (total : Word) (fit : tail.length < 64) :
    Framed m (publish m ptr state tail total) ptr 112 := by
  intro a n gap
  have clear : DisjointRead (ptr + 32) (word tail.length).toNat a n :=
    gap.storeField 32 _ (by rw [fits_tail fit]; omega)
  rw [publish]
  erw [(gap.storeField 104 8 (by decide)).read_store, (gap.storeField 96 8 (by decide)).read_store,
    LegacyBuffer.replace_frame _ _ _ _ a n clear]
  exact words_frame m ptr state 8 (by decide) _ _ (fun i hi => Nat.le_trans (by decide) (gap i hi))

/-- A published stream leaves every read outside the 120-byte digest untouched. -/
theorem publish_frame (m : Memory) (ptr : Word) (state : Array UInt32) (tail : List UInt8)
    (total : Word) (fit : tail.length < 64) :
    Framed m (publish m ptr state tail total) ptr 120 := by
  intro a n gap
  exact active_frame m ptr state tail total fit a n fun j hj => Nat.le_trans (by decide) (gap j hj)

/-- Publishing the complete state and pending bytes produces a valid stream. -/
theorem publish_at (m : Memory) (ptr : Word) (bytes : List UInt8)
    (bound : bytes.length < 2 ^ 64) (variant : m (ptr + 112) = 0) :
    At (publish m ptr (Sha256.running bytes) (Sha256.pending bytes) (word bytes.length)) ptr
      bytes := by
  have fit := Sha256.pending_lt bytes
  refine ⟨bound, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    have left : DisjointRead (ptr + 32) (word (Sha256.pending bytes).length).toNat
        (ptr + word (4 * j.val)) 4 := by
      rw [fits_tail fit]
      apply DisjointRead.atOffsets
      intro k
      simp only [word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat,
        show (32 : Word).toNat = 32 from rfl]
      omega
    have gap (d : Word) (lo : 96 ≤ d.toNat) (hi : d.toNat ≤ 104) :
        DisjointRead (ptr + d) 8 (ptr + word (4 * j.val)) 4 := by
      apply DisjointRead.atOffsets
      intro k
      simp only [word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [publish, (gap 104 (by decide) (by decide)).read_store,
      (gap 96 (by decide) (by decide)).read_store, LegacyBuffer.replace_frame _ _ _ _ _ _ left]
    exact words_read _ _ _ 8 (by decide) j.val j.isLt
  · intro j hj
    have gap (d : Word) (lo : 96 ≤ d.toNat) (hi : d.toNat ≤ 104) :
        DisjointRead (ptr + d) 8 (ptr + 32) 64 := by
      apply DisjointRead.atOffsets
      intro k
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat,
        show (32 : Word).toNat = 32 from rfl]
      omega
    have same (m : Memory) (d v : Word) (lo : 96 ≤ d.toNat) (hi : d.toNat ≤ 104) :
        storeLE 8 m (ptr + d) v (ptr + 32 + word j) = m (ptr + 32 + word j) := by
      have written : Framed m (storeLE 8 m (ptr + d) v) (ptr + d) 8 :=
        fun _ _ h => h.read_store _ _
      exact written.byte (gap d lo hi) (hj.trans fit)
    rw [publish, same _ 104 _ (by decide) (by decide), same _ 96 _ (by decide) (by decide),
      LegacyBuffer.replace_byte _ _ (by rw [fits_tail fit]; exact hj)]
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      getElem!_pos (Sha256.pending bytes) _ hj]
  · rw [publish, DisjointRead.read_field _ ptr 104 96 _ 8 8 (by decide), Scan.read_eight]
  · rw [publish, Scan.read_eight]
  · have outside : DisjointRead ptr 112 (ptr + 112) 1 := by
      simpa using (DisjointRead.atOffsets ptr (dst := 0) (width := 112)
        (src := 112) (count := 1) (by decide))
    have same := (active_frame m ptr (Sha256.running bytes) _ (word bytes.length) fit).byte
      outside (show 0 < 1 by decide)
    rw [show word 0 = 0#64 from rfl, BitVec.add_zero] at same
    exact same.trans variant

end BtcLean.Impl.ISA.ShaStream
