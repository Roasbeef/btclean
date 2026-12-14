import BtcLean.Impl.ISA.Core.ShaState

/-!
  # The Core SHA-256 chaining words

  Core stores the eight 32-bit state words in little-endian order
  at the start of the receiver.

  Checked claims:
  * An initialized receiver decodes to the independent IV.
  * Saving any eight words and reading them recovers those words.
  * Saving the state preserves reads outside the first 32 bytes.
-/

namespace BtcLean.Impl.ISA.Core.Sha

open BtcLean.Impl.Btcd.RiscV
open Tokenizer (word)
open Scan (Framed)
open BtcLean.Sha256

variable {m heap : Memory} {ctx src len dest base : Word} {bytes : List UInt8} {n : Nat}

/-- The eight chaining words as they appear in the receiver. -/
def chaining (m : Memory) (ctx : Word) : Array UInt32 :=
  Array.ofFn fun i : Fin 8 =>
    UInt32.ofBitVec ((readLE m (ctx + word (4 * i.val)) 4).truncate 32)

/-- The constructor's eight stored words give the initial state. -/
theorem Initial.words (h : Initial m ctx) : chaining m ctx = initialHash := by
  apply Array.ext (by rw [chaining, Array.size_ofFn]; rfl)
  intro i hi _
  rw [chaining, Array.size_ofFn] at hi
  simp only [chaining, Array.getElem_ofFn]
  exact congrArg UInt32.ofBitVec (h.1 ⟨i, hi⟩)

private def storeWords (m : Memory) (ctx : Word) (s : Array UInt32) : Nat → Memory
  | 0 => m
  | k + 1 => storeLE 4 (storeWords m ctx s k) (ctx + word (4 * k))
      (s[k]!.toBitVec.zeroExtend 64)

private theorem storeReads (s : Array UInt32) (hk : n ≤ 8) {i : Nat} (hi : i < n) :
    (readLE (storeWords m ctx s n) (ctx + word (4 * i)) 4).truncate 32 = s[i]!.toBitVec := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [storeWords]
    by_cases top : i = k
    · subst k
      rw [readLE_store32]
      simp
    have gap : DisjointRead (ctx + word (4 * i)) 4 (ctx + word (4 * k)) 4 := by
      apply DisjointRead.atOffsets
      intro j
      simp only [word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [gap.flip.read_store]
    exact ih (by omega) (by omega)

/-- The chaining area occupies precisely the first 32 bytes. -/
def save (m : Memory) (ctx : Word) (s : Array UInt32) : Memory :=
  storeWords m ctx s 8

/-- A state saved by the service reads back as the same eight words. -/
theorem chaining_save (m : Memory) (ctx : Word) {s : Array UInt32} (size : s.size = 8) :
    chaining (save m ctx s) ctx = s := by
  apply Array.ext (by rw [chaining, Array.size_ofFn, size])
  intro i _ hi
  have eq := storeReads (m := m) (ctx := ctx) (i := i) s (by rfl) (hi.trans_eq size)
  simpa [chaining, save, getElem!_pos s i hi] using congrArg UInt32.ofBitVec eq

/-- Saving the state leaves the entire buffer and count available. -/
theorem saveFramed (m : Memory) (ctx : Word) (s : Array UInt32) :
    Framed m (save m ctx s) ctx 32 := by
  suffices h : ∀ i ≤ 8, Framed m (storeWords m ctx s i) ctx 32 from h 8 (by rfl)
  intro i hi
  induction i with
  | zero => exact fun _ _ _ => rfl
  | succ k ih =>
    rw [storeWords]
    apply Framed.write _ (ih (by omega))
    simp only [word, BitVec.toNat_ofNat]
    omega

end BtcLean.Impl.ISA.Core.Sha
