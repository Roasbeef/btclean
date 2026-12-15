import BtcLean.Impl.ISA.X86.CheckerInstructions
import BtcLean.Impl.ISA.X86.EvalCheckerShape

/-!
  # The complete local key copy on x86-64

  The checker copies four or eight whole words followed by one byte.
  The last store leaves the copied prefix intact.

  Checked claims:
  * All original bytes occur in order at the destination.
  * Every read outside the destination survives both stores.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Checker

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs obj : Word}

variable {src dst : Word} {count i : Nat}

/-- The key consists of whole words followed by a single byte. -/
def keyBytes (m : Memory) (src dst : Word) (count : Nat) : Memory :=
  storeLE 1 (copyWords m src dst count) (dst + word (8 * count))
    (readLE m (src + word (8 * count)) 1)

/-- Copying whole words preserves all reads outside the destination span. -/
theorem wordsFrame (m : Memory) (src dst : Word) (count : Nat) :
    Scan.Framed m (copyWords m src dst count) dst (8 * count) := by
  intro a n away
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [readLE, readLE, ih (fun i hi => away i (by omega)), copyWords_outside (away n (by omega))]

/-- The last store extends the modified span by only one byte. -/
theorem keyBytes_frame (m : Memory) (src dst : Word) (count : Nat) :
    Scan.Framed m (keyBytes m src dst count) dst (8 * count + 1) := by
  apply Scan.Framed.write
  · have le : (word (8 * count)).toNat ≤ 8 * count := Nat.mod_le _ _
    omega
  intro a n away
  apply wordsFrame
  exact fun i hi => Nat.le_of_succ_le (away i hi)

/-- Each byte of the local key equals the byte at its original offset. -/
theorem keyBytes_read (m : Memory) (sep : SeparateWords src dst count)
    (fit : dst.toNat + 8 * count + 1 ≤ 2 ^ 64) (lt : i < 8 * count + 1) :
    keyBytes m src dst count (dst + word i) = m (src + word i) := by
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with eq | before
  · rw [eq]
    simp [keyBytes, storeLE, Btcd.RiscV.readByte, BitVec.zeroExtend, BitVec.truncate]
  have gap : 1 ≤ (dst + word i - (dst + word (8 * count))).toNat := by
    rw [← BitVec.sub_sub, BitVec.add_comm dst, BitVec.add_sub_cancel, BitVec.toNat_sub]
    simp only [word, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 8 * count < 2 ^ 64)]
    omega
  exact (ite_eq_right (Nat.not_lt.mpr gap)).trans (copyWords_byte m sep before)

end BtcLean.Impl.ISA.X86.Eval.Checker
