import BtcLean.Impl.ISA.X86.ExecuteConstructorSame

/-!
  # The x86-64 verifier's 288-byte clear

  Checked claims:
  * Successive groups clear a contiguous sequence of doublewords.
  * Every cleared word is zero and the surrounding memory is unchanged.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs main ptr len capacity : Word} {d : Nat}

variable {s t u v : State}


/-- The first `n` doublewords of the constructor result are cleared. -/
def blankObject (m : Memory) (dst : Word) : Nat → Memory
  | 0 => m
  | n + 1 => storeLE 8 (blankObject m dst n) (dst + word (8 * n)) 0

/-- Consecutive groups of stores clear a single prefix of the result. -/
theorem blankObject_append (m : Memory) (dst : Word) (n k : Nat) :
    blankObject (blankObject m dst n) (dst + word (8 * n)) k =
      blankObject m dst (n + k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [blankObject, ih, ← Nat.add_assoc, blankObject,
      BitVec.add_assoc, word, word, ← BitVec.ofNat_add, Nat.mul_add]

/-- A prefix of the clear changes only its own doublewords. -/
theorem blankObject_framed (m : Memory) (dst : Word) (n : Nat) :
    Framed m (blankObject m dst n) dst (8 * n) := by
  induction n with
  | zero => exact fun _ _ _ => rfl
  | succ n ih =>
    rw [blankObject, Nat.mul_succ]
    apply Framed.write
    · simp only [word, BitVec.toNat_ofNat]
      omega
    exact fun _ _ gap => ih _ _ (fun j hj => le_trans (Nat.le_add_right _ _) (gap j hj))

/-- Every doubleword in the 288-byte verifier result reads back as zero. -/
theorem blankObject_zero (m : Memory) (dst : Word) (i : Nat) (fit : i < 36) :
    readLE (blankObject m dst 36) (dst + word (8 * i)) 8 = 0 := by
  suffices ∀ n, i < n → n ≤ 36 →
      readLE (blankObject m dst n) (dst + word (8 * i)) 8 = 0 from this _ fit le_rfl
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
    intro lower upper
    rw [blankObject]
    by_cases last : i = n
    · rw [last, Scan.read_eight]
    have away : DisjointRead (dst + word (8 * n)) 8 (dst + word (8 * i)) 8 := by
      apply DisjointRead.atOffsets
      intro j
      simp only [word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [away.read_store, ih (by omega) (by omega)]

end BtcLean.Impl.ISA.X86.Execute
