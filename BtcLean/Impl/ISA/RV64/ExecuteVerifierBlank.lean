import BtcLean.Impl.ISA.RV64.ExecuteRecordClear

/-!
  # Consecutive zero words in the RV64 verifier result

  Checked claims:
  * Any prefix of the 288-byte result clear retains unrelated reads.
  * Concatenating the four groups and tail clears every word.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r q : Nat → Word}
  {sp vm ra g : Word} {s t u v : State}

/-- Clear the first n successive doublewords from the given base. -/
def verifierBlank (m : Memory) (dst : Word) : Nat → Memory
  | 0 => m
  | n + 1 => storeLE 8 (verifierBlank m dst n) (dst + word (8 * n)) 0

/-- Two consecutive groups implement the combined clear. -/
theorem verifierBlank_append (m : Memory) (dst : Word) (n k : Nat) :
    verifierBlank (verifierBlank m dst n) (dst + word (8 * n)) k =
      verifierBlank m dst (n + k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [verifierBlank, ih, ← Nat.add_assoc, verifierBlank,
      BitVec.add_assoc, word, word, ← BitVec.ofNat_add, Nat.mul_add]

/-- The result clear cannot touch any caller registers saved
outside the output window. -/
theorem verifierBlank_framed (m : Memory) (dst : Word) (n : Nat) (bound : n ≤ 36) :
    Framed m (verifierBlank m dst n) dst 288 := by
  induction n with
  | zero => exact fun _ _ _ => rfl
  | succ n ih =>
    rw [verifierBlank]
    apply Framed.write _ (ih (by omega))
    simp only [word, BitVec.toNat_ofNat]
    omega

/-- All thirty-six words read back as zero after the final group. -/
theorem verifierBlank_word (m : Memory) (dst : Word) (i : Nat) (hi : i < 36) :
    readLE (verifierBlank m dst 36) (dst + word (8 * i)) 8 = 0 := by
  suffices ∀ n, i < n → n ≤ 36 →
      readLE (verifierBlank m dst n) (dst + word (8 * i)) 8 = 0 from
    this 36 hi le_rfl
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
    intro lower upper
    rw [verifierBlank]
    by_cases last : i = n
    · rw [last, Scan.read_eight]
    have gap : DisjointRead (dst + word (8 * n)) 8 (dst + word (8 * i)) 8 := by
      apply DisjointRead.atOffsets
      intro j
      simp only [word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [gap.read_store, ih (by omega) (by omega)]

end BtcLean.Impl.ISA.RV64.Execute
