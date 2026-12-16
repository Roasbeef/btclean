import BtcLean.Impl.ISA.RV64.ExecuteSigningResetExit

/-!
  # The digest state after the linked Reset

  Checked claims:
  * All eight low 32-bit words have their independent initial values.
  * Every byte of the buffer, counters and selector remains zero.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- The checked stores, in their executed order, initialize the record. -/
def resetMemory (m : Memory) (ptr : Word) : Memory :=
  shaResetCounters (resetWords m ptr) ptr

/-- The full initialization stays inside its 120-byte record. -/
theorem resetMemory_frame (m : Memory) (ptr : Word) :
    Framed m (resetMemory m ptr) ptr 120 := by
  intro a n gap
  exact (shaResetCounters_frame _ _ _ _ (gap.storeField 96 16 (by decide))).trans
    (resetWords_frame m ptr _ _ (by simpa using gap.storeField 0 32 (by decide)))

private theorem tailZero {ptr : Word}
    (zero : ∀ j : Nat, j < 120 → m (ptr + word j) = 0)
    {j : Nat} (lo : 32 ≤ j) (hi : j < 120) :
    resetMemory m ptr (ptr + word j) = 0 := by
  have gap : DisjointRead ptr 32 (ptr + word j) 1 := by
    intro k hk
    have ke : k = 0 := by omega
    rw [ke]
    simp [BitVec.add_comm ptr, word, BitVec.toNat_ofNat]
    omega
  have tail := resetWords_frame m ptr _ _ gap
  rw [readByte, readByte, zero j hi] at tail
  have clear : resetWords m ptr (ptr + word j) = 0 := by
    simpa [BitVec.zeroExtend] using congrArg (BitVec.truncate 8) tail
  simp only [resetMemory, shaResetCounters, storeLE, clear]
  split_ifs <;> simp

private theorem lane (m : Memory) (a : Word) (j : Fin 8) :
    (readLE (storeLE 4 m a (resetLimb j)) a 4).truncate 32 =
      Sha256.initialHash[j.val]!.toBitVec := by
  rw [readLE_store32]
  fin_cases j <;> rfl

/-- The installed bytes supply the exact SHA-256 initial state. -/
theorem resetInitial {ptr : Word} (zero : ∀ j : Nat, j < 120 → m (ptr + word j) = 0) :
    HashInitial (resetMemory m ptr) ptr := by
  refine ⟨?_, fun _ lo hi => tailZero zero lo hi⟩
  intro j
  fin_cases j <;>
    simp (disch := decide) only [resetMemory, shaResetCounters, resetWords, word,
      DisjointRead.read_field]
  · rw [show ptr + BitVec.ofNat 64 (4 * 0) = ptr by simp]
    exact lane _ _ 0
  all_goals exact lane _ _ _

end BtcLean.Impl.ISA.RV64.Execute
