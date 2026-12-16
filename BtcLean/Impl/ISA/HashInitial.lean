import BtcLean.Impl.ISA.Initial
import BtcLean.Crypto.Sha256

/-!
  # The initial SHA-256 state in a digest record

  The linked methods use little-endian words for the in-memory
  chaining state. The eight words are the same initial values
  used by the independent Lean hash.

  Checked claims:
  * Four packed 64-bit reads supply the eight initial 32-bit words.
  * With a zero tail the block, counters and variant bit are all clear.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer

/-- The eight SHA-256 initial words occupy the first 32 bytes.
Every remaining byte of the 120-byte record is zero. -/
def HashInitial (m : Memory) (ptr : Word) : Prop :=
  (∀ j : Fin 8, (readLE m (ptr + word (4 * j.val)) 4).truncate 32 =
    Sha256.initialHash[j.val]!.toBitVec) ∧
  ∀ j : Nat, 32 ≤ j → j < 120 → m (ptr + word j) = 0

variable {m : Memory} {ptr : Word}

private theorem halves (m : Memory) (a : Word) :
    (readLE m a 4).truncate 32 = (readLE m a 8).truncate 32 ∧
    (readLE m (a + 4) 4).truncate 32 = (readLE m a 8 >>> 32).truncate 32 := by
  simp only [readLE, BitVec.add_assoc, BitVec.reduceAdd]
  bv_decide

/-- Four packed words in the digest and a zero tail give the
initial state of the independently specified SHA-256 implementation. -/
theorem HashInitial.of_pairs
    (first : readLE m ptr 8 = 0xbb67ae856a09e667)
    (second : readLE m (ptr + 8) 8 = 0xa54ff53a3c6ef372)
    (third : readLE m (ptr + 16) 8 = 0x9b05688c510e527f)
    (fourth : readLE m (ptr + 24) 8 = 0x5be0cd191f83d9ab)
    (tail : ∀ j : Nat, 32 ≤ j → j < 120 → m (ptr + word j) = 0) :
    HashInitial m ptr := by
  have h₀ := halves m ptr
  have h₁ := halves m (ptr + 8)
  have h₂ := halves m (ptr + 16)
  have h₃ := halves m (ptr + 24)
  rw [first] at h₀
  rw [second, BitVec.add_assoc] at h₁
  rw [third, BitVec.add_assoc] at h₂
  rw [fourth, BitVec.add_assoc] at h₃
  refine ⟨?_, tail⟩
  intro j
  have choices : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by
    omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show ptr + word (4 * (0 : Fin 8).val) = ptr from BitVec.add_zero _]
    exact h₀.1
  · exact h₀.2
  · exact h₁.1
  · exact h₁.2
  · exact h₂.1
  · exact h₂.2
  · exact h₃.1
  · exact h₃.2

end BtcLean.Impl.ISA
