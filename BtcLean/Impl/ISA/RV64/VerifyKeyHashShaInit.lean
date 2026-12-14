import BtcLean.Impl.ISA.RV64.VerifyKeyHashShaWords

/-!
  # RV64 SHA-256 receiver contents

  Each store uses the low 32 bits of the signed RV64 register.
  Later stores leave the preceding words intact.

  Checked claims:
  * All eight words agree with the independent SHA-256 IV.
  * No disjoint read can observe the initialization writes.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (readable writable access)
open Tokenizer (word)

set_option maxRecDepth 65536

variable {r : Nat → Word} {m : Memory}

/-- The eight stores affect only the first 32 receiver bytes. -/
theorem shaWords_frame (m : Memory) (ctx : Word) : Scan.Framed m (shaWords m ctx) ctx 32 := by
  unfold shaWords
  iterate 7 apply Scan.Framed.write (by decide)
  intro a n gap
  have first := gap.storeField 0 4 (by decide)
  rw [BitVec.add_zero] at first
  exact first.read_store ..

/-- A little-endian read of any initial word returns exactly the
corresponding specification word, independent of its sign bit. -/
theorem shaWords_read (m : Memory) (ctx : Word) (i : Fin 8) :
    (readLE (shaWords m ctx) (ctx + word (4 * i.val)) 4).truncate 32 =
      (Sha256.initialHash[i.val]'i.isLt).toBitVec := by
  have zero (a b : Word) (v : Word) (m : Memory)
      (safe : ∀ i : Fin 4, 4 ≤ (word i.val - b).toNat) :
      readLE (storeLE 4 m (a + b) v) a 4 = readLE m a 4 := by
    simpa using DisjointRead.read_field m a b 0 v 4 4 (by simpa [word] using safe)
  obtain ⟨i, hi⟩ := i
  interval_cases i <;>
    simp (disch := decide) only [shaWords, Nat.reduceMul, word, BitVec.ofNat_eq_ofNat,
      BitVec.add_zero, zero, DisjointRead.read_field, readLE_store32] <;> rfl

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
