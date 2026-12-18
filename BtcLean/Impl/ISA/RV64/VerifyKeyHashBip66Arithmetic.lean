import BtcLean.Impl.ISA.RV64.VerifyKeyHashBip66Input

/-!
  # RV64 byte signs and length offsets

  The byte tests treat each unsigned load as a signed low byte.
  Both length bytes and seven framing bytes fit the arithmetic
  used to choose the second INTEGER.

  Checked claims:
  * The sign and high bit agree with the independent byte comparison.
  * The measured length sums survive the word operations.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Bip66

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access)
open Tokenizer (word)
open BtcLean.Secp256k1

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m : Memory} {p : Word} {xs : List UInt8}
  {i j a b : Nat} {ok : Bool}

/-- A byte's top bit is exactly the result of the last logical
shift in the padding test. -/
theorem highBit (h : i < 256) : word i >>> 7 = (if i < 128 then 0 else 1) := by
  have all : ∀ j : Fin 256, word j.val >>> 7 = (if j.val < 128 then 0 else 1) := by
    decide +kernel
  exact all ⟨i, h⟩

/-- Sign extension by the checked word shifts makes a byte
negative exactly when the byte is at least 128. -/
theorem negative (h : i < 256) :
    let x := word i
    let v := (((x.truncate 32) <<< 24).signExtend 64).truncate 32
    decide (((v.sshiftRight 24).signExtend 64).toInt < (0 : Word).toInt) =
      decide (128 ≤ i) := by
  have all : ∀ j : Fin 256,
      let x := word j.val
      let v := (((x.truncate 32) <<< 24).signExtend 64).truncate 32
      decide (((v.sshiftRight 24).signExtend 64).toInt < (0 : Word).toInt) =
        decide (128 ≤ j.val) := by
    decide +kernel
  exact all ⟨i, h⟩

/-- The word-length offset has the same value before and after
the pair of 32-bit shifts. -/
theorem lowWord (h : i < 528) : (word i <<< 32) >>> 32 = word i := by
  have all : ∀ j : Fin 528, (word j.val <<< 32) >>> 32 = word j.val := by
    decide +kernel
  exact all ⟨i, h⟩

/-- The add-word offset fits without sign extension for every
possible sum of the two length bytes and the header. -/
theorem plusWord (h : i + j < 528) :
    (((word i + word j).truncate 32).signExtend 64) = word (i + j) := by
  have all : ∀ k : Fin 528, (((word k.val).truncate 32).signExtend 64) = word k.val := by
    decide +kernel
  rw [word, word, ← BitVec.ofNat_add]
  exact all ⟨_, h⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Bip66
