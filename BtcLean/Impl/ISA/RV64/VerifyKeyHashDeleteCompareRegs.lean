import BtcLean.Impl.ISA.RV64.VerifyKeyHashDeleteView

/-!
  # The two lengths at a signature comparison

  The encoded pattern and the remaining locking bytes have different
  sources. The former may be biased. The latter is a pointer difference.

  Checked claims:
  * Every locking suffix has its full and sign-extended length in registers.
  * Both pattern representations retain the unmodified comparison length.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {hash signature key : List UInt8}
  {s t u v w x y z b : State}

open Core.SequencePool (signatureBuffer)

variable {data : Word} {back out : State} {idx len removed : Nat}
  {kept : List UInt8}

/-- The comparison retains the scanner state and the remaining
locking-script length for the eventual last insertion. -/
def Remaining (r q : Nat → Word) (idx len removed : Nat) : Prop :=
  DeleteRegs r q (lockAt idx) len removed ∧
  q 9 = word (25 - idx) ∧ q 18 = word (25 - idx)

/-- An inline pattern needs no pointer load. For an external pattern
the de-biased size register suffices to prove the mismatch. -/
def PatternRegs (q : Nat → Word) (n : Nat) : Prop :=
  if n ≤ 28 then q 16 = word n ∧ q 17 = word n ∧ q 29 = pushObject + word n
  else q 6 = word n

/-- The full pointer difference is the remaining locking length. -/
theorem lockAt_remaining (le : idx ≤ 25) :
    checkFrame + 81 - lockAt idx = word (25 - idx) := by
  have stop : checkFrame + 81 = lockAt idx + word (25 - idx) := by
    rw [← lockAt_add, Nat.add_sub_of_le le]
    rfl
  rw [stop, BitVec.add_comm, BitVec.add_sub_cancel]

/-- The low word of every physical size is nonnegative. -/
theorem patternCount_small (bound : n ≤ 523) : patternCount n ≤ 552 := by
  unfold patternCount
  split <;> omega

/-- The bias subtraction and low-word extraction recover the full
pattern length when the signature push outgrows inline storage. -/
theorem patternUnbias (bound : n ≤ 523) :
    (((word (n + 29) + -29).truncate 32).signExtend 64) <<< 32 >>> 32 = word n := by
  have minus : word (n + 29) + (-29) = word n := by
    rw [word, BitVec.ofNat_add, BitVec.add_assoc]
    change word n + 0 = word n
    exact BitVec.add_zero _
  rw [minus, Tokenizer.extend_small (by omega), growthLow (by omega)]

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
