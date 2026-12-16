import BtcLean.Impl.ISA.RV64.VerifyKeyHashSelectedEntry

/-!
  # RV64 signature hash stack frame

  The hash routine reserves 832 bytes below the checker's local data.
  The high slots hold the saved registers and guard. Two low fields
  retain the digest destination and mode before the output test.

  Checked claims:
  * The saved values read back from their actual slots.
  * The writes preserve all memory outside the frame.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

/-- The stack pointer after the hash routine allocates its local frame. -/
def hashFrame : Word := deleteFrame + -832

/-- The link, preserved registers, canary and two original arguments
occupy the checked slots of the hash frame. -/
def HashSaved (r : Nat → Word) (m : Memory) : Prop :=
  readLE m (hashFrame + 824) 8 = r 1 ∧
  readLE m (hashFrame + 816) 8 = r 8 ∧
  readLE m (hashFrame + 808) 8 = r 9 ∧
  readLE m (hashFrame + 800) 8 = r 18 ∧
  readLE m (hashFrame + 792) 8 = r 19 ∧
  readLE m (hashFrame + 784) 8 = r 20 ∧
  readLE m (hashFrame + 776) 8 = r 21 ∧
  readLE m (hashFrame + 768) 8 = r 22 ∧
  readLE m (hashFrame + 760) 8 = r 23 ∧
  readLE m (hashFrame + 752) 8 = r 24 ∧
  readLE m (hashFrame + 744) 8 = r 25 ∧
  readLE m (hashFrame + 736) 8 = r 26 ∧
  readLE m (hashFrame + 728) 8 = r 27 ∧
  readLE m (hashFrame + 712) 8 = 0xc0ffee ∧
  readLE m (hashFrame + 56) 8 = r 10 ∧
  readLE m (hashFrame + 48) 8 = r 14

/-- The memory after the linked prologue saves the caller and two arguments. -/
def hashSave (m : Memory) (r : Nat → Word) : Memory :=
  let m := store64 m (hashFrame + 776) (r 21)
  let m := store64 m (hashFrame + 800) (r 18)
  let m := store64 m (hashFrame + 728) (r 27)
  let m := store64 m (hashFrame + 816) (r 8)
  let m := store64 m (hashFrame + 808) (r 9)
  let m := store64 m (hashFrame + 824) (r 1)
  let m := store64 m (hashFrame + 792) (r 19)
  let m := store64 m (hashFrame + 784) (r 20)
  let m := store64 m (hashFrame + 768) (r 22)
  let m := store64 m (hashFrame + 760) (r 23)
  let m := store64 m (hashFrame + 752) (r 24)
  let m := store64 m (hashFrame + 744) (r 25)
  let m := store64 m (hashFrame + 736) (r 26)
  let m := store64 m (hashFrame + 712) 0xc0ffee
  let m := store64 m (hashFrame + 56) (r 10)
  store64 m (hashFrame + 48) (r 14)

/-- The hash prologue preserves all bytes outside its own 832-byte frame. -/
theorem hashSave_frame (m : Memory) (r : Nat → Word) :
    Framed m (hashSave m r) hashFrame 832 := by
  unfold hashSave
  iterate 16
    apply Framed.write
    · decide
  exact fun _ _ _ => rfl

/-- All saved registers, the canary, the destination pointer and the mode
are present at their respective offsets after the last store. -/
theorem hashSave_words (m : Memory) (r : Nat → Word) : HashSaved r (hashSave m r) := by
  simp (disch := decide) only [HashSaved, hashSave, store64, DisjointRead.read_field,
    Scan.read_eight, true_and]

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
