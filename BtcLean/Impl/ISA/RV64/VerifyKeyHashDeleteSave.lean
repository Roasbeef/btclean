import BtcLean.Impl.ISA.RV64.VerifyKeyHashDeletePattern

/-!
  # The deletion routine's private frame

  All saves lie above both the inline result object and its cursor
  slots. The nested reader runs below this frame.

  Checked claims:
  * Every saved register and guard can be read back from the private frame.
  * The save leaves every byte outside that frame unchanged.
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

/-- The deletion routine reserves 224 bytes below its caller's scripts. -/
def deleteFrame : Word := checkFrame + -224

/-- The 120-byte area beginning at offset 104 contains the guard and
the saved link and registers, with one unused word after the guard. -/
def DeleteSaved (r : Nat → Word) (m : Memory) : Prop :=
  readLE m (deleteFrame + 104) 8 = 0xc0ffee ∧
  readLE m (deleteFrame + 168) 8 = r 21 ∧
  readLE m (deleteFrame + 144) 8 = r 24 ∧
  readLE m (deleteFrame + 216) 8 = r 1 ∧
  readLE m (deleteFrame + 208) 8 = r 8 ∧
  readLE m (deleteFrame + 200) 8 = r 9 ∧
  readLE m (deleteFrame + 192) 8 = r 18 ∧
  readLE m (deleteFrame + 184) 8 = r 19 ∧
  readLE m (deleteFrame + 176) 8 = r 20 ∧
  readLE m (deleteFrame + 160) 8 = r 22 ∧
  readLE m (deleteFrame + 152) 8 = r 23 ∧
  readLE m (deleteFrame + 136) 8 = r 25 ∧
  readLE m (deleteFrame + 128) 8 = r 26 ∧
  readLE m (deleteFrame + 120) 8 = r 27

/-- The prologue installs the saved words without touching either
script in the caller's frame. -/
def deleteSave (m : Memory) (r : Nat → Word) : Memory :=
  let m := store64 m (deleteFrame + 104) 0xc0ffee
  let m := store64 m (deleteFrame + 168) (r 21)
  let m := store64 m (deleteFrame + 144) (r 24)
  let m := store64 m (deleteFrame + 216) (r 1)
  let m := store64 m (deleteFrame + 208) (r 8)
  let m := store64 m (deleteFrame + 200) (r 9)
  let m := store64 m (deleteFrame + 192) (r 18)
  let m := store64 m (deleteFrame + 184) (r 19)
  let m := store64 m (deleteFrame + 176) (r 20)
  let m := store64 m (deleteFrame + 160) (r 22)
  let m := store64 m (deleteFrame + 152) (r 23)
  let m := store64 m (deleteFrame + 136) (r 25)
  let m := store64 m (deleteFrame + 128) (r 26)
  store64 m (deleteFrame + 120) (r 27)

/-- Each saved word has its original value at the corresponding slot. -/
theorem deleteSave_words (m : Memory) (r : Nat → Word) :
    DeleteSaved r (deleteSave m r) := by
  simp (disch := decide) only [DeleteSaved, deleteSave, store64, DisjointRead.read_field,
    Scan.read_eight, true_and]

/-- Saving the caller changes only bytes of the new 224-byte frame. -/
theorem deleteSave_frame (m : Memory) (r : Nat → Word) :
    Framed m (deleteSave m r) deleteFrame 224 := by
  unfold deleteSave
  iterate 14
    apply Framed.write
    · decide
  exact fun _ _ _ => rfl

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
