import BtcLean.Impl.ISA.RV64.VerifyKeyHashCheckerEntry

/-!
  # The transaction checker's frame below EvalChecksig

  CheckECDSASignature reuses the 224-byte area formerly occupied by
  FindAndDelete. Its prologue saves the link, eight preserved registers
  and the stack guard.

  Checked claims:
  * All ten stores stay below the caller.
  * The return block can reload every saved word.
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

open VerifyWitness (sp)
open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)
open Eval.Payload.Sequence (Store)
open BtcLean.Script (findAndDelete payToPubKeyHashScript pushEncoding)

/-- The transaction checker saves s4 before it reads the guard cell,
then spills the other registers before saving the guard. -/
def checkerSpills (m : Memory) (r : Nat → Word) : Memory :=
  let m := store64 m (deleteFrame + 176) (r 20)
  let m := store64 m (deleteFrame + 216) (r 1)
  let m := store64 m (deleteFrame + 208) (r 8)
  let m := store64 m (deleteFrame + 200) (r 9)
  let m := store64 m (deleteFrame + 192) (r 18)
  let m := store64 m (deleteFrame + 184) (r 19)
  let m := store64 m (deleteFrame + 168) (r 21)
  let m := store64 m (deleteFrame + 160) (r 22)
  let m := store64 m (deleteFrame + 152) (r 23)
  store64 m (deleteFrame + 136) 0xc0ffee

/-- The ten values read by the checker on return. -/
def CheckerSaved (r : Nat → Word) (m : Memory) : Prop :=
  readLE m (deleteFrame + 136) 8 = 0xc0ffee ∧
  readLE m (deleteFrame + 216) 8 = r 1 ∧
  readLE m (deleteFrame + 208) 8 = r 8 ∧
  readLE m (deleteFrame + 200) 8 = r 9 ∧
  readLE m (deleteFrame + 192) 8 = r 18 ∧
  readLE m (deleteFrame + 184) 8 = r 19 ∧
  readLE m (deleteFrame + 176) 8 = r 20 ∧
  readLE m (deleteFrame + 168) 8 = r 21 ∧
  readLE m (deleteFrame + 160) 8 = r 22 ∧
  readLE m (deleteFrame + 152) 8 = r 23

/-- The full checker prologue stays in its own 224-byte frame. -/
theorem checkerSpills_frame (m : Memory) (r : Nat → Word) :
    Framed m (checkerSpills m r) deleteFrame 224 := by
  unfold checkerSpills
  iterate 10
    apply Framed.write
    · decide
  exact fun _ _ _ => rfl

/-- The checker frame is within the previously used deletion scratch space. -/
theorem checkerInside (frame : Framed m heap deleteFrame 224) :
    Framed m heap deleteScratch 336 :=
  fun _ _ gap => frame _ _ (gap.storeField 112 224 (by decide))

/-- Every saved value is still in its slot after the prologue. -/
theorem checkerSpills_words (m : Memory) (r : Nat → Word) :
    CheckerSaved r (checkerSpills m r) := by
  simp (disch := decide) only [CheckerSaved, checkerSpills, store64,
    DisjointRead.read_field, Scan.read_eight, true_and]

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
