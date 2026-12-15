import BtcLean.Impl.ISA.RV64.VerifyKeyHashDeleteEnter

/-!
  # The local deletion iterator and the temporary script

  The first 104 bytes of the frame suffice for the scan's temporary
  writes. The saved environment starts immediately after them.

  Checked claims:
  * The temporary script starts empty and the iterator points at the locking script.
  * Initialization preserves the saved registers and guard.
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

/-- The local result is initially empty. The two pointer slots name
the saved iterator and the inline result object. -/
def deleteInit (m : Memory) : Memory :=
  let m := store64 m (deleteFrame + 72) 0
  let m := store64 m (deleteFrame + 80) 0
  let m := store64 m (deleteFrame + 88) 0
  let m := store64 m (deleteFrame + 96) 0
  let m := store64 m (deleteFrame + 64) (checkFrame + 56)
  let m := store64 m (deleteFrame + 8) (deleteFrame + 72)
  store64 m (deleteFrame + 0) (deleteFrame + 64)

/-- The local variables contain the original program pointer and
the length of the current result, with the two unchanged pointers. -/
def DeleteLocals (m : Memory) (p : Word) (n : Nat) : Prop :=
  readLE m (deleteFrame + 0) 8 = deleteFrame + 64 ∧
    readLE m (deleteFrame + 8) 8 = deleteFrame + 72 ∧
    readLE m (deleteFrame + 64) 8 = p ∧ readLE m (deleteFrame + 100) 4 = word n

private theorem emptyCount (m : Memory) :
    readLE (storeLE 8 m (deleteFrame + 96) 0) (deleteFrame + 100) 4 = 0 := by
  simp (config := { decide := true }) only [readLE, storeLE, ↓reduceIte]

/-- The saved iterator starts at the first locking opcode and the
temporary script has zero length. -/
theorem deleteInit_locals (m : Memory) : DeleteLocals (deleteInit m) (checkFrame + 56) 0 := by
  simp (disch := decide) only [DeleteLocals, deleteInit, store64, DisjointRead.read_field,
    Scan.read_eight, true_and, emptyCount]
  rfl

/-- All temporary writes end below the saved guard. -/
theorem deleteInit_frame (m : Memory) :
    Framed m (deleteInit m) deleteFrame 104 := by
  unfold deleteInit
  iterate 7
    apply Framed.write
    · decide
  exact fun _ _ _ => rfl

/-- Writes below the guard leave the incoming link and every saved
word in their original locations. -/
theorem DeleteSaved.after (h : DeleteSaved r m) (frame : Framed m heap deleteFrame 104) :
    DeleteSaved r heap := by
  unfold Framed at frame
  simpa (disch := exact away (by decide)) only [DeleteSaved, frame] using h

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
