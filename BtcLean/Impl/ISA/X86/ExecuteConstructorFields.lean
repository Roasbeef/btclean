import BtcLean.Impl.ISA.X86.ExecuteConstructorRet

/-!
  # The x86-64 constructor's complete memory result

  Checked claims:
  * Both clears respect the result area and both local records stay
    below the saved base pointer. Success publishes every measured
    field, and failure leaves all 288 output bytes at zero.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs main ptr len capacity : Word} {d : Nat}

variable {s t u v : State}


/-- The successful constructor stores tag one after clearing the result. -/
def taggedObject (m : Memory) (sp : Word) : Memory :=
  storeLE 1 (blankObject (localCopies m sp) (sp + 408) 36) (sp + 408) 1

/-- The two local copies precede the clear on both branches. Success
adds the tag and publishes the lower record to the caller. -/
def constructorResult (m : Memory) (sp : Word) (ok : Bool) : Memory :=
  if ok then copyFields (taggedObject m sp) (sp + 168) (sp + 416) 14
  else blankObject (localCopies m sp) (sp + 408) 36

/-- Only the output area is modified by the clear and tag. -/
theorem taggedObject_framed (m : Memory) (sp : Word) :
    Framed (localCopies m sp) (taggedObject m sp) (sp + 408) 288 := by
  intro x n gap
  have away : DisjointRead (sp + 408) 1 x n := fun j hj => le_trans (by decide) (gap j hj)
  exact (away.read_store _ _).trans (blankObject_framed _ _ 36 _ _ gap)

/-- The saved link and all surrounding memory are outside the output. -/
theorem constructorResult_framed (m : Memory) (sp : Word) (ok : Bool) :
    Framed (localCopies m sp) (constructorResult m sp ok) (sp + 408) 288 := by
  cases ok
  · exact blankObject_framed _ _ 36
  intro x n gap
  have apart : DisjointRead (sp + 416) 112 x n := by
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using! gap.storeField 8 112 (by decide)
  exact (copyFields_framed _ _ _ 14 le_rfl _ _ apart).trans
    (taggedObject_framed _ _ _ _ gap)

/-- A failed parse leaves all 36 doublewords of the caller's output zero. -/
theorem constructorResult_empty (m : Memory) (sp : Word) (j : Nat) (hj : j < 36) :
    readLE (constructorResult m sp false) (sp + 408 + word (8 * j)) 8 = 0 :=
  blankObject_zero _ _ j hj

/-- Success returns tag one and all the parser's original fields. -/
theorem constructorResult_filled (m : Memory) (sp : Word) :
    readLE (constructorResult m sp true) (sp + 408) 1 = 1 ∧
    SameFields m (constructorResult m sp true) sp (sp + 416) := by
  have gap : DisjointRead (sp + 408) 288 (sp + 168) 112 := .atOffsets sp (by decide)
  constructor
  · rw [constructorResult, ite_eq_left rfl, copyFields_framed _ _ _ _ le_rfl _ _
      (DisjointRead.atOffsets sp (by decide)), taggedObject, Btcd.RiscV.readByte]
    simp [storeLE, BitVec.truncate]
  intro j hj
  rw [constructorResult, ite_eq_left rfl, copyFields_word _ _ _ j hj]
  exact (taggedObject_framed m sp _ _ (gap.field (8 * j) 8 (by omega))).trans
    (localCopies_same m sp j hj)

end BtcLean.Impl.ISA.X86.Execute
