import BtcLean.Impl.ISA.ApartReads
import BtcLean.Impl.ISA.RV64.CoreEvalAppendCode
import BtcLean.Impl.ISA.RV64.CoreEvalAppendShort
import BtcLean.Impl.ISA.RV64.CoreEvalGrowItem
import BtcLean.Impl.ISA.RV64.CoreEvalLoopCode

/-!
  # The stores of a new header on RV64

  All handlers that add an element store the same words. They differ only
  in their registers.

  Checked claims:
  * `Appending.headed`: the stores of the new block give a header without
    contents. The code can still read all its words.
  * `Appending.written`: the last two stores finish the header and add it
    to the stack.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend

variable {p : Permissions} {m heap : Memory} {E : EvalCall} {out item ptr b : Word}
  {cap n len : Nat}

/-- Show that a chain of stores to the first of several objects changes only
these objects. -/
macro (name := rvObjects) "rv_objects" : tactic => `(tactic| (
  refine Changes.wider ?_
  rv_fields))

/-- The end of the header in use as the place of the next one. -/
theorem placeNext (out : Word) (n : Nat) : placeAt out (n + 1) = placeAt out n + 24#64 := by
  rw [placeAt, placeAt, BitVec.add_assoc]
  exact congrArg (out + ·) (X86.Counts.add (24 * n) 24).symm

/-- The header names the new block and has no contents. -/
theorem Appending.headed (h : Appending p E out cap n item ptr len m)
    (ranges : AppendRoom p E out cap n item)
    (eq : heap = storeLE 8 (storeLE 8 (storeLE 8 m (placeAt out n) b) (placeAt out n + 8#64) b)
      (placeAt out n + 16#64) (b + word len)) :
    Changes [(placeAt out n, 24)] m heap ∧ readLE heap (placeAt out n) 8 = b ∧
      readLE heap (placeAt out n + 16#64) 8 = b + word len ∧
      Appending p E out cap n item ptr len heap := by
  have built : Changes [(placeAt out n, 24)] m heap := by
    rw [eq]
    exact ((Changes.store (off := 0) (List.mem_singleton_self _) (by decide)
      (BitVec.add_zero _).symm _ _).trans (.store (off := 8) (List.mem_singleton_self _)
        (by decide) rfl _ _)).trans (.store (off := 16) (List.mem_singleton_self _) (by decide)
          rfl _ _)
  refine ⟨built, by rv_norm [eq], by rv_norm [eq], h.keep built (List.forall_mem_singleton.mpr
    ⟨ranges.write, ranges.frame.symm, ranges.vec.symm, ranges.itemPlace, ranges.ratio⟩)⟩

/-- The end of the contents and the new end of the stack are stored. -/
theorem Appending.written (ranges : AppendRoom p E out cap n item)
    (first : readLE m (placeAt out n) 8 = b)
    (stop : readLE m (placeAt out n + 16#64) 8 = b + word len)
    (eq : heap = storeLE 8 (storeLE 8 m (placeAt out n + 8#64) (b + word len)) (E.vec + 8#64)
      (placeAt out n + 24#64)) :
    Changes [(placeAt out n, 24), (E.vec + 8#64, 8)] m heap ∧
      Written E (placeAt out n) b len heap := by
  have vecPlace := ranges.vec
  subst eq
  refine ⟨?_, ?_, ?_, ?_, X86.StackReads.eight _ _ _⟩
  · exact (Changes.store (off := 8) (List.mem_cons_self) (by decide) rfl _ _).trans
      (.store (off := 0) (List.mem_cons_of_mem _ (List.mem_singleton_self _)) (by decide)
        (BitVec.add_zero _).symm _ _)
  · rw [vecPlace.fieldsRight 8#64 (by decide) (by decide), X86.StackReads.topSkips _ (by decide)]
    exact first
  · rw [vecPlace.fields 8#64 8#64 (by decide) (by decide), X86.StackReads.eight]
  · rw [vecPlace.fields 8#64 16#64 (by decide) (by decide), X86.StackReads.skip _ _ (by decide)]
    exact stop

end BtcLean.Impl.ISA.RV64.CoreEval
