import BtcLean.Impl.ISA.ApartReads
import BtcLean.Impl.ISA.RV64.CoreEvalAppendRoom
import BtcLean.Impl.ISA.RV64.CoreEvalStage

/-!
  # Copying at most one byte on RV64

  A vector with at most one byte is copied without a call. The five places
  that add an element to the script stack all do this.

  Checked claims:
  * `Appending.keep`: the words that the code reads survive changes to other
    ranges.
  * `Appending.short`: they survive the copy of the byte, and the new block
    then holds the contents.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend

variable {p : Permissions} {E : EvalCall} {out item ptr b : Word} {cap n len : Nat}
  {m heap : Memory} {rs : List (Word × Nat)}

/-- Two parts of the code run one after the other. -/
theorem runThen {s : State} {mid post : State → Prop} (h : CheckedArrives p s mid)
    (next : ∀ t, mid t → CheckedArrives p t post) : CheckedArrives p s post := by
  obtain ⟨t, path, done⟩ := h
  obtain ⟨u, more, last⟩ := next t done
  exact ⟨u, path.trans more, last⟩

/-- What the single byte needs. The new block at `b` has one byte. The
source is at `ptr`. -/
def SingleByte (p : Permissions) (E : EvalCall) (place item ptr b : Word) : Prop :=
  DataAccess p.readable ptr 1 ∧ DataAccess p.writable b 1 ∧ Apart (b, 1) E.range ∧
    Apart (b, 1) (E.vec, 24) ∧ Apart (b, 1) (place, 24) ∧ Apart (b, 1) (thirdAt, 8) ∧
    Apart (b, 1) (ptr, 1) ∧ Apart (b, 1) (item, 24) ∧ Apart (place, 24) (ptr, 1)

/-- Changes to other ranges keep the words that the code reads. -/
theorem Appending.keep (h : Appending p E out cap n item ptr len m) (keep : Changes rs m heap)
    (gap : ∀ r ∈ rs, Span p.writable r.1 r.2 ∧ Apart r E.range ∧ Apart r (E.vec, 24) ∧
      Apart r (item, 24) ∧ Apart r (thirdAt, 8)) : Appending p E out cap n item ptr len heap := by
  have field {a : Word} (away : ∀ r ∈ rs, Apart r (a, 24)) (o : Word) (fit : o.toNat + 8 ≤ 24) :
      readLE heap (a + o) 8 = readLE m (a + o) 8 :=
    keep.read (Clear.apart (r := (a + o, 8)) fun r mem =>
      (away r mem).mono_right (Part.at_ (s := (a, 24)) o 8 fit))
  have vec := field fun r mem => (gap r mem).2.2.1
  have source := field fun r mem => (gap r mem).2.2.2.1
  have vec0 := vec 0#64 (by decide)
  have source0 := source 0#64 (by decide)
  rw [BitVec.add_zero] at vec0 source0
  refine ⟨h.linked.changes keep fun r mem => (gap r mem).1, fun v mem => ?_, vec0.trans h.begin_,
    (vec _ (by decide)).trans h.last, (vec _ (by decide)).trans h.stop, source0.trans h.source,
    (source _ (by decide)).trans h.sourceEnd,
    (keep.read (Clear.apart (r := (thirdAt, 8)) fun r mem => (gap r mem).2.2.2.2)).trans h.ratio⟩
  obtain ⟨z, own, fits⟩ := cells_slots v mem
  refine (keep.read (Clear.apart (r := (E.sp + v.1, v.2.1)) fun r mem' =>
    (gap r mem').2.1.mono_right ?_)).trans (h.cells v mem)
  exact (Part.offsets fits).trans (E.slot z.1 z.2 (stageSlots_fit z own))

/-- The new header names the block, and a single byte is copied. -/
theorem Appending.short (h : Appending p E out cap n item ptr len m)
    (ranges : AppendRoom p E out cap n item)
    (byte : len = 1 → SingleByte p E (placeAt out n) item ptr b)
    (built : Changes [(placeAt out n, 24)] m heap) (first : readLE heap (placeAt out n) 8 = b)
    (stop : readLE heap (placeAt out n + 16#64) 8 = b + word len) (few : len ≤ 1) {last : Memory}
    (last_ : last = if len = 1 then storeLE 1 heap b (readLE heap ptr 1) else heap) :
    Appending p E out cap n item ptr len last ∧ readLE last (placeAt out n) 8 = b ∧
      readLE last (placeAt out n + 16#64) 8 = b + word len ∧
      ∀ t, Changes [(placeAt out n, 24), (E.vec + 8#64, 8)] last t →
        Changes [(b, len), (placeAt out n, 24), (E.vec + 8#64, 8)] m t ∧
          (len = 1 → t b = m ptr) := by
  have h1 := h.keep built (List.forall_mem_singleton.mpr ⟨ranges.write, ranges.frame.symm,
    ranges.vec.symm, ranges.itemPlace, ranges.ratio⟩)
  have wide : Changes [(b, len), (placeAt out n, 24), (E.vec + 8#64, 8)] m heap :=
    built.mono (by simp)
  by_cases none : len = 0
  · rw [ite_eq_right (by omega)] at last_
    subst last_
    exact ⟨h1, first, stop, fun t keep => ⟨wide.trans keep.behind, by omega⟩⟩
  obtain rfl : len = 1 := by omega
  rw [ite_eq_left rfl] at last_
  obtain ⟨-, write, frame, vec, place, ratio, -, header, source⟩ := byte rfl
  have one : Changes [(b, 1)] heap last := by
    rw [last_]
    exact .store (off := 0) (List.mem_singleton_self _) (by decide) (BitVec.add_zero _).symm _ _
  refine ⟨h1.keep one (List.forall_mem_singleton.mpr ⟨write.2, frame, vec, header, ratio⟩), ?_, ?_,
    fun t keep => ⟨(wide.trans one.wider).trans keep.behind, fun _ => ?_⟩⟩
  · rw [last_]
    exact (place.fieldsBoth le_rfl (by decide)).trans first
  · rw [last_]
    exact (place.fieldsLeft 16#64 le_rfl (by decide)).trans stop
  · have here : Hits (b, 1) b := by simp [Hits]
    have there : Hits (ptr, 1) ptr := by simp [Hits]
    have low : ¬Hits (E.vec + 8#64, 8) b := fun hit =>
      vec b here (Part.at_ (s := (E.vec,
        24)) 8#64 8 (by decide : (8#64 : Word).toNat + 8 ≤ 24) b hit)
    refine (keep b (outside_iff.mpr (by simp [place b here, low]))).trans ?_
    rw [last_]
    refine Eq.trans ?_ (built ptr (outside_iff.mpr (by
      simpa using fun hit => source ptr hit there)))
    simp [storeLE, readLE]

end BtcLean.Impl.ISA.RV64.CoreEval
