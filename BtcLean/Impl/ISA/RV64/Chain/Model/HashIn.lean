import BtcLean.Impl.ISA.RV64.Chain.Go.Keep
import BtcLean.Impl.ISA.RV64.Chain.Model.HashLibrary

/-!
  # A hash that is an input

  Checked claims:
  * `HashIn.at_`: the memory has the hash of an input.
  * `HashIn.extend`: more inputs keep the hash.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open Go Wide

/-- The input at `a` is the hash. -/
structure HashIn (S : Given) (a : Word) (h : Hash256) : Prop where
  /-- The bytes can be read. -/
  shown : Shown access.readable 1 (a, 32)
  /-- No function changes them. -/
  own : Within S.I (a, 32)
  /-- Their values. -/
  value : ∀ k (lt : k < h.bytes.length), S.start (a + BitVec.ofNat 64 k) = h.bytes[k].toBitVec

variable {serve : Word → Btcd.RiscV.State → Btcd.RiscV.State} {S S' : Given} {m : Memory}
  {a : Word} {h : Hash256}

/-- A byte string is the hash. -/
theorem HashIn.of (text : Text (program serve) S a h.bytes) : HashIn S a h := by
  obtain ⟨shown, own, value⟩ := text
  rw [h.2] at shown own
  exact ⟨shown, own, value⟩

/-- The memory has the hash. -/
theorem HashIn.at_ (one : HashIn S a h) (still : Still S.I S.start m) : hashAt m a = h := by
  refine Subtype.ext (List.ext_getElem ?_ fun k lt lt' => ?_)
  · rw [hashAt, List.length_map, List.length_range]
    exact h.2.symm
  · have low : k < 32 := h.2 ▸ lt'
    have own := (still _ (one.own _ (hits_offset low))).trans (one.value k lt')
    simp only [hashAt, List.getElem_map, List.getElem_range]
    rw [own]

/-- More inputs keep the hash. -/
theorem HashIn.extend (one : HashIn S a h) (e : Extends S S') : HashIn S' a h :=
  ⟨one.shown, e.within one.own, fun k lt =>
    (e.same _ (one.own _ (hits_offset (h.2 ▸ lt)))).trans (one.value k lt)⟩

end BtcLean.Impl.ISA.RV64.Chain.Model
