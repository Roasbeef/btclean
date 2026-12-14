import BtcLean.Impl.ISA.Spend.SequenceFixture
import BtcLean.Impl.ISA.Spend.WitnessFields
import BtcLean.Impl.ISA.RV64.EngineWitnessSetup

/-!
  # The selected witness count in the btcd sequence fixture

  Both ABIs read the witness length at offset 72 of the selected
  input. A non-program locking script needs no witness bytes.
  The layout extends the ordinary caller with the observed word.

  Checked claims:
  * The selected input, locking script and input count are unchanged.
  * The witness count is representable and survives allocation.
-/

namespace BtcLean.Impl.ISA.Spend.SequenceWitnessFields

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old separate live low high)
open SequenceFixture (slot)

variable {i count n : Nat} {bytes : List UInt8} {tail : List Segment}

/-- The original fields with the selected witness length at 0x4048. -/
def parts (i count n : Nat) (bytes : List UInt8) (tail : List Segment) : List Segment :=
  (SequenceFixture.parts i count bytes tail).take 6 ++ [.field 0x4048 (word n)] ++
    (SequenceFixture.parts i count bytes tail).drop 6

/-- The new word fits between the unlocking header and the Go guard. -/
theorem ordered (valid : i < count) (fit : count ≤ 2 ^ 21) (small : bytes.length ≤ 10000)
    (code : Segment.ordered 0xc000 (tail ++ [.field 0x1000000 0x4000]) = true) :
    Segment.ordered 0 (parts i count n bytes tail) = true := by
  have prior := SequenceFixture.ordered valid fit small code
  simp only [parts, SequenceFixture.parts, List.take_succ_cons, List.drop_succ_cons,
    List.take_zero, List.drop_zero, List.cons_append, List.nil_append,
    Segment.ordered, Segment.field, Segment.image, Bool.and_eq_true, decide_eq_true_eq] at prior ⊢
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, prior.2.2.2.2.2.2.2⟩

/-- Reading any in-bounds locking byte recovers the corresponding
byte from the selected coin's script. -/
theorem script (ok : Segment.ordered 0 (parts i count n bytes tail) = true) :
    ∀ j (hj : j < bytes.length),
      Segment.load (parts i count n bytes tail) (0x9000 + word j) = bytes[j].toBitVec := by
  intro j hj
  have mapped := Segment.mapped (base := 0x9000) (code := (bytes.map UInt8.toBitVec).toArray)
    (i := 9) ok rfl
  have seen := mapped j (by simpa using hj)
  simpa [word, getElem!_pos, hj] using seen

/-- The constructor reads the supplied input count and a nil scriptSig
through the selected slot with each field clear of its spill area. -/
def entry {permit : Word → Nat → Prop} (valid : i < count) (fit : count ≤ 2 ^ 21)
    (ok : Segment.ordered 0 (parts i count n bytes tail) = true)
    (access : ∀ a : Word, a.toNat % 8 = 0 → a.toNat + 8 ≤ 0x2000000 → permit a 8) :
    Entry permit (Segment.load (parts i count n bytes tail)) old 0x2000 (word i) i count 0 := by
  have field {j : Nat} {a v : Word} (idx : (parts i count n bytes tail)[j]? = some (.field a v))
      (aligned : a.toNat % 8 = 0) (low : a.toNat + 8 ≤ old.toNat) :
      Field permit (Segment.load (parts i count n bytes tail)) old a v :=
    ⟨access a aligned (low.trans (by decide)), separate (by decide) (by omega) (.inr low),
      Segment.readField ok idx⟩
  refine ⟨0x1000000, 0x4000, 0, 0, valid, by omega, rfl,
    field (j := 1) rfl (by decide) (by decide), field (j := 0) rfl (by decide) (by decide),
    ?_, field (j := 3) rfl (by decide) (by decide),
    field (j := 4) rfl (by decide) (by decide), field (j := 5) rfl (by decide) (by decide)⟩
  have h := slot valid fit
  refine ⟨access _ h.2.1 h.2.2, separate (by decide) (h.2.2.trans (by decide))
    (.inl ((show old.toNat + 296 ≤ 0x1000000 by decide).trans
      (h.1.symm ▸ Nat.le_add_right _ _))),
    Segment.readField (i := 10 + tail.length) ok ?_⟩
  simp [parts, SequenceFixture.parts, Nat.add_comm 10]

/-- The selected witness length and the path to it are protected
for every representable argument on either ABI. -/
theorem observed {permit : Word → Nat → Prop} (valid : i < count) (fit : count ≤ 2 ^ 21)
    (ok : Segment.ordered 0 (parts i count n bytes tail) = true)
    (access : ∀ a : Word, a.toNat % 8 = 0 → a.toNat + 8 ≤ 0x2000000 → permit a 8)
    (fits : n < 2 ^ 63) : (entry valid fit ok access).WitnessFields live n := by
  have h := slot valid fit
  refine ⟨⟨access 0x4048 (by decide) (by decide),
    separate (b := 0x4048) (by decide) (by decide) (by decide),
    Segment.readField (i := 6) ok rfl⟩, fits, low (by decide), low (by decide), ?_,
    low (a := 0x4048) (by decide)⟩
  change RV64.Span live (0x1000000 + (word i <<< 3)) 8
  apply high
  · exact (by decide : old.toNat ≤ 0x1000000).trans (h.1.symm ▸ Nat.le_add_right _ _)
  exact h.2.2.trans (by decide)

end BtcLean.Impl.ISA.Spend.SequenceWitnessFields
