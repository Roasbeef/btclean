import BtcLean.Impl.ISA.RV64.EngineWitnessMemory

/-!
  # A common btcd entry for an arbitrary locking script

  The two targets share the low caller fields and the selected
  transaction input. The linked images follow the locking bytes.
  A separate 16 MiB range holds the input pointer array. Only
  the slot read by the constructor is populated. The bound on
  the input count comes from this memory layout.

  Checked claims:
  * The selected pointer fits in the array and the fields are
    outside the caller's spills.
  * Both decoders see the original locking bytes, count, index
    and nil scriptSig of the selected input.
-/

namespace BtcLean.Impl.ISA.Spend.SequenceFixture

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old separate)

variable {i count : Nat} {bytes : List UInt8} {tail : List Segment}

/-- The caller supplies a transaction slice, the selected nil scriptSig,
the stack guard, the link, the full locking script and the linked images.
The last segment stores the selected input pointer. -/
def parts (i count : Nat) (bytes : List UInt8) (tail : List Segment) : List Segment :=
  [.field 0x2008 0x1000000, .field 0x2010 (word count), .field 0x2018 (word count),
   .field 0x4028 0, .field 0x4030 0, .field 0x4038 0,
   .field 0x6010 0x7000, .field 0x8000 0x5000,
   .image 0x9000 (bytes.map UInt8.toBitVec).toArray] ++
    (tail ++ [.field (0x1000000 + (word i <<< 3)) 0x4000])

/-- The scaled Go input index selects the aligned slot at byte offset
eight times the index. The whole word fits in the reserved array. -/
theorem slot (valid : i < count) (fit : count ≤ 2 ^ 21) :
    let a : Word := 0x1000000 + (word i <<< 3)
    a.toNat = 0x1000000 + 8 * i ∧ a.toNat % 8 = 0 ∧ a.toNat + 8 ≤ 0x2000000 := by
  dsimp only
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, word, BitVec.toNat_ofNat,
    show ((0x1000000 : Nat) : Word).toNat = 0x1000000 by decide, Nat.shiftLeft_eq]
  omega

private theorem atSlot {x y : Nat} {a : Word}
    (images : Segment.ordered x (tail ++ [.field 0x1000000 0x4000]) = true)
    (lo : y ≤ x) (start : 0x1000000 ≤ a.toNat) (stop : a.toNat + 8 ≤ 0x2000000) :
    Segment.ordered y (tail ++ [.field a 0x4000]) = true := by
  induction tail generalizing x y with
  | nil =>
    simp only [List.nil_append, Segment.ordered, Bool.and_eq_true, decide_eq_true_eq,
      Segment.field, show (0x1000000 : Word).toNat = 0x1000000 by decide] at images ⊢
    exact ⟨⟨by omega, by omega⟩, trivial⟩
  | cons hd rest ih =>
    simp only [List.cons_append, Segment.ordered, Bool.and_eq_true, decide_eq_true_eq] at images ⊢
    exact ⟨⟨lo.trans images.1.1, images.1.2⟩, ih images.2 le_rfl⟩

/-- The script fits below the first image and the selected input slot
lies beyond every linked symbol, including the initialized data. -/
theorem ordered (valid : i < count) (fit : count ≤ 2 ^ 21) (small : bytes.length ≤ 10000)
    (code : Segment.ordered 0xc000 (tail ++ [.field 0x1000000 0x4000]) = true) :
    Segment.ordered 0 (parts i count bytes tail) = true := by
  have h := slot valid fit
  simp only [parts, List.cons_append, List.nil_append, Segment.ordered, Segment.field,
    Segment.image, List.size_toArray, List.length_map, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, ⟨by decide, ?_⟩, atSlot code ?_ ?_ h.2.2⟩
  · rw [show (0x9000 : Word).toNat = 0x9000 by decide]
    omega
  · rw [show (0x9000 : Word).toNat = 0x9000 by decide]
    omega
  · exact h.1.symm ▸ Nat.le_add_right _ _

/-- Reading any in-bounds locking byte recovers the corresponding
byte from the selected coin's script. -/
theorem script (ok : Segment.ordered 0 (parts i count bytes tail) = true) :
    ∀ j (hj : j < bytes.length),
      Segment.load (parts i count bytes tail) (0x9000 + word j) = bytes[j].toBitVec := by
  intro j hj
  have mapped := Segment.mapped (base := 0x9000) (code := (bytes.map UInt8.toBitVec).toArray)
    (i := 8) ok rfl
  have seen := mapped j (by simpa using hj)
  simpa [word, getElem!_pos, hj] using seen

/-- The constructor reads the supplied input count and a nil scriptSig
through the selected slot with each field clear of its spill area. -/
def entry {permit : Word → Nat → Prop} (valid : i < count) (fit : count ≤ 2 ^ 21)
    (ok : Segment.ordered 0 (parts i count bytes tail) = true)
    (access : ∀ a : Word, a.toNat % 8 = 0 → a.toNat + 8 ≤ 0x2000000 → permit a 8) :
    Entry permit (Segment.load (parts i count bytes tail)) old 0x2000 (word i) i count 0 := by
  have field {j : Nat} {a v : Word} (idx : (parts i count bytes tail)[j]? = some (.field a v))
      (aligned : a.toNat % 8 = 0) (low : a.toNat + 8 ≤ old.toNat) :
      Field permit (Segment.load (parts i count bytes tail)) old a v :=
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
    Segment.readField (i := 9 + tail.length) ok ?_⟩
  simp [parts, Nat.add_comm 9]

end BtcLean.Impl.ISA.Spend.SequenceFixture
