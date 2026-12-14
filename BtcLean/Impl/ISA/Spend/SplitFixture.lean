import BtcLean.Impl.ISA.Spend.SequenceFixture

/-!
  # Two nonempty script slices for the linked btcd callers

  The caller passes the locking script in registers. The selected
  transaction input points at a separate unlocking slice. Only the
  selected slot and the fields loaded by the constructor are needed.
  Both targets reuse the input pointer array from SequenceFixture.

  Checked claims:
  * Both scripts fit below the linked images, outside the caller frame.
  * The constructor reads the supplied input index, count and scriptSig
    header, and both script pointers recover the supplied bytes.
-/

namespace BtcLean.Impl.ISA.Spend.SplitFixture

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old separate)

variable {i count : Nat} {sig pk : List UInt8} {tail : List Segment}

/-- Both caller layouts contain the selected scriptSig, the locking
script and the linked images, followed by the selected input slot. -/
def parts (i count : Nat) (sig pk : List UInt8) (tail : List Segment) : List Segment :=
  [.field 0x2008 0x1000000, .field 0x2010 (word count), .field 0x2018 (word count),
   .field 0x4028 0xc000, .field 0x4030 (word sig.length), .field 0x4038 (word sig.length),
   .field 0x6010 0x7000, .field 0x8000 0x5000,
   .image 0x9000 (pk.map UInt8.toBitVec).toArray,
   .image 0xc000 (sig.map UInt8.toBitVec).toArray] ++
    (tail ++ [.field (0x1000000 + (word i <<< 3)) 0x4000])

private theorem lower {x y : Nat} {xs : List Segment} (lo : y ≤ x)
    (ordered : Segment.ordered x xs = true) : Segment.ordered y xs = true := by
  cases xs with
  | nil => rfl
  | cons seg rest =>
    simp only [Segment.ordered, Bool.and_eq_true, decide_eq_true_eq] at ordered ⊢
    exact ⟨⟨lo.trans ordered.1.1, ordered.1.2⟩, ordered.2⟩

/-- The unlocking bytes fit between the locking slice and the linked
images. All fields and the selected pointer remain disjoint. -/
theorem ordered (valid : i < count) (fit : count ≤ 2 ^ 21)
    (sigSmall : sig.length ≤ 10000) (pkSmall : pk.length ≤ 10000)
    (code : Segment.ordered 0xf000 (tail ++ [.field 0x1000000 0x4000]) = true) :
    Segment.ordered 0 (parts i count sig pk tail) = true := by
  apply SequenceFixture.ordered valid fit pkSmall
    (tail := .image 0xc000 (sig.map UInt8.toBitVec).toArray :: tail)
  simp only [List.cons_append, Segment.ordered, Segment.image, List.size_toArray,
    List.length_map, Bool.and_eq_true, decide_eq_true_eq,
    show (0xc000 : Word).toNat = 0xc000 by decide]
  exact ⟨⟨le_rfl, by omega⟩, lower (by omega) code⟩

/-- Reading any in-bounds locking byte recovers the corresponding
byte from the selected coin's script. -/
theorem locking (ok : Segment.ordered 0 (parts i count sig pk tail) = true) :
    ∀ j (hj : j < pk.length),
      Segment.load (parts i count sig pk tail) (0x9000 + word j) = pk[j].toBitVec := by
  intro j hj
  have mapped := Segment.mapped (base := 0x9000) (code := (pk.map UInt8.toBitVec).toArray)
    (i := 8) ok rfl
  have seen := mapped j (by simpa using hj)
  simpa [word, getElem!_pos, hj] using seen

/-- Reading any in-bounds unlocking byte recovers the corresponding
byte from the selected input's scriptSig. -/
theorem unlocking (ok : Segment.ordered 0 (parts i count sig pk tail) = true) :
    ∀ j (hj : j < sig.length),
      Segment.load (parts i count sig pk tail) (0xc000 + word j) = sig[j].toBitVec := by
  intro j hj
  have mapped := Segment.mapped (base := 0xc000) (code := (sig.map UInt8.toBitVec).toArray)
    (i := 9) ok rfl
  have seen := mapped j (by simpa using hj)
  simpa [word, getElem!_pos, hj] using seen

/-- The constructor reads the supplied input count and the scriptSig header
through the selected slot with each field clear of its spill area. -/
def entry {permit : Word → Nat → Prop} (valid : i < count) (fit : count ≤ 2 ^ 21)
    (ok : Segment.ordered 0 (parts i count sig pk tail) = true)
    (access : ∀ a : Word, a.toNat % 8 = 0 → a.toNat + 8 ≤ 0x2000000 → permit a 8) :
    Entry permit (Segment.load (parts i count sig pk tail)) old 0x2000 (word i) i count
      sig.length := by
  have field {j : Nat} {a v : Word} (idx : (parts i count sig pk tail)[j]? = some (.field a v))
      (aligned : a.toNat % 8 = 0) (low : a.toNat + 8 ≤ old.toNat) :
      Field permit (Segment.load (parts i count sig pk tail)) old a v :=
    ⟨access a aligned (low.trans (by decide)), separate (by decide) (by omega) (.inr low),
      Segment.readField ok idx⟩
  refine ⟨0x1000000, 0x4000, 0xc000, word sig.length, valid, by omega, rfl,
    field (j := 1) rfl (by decide) (by decide), field (j := 0) rfl (by decide) (by decide),
    ?_, field (j := 3) rfl (by decide) (by decide),
    field (j := 4) rfl (by decide) (by decide), field (j := 5) rfl (by decide) (by decide)⟩
  have h := SequenceFixture.slot valid fit
  refine ⟨access _ h.2.1 h.2.2, separate (by decide) (h.2.2.trans (by decide))
    (.inl ((show old.toNat + 296 ≤ 0x1000000 by decide).trans
      (h.1.symm ▸ Nat.le_add_right _ _))),
    Segment.readField (i := 10 + tail.length) ok ?_⟩
  simp [parts, Nat.add_comm 10]

end BtcLean.Impl.ISA.Spend.SplitFixture
