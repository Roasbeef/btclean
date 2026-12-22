import BtcLean.Impl.ISA.Spend.DerFrame

/-!
  # Assigning the boxed script error to the errors.As target

  Both Go ABIs reserve one link word and four interface argument
  words. The external assignment may use every lower private byte.
  It copies the full 24 bytes from the actual source to the fresh
  target and leaves the source available to CHECKSIG.

  Checked claims:
  * The four caller slots hold the two interface pairs.
  * The return link, original box and disjoint reads survive.
  * The target contains all three original words.
-/

namespace BtcLean.Impl.ISA.Spend.DerFailure

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open RV64.EngineWitness (copyError copyRead)
open Scan (Framed)
open Tokenizer

set_option maxRecDepth 32768

variable {m out : Memory} {sp tag src desc dst x : Word} {n : Nat}

/-- The classifier spills its two received interface pairs. -/
def slots (m : Memory) (sp tag src desc dst : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m (sp + 8) tag)
    (sp + 16) src) (sp + 24) desc) (sp + 32) dst

/-- Private scratch extends from the guard to the callee stack pointer. -/
def privateBytes (m scratch : Memory) (sp : Word) : Memory :=
  fun a => if (a - 0x7000).toNat < stackSize sp then scratch a else m a

/-- The positive assignment copies the boxed object into the supplied target. -/
def assign (m scratch : Memory) (sp tag src desc dst : Word) : Memory :=
  copyError (privateBytes (slots m sp tag src desc dst) scratch sp) src dst

/-- The service leaves the source and link intact, spills both
arguments, and assigns all bytes of the converted object. -/
structure Assigned (m out : Memory) (sp tag src desc dst : Word) : Prop where
  /-- The service preserves the caller's saved link. -/
  link : readLE out sp 8 = readLE m sp 8
  /-- Both interface pairs remain in the argument slots. -/
  spills : readLE out (sp + 8) 8 = tag ∧ readLE out (sp + 16) 8 = src ∧
    readLE out (sp + 24) 8 = desc ∧ readLE out (sp + 32) 8 = dst
  /-- Every disjoint read is unchanged. -/
  read : ∀ x n, DisjointRead 0x7000 (stackSize sp) x n →
    DisjointRead (sp + 8) 32 x n → DisjointRead dst 24 x n →
    readLE out x n = readLE m x n
  /-- All source words survive, including unaligned subreads. -/
  source : ∀ j : Nat, j + 8 ≤ 24 → readLE out (src + word j) 8 = readLE m (src + word j) 8
  /-- Each eight-byte subread of the target equals the caller's original bytes. -/
  copied : ∀ j : Nat, j + 8 ≤ 24 → readLE out (dst + word j) 8 = readLE m (src + word j) 8

private theorem privateFrame (m scratch : Memory) (sp : Word) :
    Framed m (privateBytes m scratch sp) 0x7000 (stackSize sp) := by
  intro a n clear
  induction n with
  | zero => rw [readLE, readLE]
  | succ n ih =>
    rw [readLE, readLE, ih (fun j hj => clear j (by omega))]
    simp only [privateBytes, ite_eq_right (Nat.not_lt.mpr (clear n (by omega)))]

private theorem slotsRead (m : Memory) (sp tag src desc dst : Word) :
    Framed m (slots m sp tag src desc dst) (sp + 8) 32 := by
  intro x n gap
  have first : DisjointRead (sp + 8) 8 x n := by simpa using gap.storeField 0 8 (by decide)
  have second : DisjointRead (sp + 16) 8 x n := by
    simpa only [BitVec.add_assoc, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat]
      using gap.storeField 8 8 (by decide)
  have third : DisjointRead (sp + 24) 8 x n := by
    simpa only [BitVec.add_assoc, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat]
      using gap.storeField 16 8 (by decide)
  have fourth : DisjointRead (sp + 32) 8 x n := by
    simpa only [BitVec.add_assoc, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat]
      using gap.storeField 24 8 (by decide)
  rw [slots, fourth.read_store, third.read_store, second.read_store, first.read_store]

/-- For disjoint caller slots, source and target, the assignment
retains all caller reads outside its explicit write ranges. -/
theorem assigned (m scratch : Memory) (sp tag src desc dst : Word)
    (lower : DisjointRead 0x7000 (stackSize sp) sp 40)
    (source : DisjointRead 0x7000 (stackSize sp) src 24)
    (args : DisjointRead (sp + 8) 32 src 24)
    (objects : DisjointRead dst 24 src 24)
    (caller : DisjointRead dst 24 sp 40) :
    Assigned m (assign m scratch sp tag src desc dst) sp tag src desc dst := by
  let saved := slots m sp tag src desc dst
  let raw := privateBytes saved scratch sp
  have first := slotsRead m sp tag src desc dst
  have second := privateFrame saved scratch sp
  have third := copy_frame raw src dst
  have retained : ∀ (j : Nat), j + 8 ≤ 40 →
      readLE (assign m scratch sp tag src desc dst) (sp + word j) 8 =
        readLE saved (sp + word j) 8 := fun j fit =>
    (third _ _ (caller.field j 8 fit)).trans (second _ _ (lower.field j 8 fit))
  have valid : ∀ (j : Nat), j + 8 ≤ 24 →
      readLE raw (src + word j) 8 = readLE m (src + word j) 8 := fun j fit =>
    (second _ _ (source.field j 8 fit)).trans (first _ _ (args.field j 8 fit))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have keep := retained 0 (by decide)
    simp only [word, BitVec.add_zero] at keep
    exact keep.trans (first _ _ (by
      have gap : DisjointRead (sp + 8) 32 (sp + 0) 8 := .atOffsets sp (by decide)
      simpa using gap))
  · refine ⟨(retained 8 (by decide)).trans ?_, (retained 16 (by decide)).trans ?_,
      (retained 24 (by decide)).trans ?_, (retained 32 (by decide)).trans ?_⟩
    all_goals
      simp (disch := decide) only [saved, slots, word, DisjointRead.read_field]
      exact Scan.read_eight ..
  · intro a k lo hi obj
    exact (third _ _ obj).trans ((second _ _ lo).trans (first _ _ hi))
  · exact fun j h => (third _ _ (objects.field j 8 h)).trans (valid j h)
  intro j h
  have bound : (word j).toNat + 8 ≤ 24 := by
    simp only [word, BitVec.toNat_ofNat]
    exact Nat.le_trans (Nat.add_le_add_right (Nat.mod_le _ _) _) h
  exact (copyRead raw src dst (word j) 8 bound).trans (valid j h)

/-- Assignment leaves the actual code, pointer and length in both objects. -/
theorem Assigned.fields {code ptr len : Word} (copy : Assigned m out sp tag src desc dst)
    (fields : ErrorAt m src code ptr len) :
    ErrorAt out src code ptr len ∧ ErrorAt out dst code ptr len := by
  have keep := copy.source 0 (by decide)
  have first := copy.copied 0 (by decide)
  simp only [word, BitVec.add_zero] at keep first
  exact ⟨⟨keep.trans fields.1, (copy.source 8 (by decide)).trans fields.2.1,
    (copy.source 16 (by decide)).trans fields.2.2⟩,
    ⟨first.trans fields.1, (copy.copied 8 (by decide)).trans fields.2.1,
    (copy.copied 16 (by decide)).trans fields.2.2⟩⟩

end BtcLean.Impl.ISA.Spend.DerFailure
