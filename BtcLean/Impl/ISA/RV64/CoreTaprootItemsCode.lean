import BtcLean.Impl.ISA.RV64.CoreProgramLeaveCode
import BtcLean.Impl.ISA.RV64.CoreTaprootEnterCode

/-!
  # The witness items in the Taproot rules of RV64 VerifyWitnessProgram

  The code tests the number of items, looks for an annex in the last one and
  marks the annex in the execution data.

  Checked claims:
  * A witness without items is an error.
  * The last of at least two items is an annex when it starts with 0x50.
  * The marks of the annex are stored, and one remaining item leads to the
    key path.
-/

namespace BtcLean.Impl.ISA.RV64.CoreTaproot

open BtcLean.Impl.Btcd.RiscV (Word Memory State DisjointRead readLE storeLE put put_apply)
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreEval (Regs)
open CoreScriptHash (keepRegs joinRegs headRegs)
open CoreSpend hiding Linked
open CoreWitness
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {C : ProgramCall} {r : Nat → Word}
  {vec src a b f : Word} {n c l : Nat}

/-- The registers once the annex is known: those of every path, the number
`c` of the remaining items in S3, the witness vector and the places of the
two hashes. -/
def _root_.BtcLean.Impl.ISA.RV64.CoreWitness.ProgramCall.marking (C : ProgramCall)
    (vec src : Word) (c : Nat) : List (Nat × Word) :=
  C.ground src ++ [(19, word c), (9, vec), (23, C.sp + 553#64), (27, C.sp + 594#64)]

/-- The registers of the Taproot rules contain them. -/
theorem tapMarking (h : Regs (C.tap vec src n) r) : Regs (C.marking vec src n) r := by
  intro v mem
  refine h v ?_
  simp only [ProgramCall.marking, ProgramCall.tap, ProgramCall.main, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
  tauto

/-- Every callee keeps them. -/
theorem markingOwn : ∀ v ∈ C.marking vec src c, v.1 ∈ CoreSha.saved ∨ v = (2, C.sp) := by
  simp [ProgramCall.marking, ProgramCall.ground, ProgramCall.live, CoreSha.saved]

/-- A witness without items is an error. -/
theorem noItems (linked : Linked p m) (hold : Regs (C.tap vec src 0) r) (some : C.err ≠ 0)
    (own : DataAccess p.writable C.err 4) :
    CheckedArrives p ⟨programEntry + 870, r, m⟩ fun t =>
      t.pc = programEntry + 278 ∧ Regs (C.leaving 0) t.regs ∧
      t.mem = storeLE 4 m C.err 38#64 := by
  obtain ⟨r2, r3, r4, r21, -, r18, -⟩ := groundRegs (headRegs (headRegs hold))
  have r19 : r 19 = 0 := (mainSizes (headRegs hold)).1
  have present : (C.err == 0#64) = false := by simpa using some
  refine enterPiece .items 0 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex linked [r19, beq_self_eq_true, ↓reduceIte]
  refine Program.enterPiece .empty 4 linked (by decide) fun code ex => ?_
  simp only [Program.Piece.image] at code ex
  rv_steps 1 code ex linked [r18, present, Bool.false_eq_true, ↓reduceIte]
  rv_steps 2 code ex linked [r18]
  exact ⟨_, .refl, by dsimp only; decide, by
    simp [Regs, ProgramCall.leaving, ProgramCall.live, put_apply, r2, r3, r4, r21], rfl⟩

/-- One item has no annex. -/
theorem oneItem (linked : Linked p m) (hold : Regs (C.tap vec src 1) r) :
    CheckedArrives p ⟨programEntry + 870, r, m⟩ fun t =>
      t.pc = programEntry + 914 ∧ Regs (C.marking vec src 1) t.regs ∧ t.regs 14 = 0 ∧
      t.mem = m := by
  obtain ⟨r19, r20⟩ := mainSizes (headRegs hold)
  refine enterPiece .items 0 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex linked [r19, show (word 1 == 0#64) = false from rfl, Bool.false_eq_true,
    ↓reduceIte]
  rv_steps 1 code ex linked [r20, show (word (24 * 1) == 24#64) = true from rfl, ↓reduceIte]
  rv_steps 1 code ex linked []
  exact ⟨_, .refl, by dsimp only; decide, keepRegs (tapMarking hold) (by
    simp [ProgramCall.marking, ProgramCall.ground, ProgramCall.live, put_apply]), by
    simp [put_apply], rfl⟩

/-- The last of at least two items is an annex when it is not empty and
starts with 0x50. `b` is its first byte. -/
theorem lastItem (linked : Linked p m) (hold : Regs (C.tap vec src (n + 2)) r)
    (read : Span p.readable (src + word (24 * (n + 1))) 16)
    (even : (src + word (24 * (n + 1))).toNat % 8 = 0)
    (away : DisjointRead (C.sp - BitVec.ofNat 64 67696) (67696 + 800)
      (src + word (24 * (n + 1))) 16)
    (first : readLE m (src + word (24 * (n + 1))) 8 = a)
    (last : readLE m (src + word (24 * (n + 1)) + 8#64) 8 = a + word l) (small : l ≤ 4000000)
    (few : n + 2 ≤ 4000000) (byte : 0 < l → Span p.readable a 1 ∧
      DisjointRead (C.sp - BitVec.ofNat 64 67696) (67696 + 800) a 1 ∧ readLE m a 1 = b) :
    CheckedArrives p ⟨programEntry + 870, r, m⟩ fun t => t.mem = m ∧
      if 0 < l ∧ b = 0x50#64 then t.pc = programEntry + 1072 ∧
        Regs (C.tap vec src (n + 2)) t.regs ∧ t.regs 24 = src + word (24 * (n + 1))
      else t.pc = programEntry + 914 ∧ Regs (C.marking vec src (n + 2)) t.regs ∧
        t.regs 14 = 0 := by
  have r22 := (groundRegs (headRegs (headRegs hold))).2.2.2.2.2.2.1
  obtain ⟨r19, r20⟩ := mainSizes (headRegs hold)
  have v0 := first_access read even 8 (by decide) (by decide)
  have v8 := field_access read even 8#64 8 (by decide) (by decide)
  have g0 : DisjointRead (C.sp - BitVec.ofNat 64 67696) (67696 + 800)
      (src + word (24 * (n + 1))) 8 := fun i lt => away i (by omega)
  have g8 := away.field 8 8 (by decide)
  have split : word (24 * (n + 2)) = word (24 * (n + 1)) + 24#64 := by
    rw [show 24 * (n + 2) = 24 * (n + 1) + 24 by ring, ← X86.Counts.add]
  have at0 : src + (word (24 * (n + 2)) + 18446744073709551592#64) =
      src + word (24 * (n + 1)) := by
    rw [split, BitVec.add_assoc, show (24#64 + 18446744073709551592#64 : Word) = 0#64 by decide,
      BitVec.add_zero]
  have at8 : src + (word (24 * (n + 2)) + 18446744073709551600#64) =
      src + (word (24 * (n + 1)) + 8#64) := by
    rw [split, BitVec.add_assoc, show (24#64 + 18446744073709551600#64 : Word) = 8#64 by decide]
  have zero : (word (24 * (n + 2)) == 0#64) = false := by
    rw [show (0#64 : Word) = word 0 from rfl, X86.Counts.same (by omega) (by omega)]
    simp
  have one : (word (n + 2) == 0#64) = false := by
    rw [show (0#64 : Word) = word 0 from rfl, X86.Counts.same (by omega) (by omega)]
    simp
  have more : (word (24 * (n + 2)) == 24#64) = false := by
    rw [show (24#64 : Word) = word 24 from rfl, X86.Counts.same (by omega) (by omega)]
    simp
  have empty : (a == a + word l) = decide (l = 0) := by
    by_cases none : l = 0
    · subst none
      simp [word]
    · have ne : word l ≠ 0#64 := by
        intro eq
        have := congrArg BitVec.toNat eq
        simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show l < 2 ^ 64 by omega)] at this
        omega
      have differ : a ≠ a + word l := by
        intro eq
        apply ne
        have := congrArg (· - a) eq
        simpa using this.symm
      simp [none, differ]
  rw [BitVec.add_assoc] at last v8
  rw [show src + word (24 * (n + 1)) + BitVec.ofNat 64 8 = src + (word (24 * (n + 1)) + 8#64)
    from BitVec.add_assoc ..] at g8
  refine enterPiece .items 0 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex linked [r19, one, Bool.false_eq_true, ↓reduceIte]
  rv_steps 1 code ex linked [r20, more, Bool.false_eq_true, ↓reduceIte]
  rv_steps 1 code ex linked [r20, r22, at0, at8, first, last, empty,
    X86.StackReads.foreign g0, X86.StackReads.foreign g8]
  have marking (w : Word) : Regs (C.marking vec src (n + 2)) (put (put (put (put (put (put r 15
      24#64) 17 (word (24 * (n + 2)) + 18446744073709551592#64)) 24 (src + word (24 * (n + 1))))
      15 a) 14 (a + word l)) 14 w) := keepRegs (tapMarking hold) (by
    simp [ProgramCall.marking, ProgramCall.ground, ProgramCall.live, put_apply])
  by_cases none : l = 0
  · simp only [none, decide_true, ↓reduceIte]
    rv_steps 1 code ex linked []
    simp only [false_and, ↓reduceIte]
    exact ⟨_, .refl, rfl, by dsimp only; decide, keepRegs (tapMarking hold) (by
      simp [ProgramCall.marking, ProgramCall.ground, ProgramCall.live, put_apply]),
      by simp [put_apply]⟩
  · obtain ⟨live, gap, value⟩ := byte (by omega)
    have access : DataAccess p.readable a 1 := ⟨Nat.mod_one _, live⟩
    simp only [none, decide_false, Bool.false_eq_true, ↓reduceIte]
    rv_steps 1 code ex linked [value, X86.StackReads.foreign gap]
    have some : 0 < l := by omega
    by_cases tag : b = 80#64
    · simp only [tag, beq_self_eq_true, ↓reduceIte, some, and_self]
      exact ⟨_, .refl, rfl, by dsimp only; decide, keepRegs hold (by
        simp [ProgramCall.tap, ProgramCall.main, ProgramCall.ground, ProgramCall.live, put_apply]),
        by simp [put_apply]⟩
    · have differ : (b == 80#64) = false := by simpa using tag
      simp only [differ, tag, and_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, .refl, rfl, by dsimp only; decide, keepRegs (tapMarking hold) (by
        simp [ProgramCall.marking, ProgramCall.ground, ProgramCall.live, put_apply]),
        by simp [put_apply]⟩

/-- The slots of the two marks of the annex. -/
def markSlots : List (Word × Nat) := [(593#64, 1), (592#64, 1)]

/-- The marks of the annex are stored, and the number of the remaining items
chooses the path. -/
theorem marks (linked : Linked p m) (room : Room p 67696 800 0 C.sp)
    (hold : Regs (C.marking vec src c) r) (present : Bool)
    (flag : r 14 = if present then 1 else 0) (few : c ≤ 4000000) :
    CheckedArrives p ⟨programEntry + 914, r, m⟩ fun t =>
      t.pc = programEntry + (if c = 1 then 1014 else 928) ∧
      Regs (C.marking vec src c) t.regs ∧ Changes (spots C.sp markSlots) m t.mem ∧
      readLE t.mem (C.sp + 592#64) 1 = 1 ∧
      readLE t.mem (C.sp + 593#64) 1 = if present then 1 else 0 := by
  have r2 := (groundRegs (headRegs hold)).1
  have r19 : r 19 = word c := hold (19, word c) (by simp [ProgramCall.marking])
  have test : (word c == 1#64) = decide (c = 1) := X86.Counts.same (by omega) (by decide)
  refine enterPiece .items 44 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_walk code ex room [r2, r19, flag, test]
  have regs := keepRegs hold (t := put r 15 1#64) (by
    simp [ProgramCall.marking, ProgramCall.ground, ProgramCall.live, put_apply])
  have keep : Changes (spots C.sp markSlots) m (storeLE 1 (storeLE 1 m (C.sp + 593#64)
      (if present then 1 else 0)) (C.sp + 592#64) 1#64) := by
    simp only [markSlots]
    repeat first
      | with_reducible exact Changes.refl
      | with_reducible refine X86.StackReads.spot ?_ _ (by decide)
  by_cases one : c = 1
  · subst one
    simp only [decide_true, ↓reduceIte]
    refine ⟨_, .refl, by dsimp only; decide, regs, keep, by rv_norm [BitVec.add_zero]; decide, ?_⟩
    cases present <;> (rv_norm [BitVec.add_zero]; decide)
  · simp only [one, decide_false, Bool.false_eq_true, ↓reduceIte]
    refine ⟨_, .refl, by dsimp only; decide, regs, keep, by rv_norm [BitVec.add_zero]; decide, ?_⟩
    cases present <;> (rv_norm [BitVec.add_zero]; decide)

/-- The sizes that the Taproot rules allow for a control block. -/
def controlFits (l : Nat) : Prop := 33 ≤ l ∧ l - 33 ≤ 4096 ∧ (l - 33) % 32 = 0

instance (l : Nat) : Decidable (controlFits l) := by unfold controlFits; infer_instance

/-- The last remaining item is the control block. A control block of another
size is an error. -/
theorem controlSize (linked : Linked p m) (room : Room p 67696 800 0 C.sp)
    (hold : Regs (C.marking vec src (n + 2)) r)
    (read : Span p.readable (src + word (24 * (n + 1))) 16)
    (even : (src + word (24 * (n + 1))).toNat % 8 = 0)
    (away : DisjointRead (C.sp - BitVec.ofNat 64 67696) (67696 + 800)
      (src + word (24 * (n + 1))) 16)
    (first : readLE m (src + word (24 * (n + 1))) 8 = a)
    (last : readLE m (src + word (24 * (n + 1)) + 8#64) 8 = a + word l) (small : l ≤ 4000000)
    (few : n + 2 ≤ 4000000) (field : readLE m (C.sp + 180#64) 4 = 0) (some : C.err ≠ 0)
    (own : DataAccess p.writable C.err 4) :
    CheckedArrives p ⟨programEntry + 928, r, m⟩ fun t =>
      if controlFits l then t.pc = programEntry + 1188 ∧
        Regs (C.marking vec src (n + 2)) t.regs ∧ t.regs 25 = src + word (24 * (n + 1)) ∧
        t.regs 15 = word (24 * (n + 1)) ∧ t.regs 13 = a ∧ t.mem = m
      else t.pc = programEntry + 262 ∧ Regs (C.leaving 0) t.regs ∧ t.regs 14 = 0 ∧
        t.mem = storeLE 4 m C.err 47#64 := by
  obtain ⟨r2, r3, r4, r21, -, r18, r22, -⟩ := groundRegs (headRegs hold)
  have r19 : r 19 = word (n + 2) := hold (19, word (n + 2)) (by simp [ProgramCall.marking])
  have present : (C.err == 0#64) = false := by simpa using some
  have v0 := first_access read even 8 (by decide) (by decide)
  have v8 := field_access read even 8#64 8 (by decide) (by decide)
  have g0 : DisjointRead (C.sp - BitVec.ofNat 64 67696) (67696 + 800)
      (src + word (24 * (n + 1))) 8 := fun i lt => away i (by omega)
  have g8 := away.field 8 8 (by decide)
  rw [BitVec.add_assoc] at last v8
  rw [show src + word (24 * (n + 1)) + BitVec.ofNat 64 8 = src + (word (24 * (n + 1)) + 8#64)
    from BitVec.add_assoc ..] at g8
  have index : ((word (n + 2) + 18446744073709551615#64) <<< 1 +
      (word (n + 2) + 18446744073709551615#64)) <<< 3 = word (24 * (n + 1)) := by
    have dec : word (n + 2) + 18446744073709551615#64 = word (n + 1) := by
      rw [show n + 2 = (n + 1) + 1 from rfl, ← X86.Counts.add, BitVec.add_assoc,
        show (word 1 + 18446744073709551615#64 : Word) = 0#64 by decide, BitVec.add_zero]
    rw [dec]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, word, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show n + 1 < 2 ^ 64 by omega)]
    omega
  refine enterPiece .items 58 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex linked [r19, r22, index, first, last, X86.Counts.distance,
    X86.StackReads.foreign g0, X86.StackReads.foreign g8]
  by_cases range : 33 ≤ l ∧ l - 33 ≤ 4096
  · have eqw : word l + 18446744073709551583#64 = word (l - 33) := by
      have split : word l = word (l - 33) + word 33 := by
        rw [X86.Counts.add]
        congr 1
        omega
      rw [split, BitVec.add_assoc, show (word 33 + 18446744073709551583#64 : Word) = 0#64 by
        decide, BitVec.add_zero]
    have below : decide (4096 < (word (l - 33)).toNat) = false := by
      rw [X86.Counts.value (by omega)]
      simp only [decide_eq_false_iff_not, not_lt]
      exact range.2
    rw [eqw]
    simp only [below, Bool.false_eq_true, ↓reduceIte]
    have mask : (word (l - 33) &&& 31#64 == 0#64) = decide ((l - 33) % 32 = 0) := by
      have low : (word (l - 33) &&& 31#64).toNat = (l - 33) % 32 := by
        rw [BitVec.toNat_and, X86.Counts.value (by omega), show (31#64).toNat = 2 ^ 5 - 1 from rfl,
          Nat.and_two_pow_sub_one_eq_mod]
      by_cases zero : (l - 33) % 32 = 0
      · simp only [zero, decide_true, beq_iff_eq]
        exact BitVec.eq_of_toNat_eq (by rw [low, zero]; rfl)
      · simp only [zero, decide_false, beq_eq_false_iff_ne, ne_eq]
        intro eq
        have := congrArg BitVec.toNat eq
        rw [low] at this
        exact zero this
    rv_steps 1 code ex linked [mask]
    by_cases zero : (l - 33) % 32 = 0
    · have fits : controlFits l := ⟨range.1, range.2, zero⟩
      simp only [zero, decide_true, ↓reduceIte, fits]
      exact ⟨_, .refl, by dsimp only; decide, keepRegs hold (by
        simp [ProgramCall.marking, ProgramCall.ground, ProgramCall.live, put_apply]),
        by simp [put_apply], by simp [put_apply], by simp [put_apply], rfl⟩
    · have bad : ¬controlFits l := fun fits => zero fits.2.2
      simp only [zero, decide_false, Bool.false_eq_true, ↓reduceIte, bad]
      rv_steps 1 code ex room [r2, field, X86.Counts.signed (n := 0) (by decide), r18, present,
        Bool.false_eq_true, ↓reduceIte]
      rv_steps 2 code ex linked [r18]
      exact ⟨_, .refl, by dsimp only; decide, by
        simp [Regs, ProgramCall.leaving, ProgramCall.live, put_apply, r2, r3, r4, r21],
        by simp [put_apply], rfl⟩
  · have above : decide (4096 < (word l + 18446744073709551583#64).toNat) = true := by
      rw [decide_eq_true_iff]
      by_cases low : 33 ≤ l
      · have split : word l = word (l - 33) + word 33 := by
          rw [X86.Counts.add]
          congr 1
          omega
        rw [split, BitVec.add_assoc, show (word 33 + 18446744073709551583#64 : Word) = 0#64 by
          decide, BitVec.add_zero, X86.Counts.value (by omega)]
        omega
      · rw [show (18446744073709551583#64 : Word) = word 18446744073709551583 from rfl,
          X86.Counts.add, X86.Counts.value (by omega)]
        omega
    have bad : ¬controlFits l := fun fits => range ⟨fits.1, fits.2.1⟩
    simp only [above, ↓reduceIte, bad]
    rv_steps 1 code ex room [r2, field, X86.Counts.signed (n := 0) (by decide), r18, present,
      Bool.false_eq_true, ↓reduceIte]
    rv_steps 2 code ex linked [r18]
    exact ⟨_, .refl, by dsimp only; decide, by
      simp [Regs, ProgramCall.leaving, ProgramCall.live, put_apply, r2, r3, r4, r21],
      by simp [put_apply], rfl⟩

end BtcLean.Impl.ISA.RV64.CoreTaproot
