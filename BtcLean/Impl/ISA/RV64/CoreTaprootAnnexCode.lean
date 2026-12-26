import BtcLean.Impl.ISA.RV64.CoreTaprootItemsCode

/-!
  # The annex blocks of RV64 VerifyWitnessProgram

  The code hashes the annex with a fresh SHA-256 context: first its length
  as a compact size, then its bytes. The digest goes into the execution
  data.

  Checked claims:
  * Every call gets the context, the length, the bytes or the place of the
    digest that the reference uses.
  * The count of the remaining items drops by one.
-/

namespace BtcLean.Impl.ISA.RV64.CoreTaproot

open BtcLean.Impl.Btcd.RiscV (Word Memory State DisjointRead readLE storeLE put put_apply)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreEval (Regs)
open CoreScriptHash (keepRegs joinRegs headRegs)
open CoreSpend hiding Linked
open CoreWitness
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {C : ProgramCall} {r : Nat → Word}
  {vec src row a : Word} {n c l : Nat}

/-- The registers while the annex is hashed: those of the marks, S8 and the
context in S9. -/
def _root_.BtcLean.Impl.ISA.RV64.CoreWitness.ProgramCall.annexing (C : ProgramCall)
    (vec src : Word) (c : Nat) (s8 : Word) : List (Nat × Word) :=
  C.marking vec src c ++ [(24, s8), (25, C.sp + 448#64)]

/-- Every callee keeps them. -/
theorem annexingOwn {s8 : Word} : ∀ v ∈ C.annexing vec src c s8,
    v.1 ∈ CoreSha.saved ∨ v = (2, C.sp) := by
  simp [ProgramCall.annexing, ProgramCall.marking, ProgramCall.ground, ProgramCall.live,
    CoreSha.saved]

/-- The registers one by one. -/
theorem annexingRegs {s8 : Word} (h : Regs (C.annexing vec src c s8) r) :
    r 2 = C.sp ∧ r 19 = word c ∧ r 24 = s8 ∧ r 25 = C.sp + 448#64 ∧ r 27 = C.sp + 594#64 := by
  refine ⟨h (2, _) ?_, h (19, word c) ?_, h (24, _) ?_, h (25, _) ?_, h (27, _) ?_⟩ <;>
    simp [ProgramCall.annexing, ProgramCall.marking, ProgramCall.ground, ProgramCall.live]

/-- A step that keeps the other registers may change the count and S8. -/
theorem annexingMove {s8 s8' : Word} {c' : Nat} {t : Nat → Word}
    (h : Regs (C.annexing vec src c s8) r)
    (keep : ∀ j ∈ [2, 3, 4, 21, 8, 18, 22, 26, 9, 23, 27, 25], t j = r j)
    (count : t 19 = word c') (other : t 24 = s8') : Regs (C.annexing vec src c' s8') t := by
  intro v mem
  simp only [ProgramCall.annexing, ProgramCall.marking, ProgramCall.ground, ProgramCall.live,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem
  have old (v : Nat × Word) (inside : v ∈ C.annexing vec src c s8) (j : v.1 ∈ [2, 3, 4, 21, 8,
      18, 22, 26, 9, 23, 27, 25]) : t v.1 = v.2 := (keep _ j).trans (h v inside)
  rcases mem with ((((rfl | rfl | rfl | rfl) | rfl | rfl | rfl | rfl) | rfl | rfl | rfl | rfl) |
    rfl | rfl)
  all_goals first
    | exact count
    | exact other
    | exact old _ (by simp [ProgramCall.annexing, ProgramCall.marking, ProgramCall.ground,
        ProgramCall.live]) (by simp)

/-- Show that a step keeps the registers of the hash. -/
local macro "annex_kept" : tactic => `(tactic| simp [ProgramCall.annexing,
  ProgramCall.marking, ProgramCall.ground, ProgramCall.live, put_apply])

/-- The context is cleared. -/
theorem annexFill (linked : Linked p m) (hold : Regs (C.tap vec src (n + 2)) r)
    (at_ : r 24 = row) :
    CheckedArrives p ⟨programEntry + 1072, r, m⟩ fun t =>
      t.pc = coreRV64MemsetPLTBase ∧ t.regs 1 = programEntry + 1092 ∧
      t.regs 10 = C.sp + 448#64 ∧ t.regs 11 = 0 ∧ t.regs 12 = 104 ∧
      Regs (C.annexing vec src (n + 2) row) t.regs ∧ t.mem = m := by
  have r2 := (groundRegs (headRegs (headRegs hold))).1
  refine enterPiece .annex 0 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_walk code ex linked [r2]
  refine ⟨_, .refl, by dsimp only; decide, rfl, rfl, rfl, rfl, ?_, rfl⟩
  refine joinRegs (keepRegs (tapMarking hold) (by annex_kept)) ?_
  simp [Regs, put_apply, at_]

/-- The context is set up, and the annex no longer counts as an item. -/
theorem annexStart (linked : Linked p m) (hold : Regs (C.annexing vec src (n + 2) row) r) :
    CheckedArrives p ⟨programEntry + 1092, r, m⟩ fun t =>
      t.pc = coreRV64Sha256CtorBase ∧ t.regs 1 = programEntry + 1100 ∧
      t.regs 10 = C.sp + 448#64 ∧ Regs (C.annexing vec src (n + 1) row) t.regs ∧ t.mem = m := by
  obtain ⟨r2, r19, -, r25, -⟩ := annexingRegs hold
  have dec : word (n + 2) + 18446744073709551615#64 = word (n + 1) := by
    rw [show n + 2 = (n + 1) + 1 from rfl, ← X86.Counts.add, BitVec.add_assoc,
      show (word 1 + 18446744073709551615#64 : Word) = 0#64 by decide, BitVec.add_zero]
  refine enterPiece .annex 20 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_walk code ex linked [r2, r19, r25, dec]
  refine ⟨_, .refl, by dsimp only; decide, rfl, rfl, annexingMove hold (by
    simp [put_apply]) (by simp [put_apply]) (by simp [put_apply, (annexingRegs hold).2.2.1]),
    rfl⟩

/-- The length of the annex goes into the hash. -/
theorem annexCount (linked : Linked p m) (hold : Regs (C.annexing vec src c row) r)
    (read : Span p.readable row 16) (even : row.toNat % 8 = 0)
    (away : DisjointRead (C.sp - BitVec.ofNat 64 67696) (67696 + 800) row 16)
    (first : readLE m row 8 = a) (last : readLE m (row + 8#64) 8 = a + word l) :
    CheckedArrives p ⟨programEntry + 1100, r, m⟩ fun t =>
      t.pc = coreRV64WriteCompactSizeBase ∧ t.regs 1 = programEntry + 1120 ∧
      t.regs 10 = C.sp + 448#64 ∧ t.regs 11 = word l ∧
      Regs (C.annexing vec src c row) t.regs ∧ t.mem = m := by
  obtain ⟨r2, -, r24, r25, -⟩ := annexingRegs hold
  have v0 := first_access read even 8 (by decide) (by decide)
  have v8 := field_access read even 8#64 8 (by decide) (by decide)
  have g0 : DisjointRead (C.sp - BitVec.ofNat 64 67696) (67696 + 800) row 8 :=
    fun i lt => away i (by omega)
  have g8 := away.field 8 8 (by decide)
  refine enterPiece .annex 28 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_walk code ex linked [r2, r24, r25, first, last, X86.Counts.distance,
    X86.StackReads.foreign g0, X86.StackReads.foreign g8]
  exact ⟨_, .refl, by dsimp only; decide, rfl, rfl, rfl, keepRegs hold (by annex_kept), rfl⟩

/-- The bytes of a nonempty annex go into the hash. -/
theorem annexWrite (linked : Linked p m) (hold : Regs (C.annexing vec src c row) r)
    (read : Span p.readable row 16) (even : row.toNat % 8 = 0)
    (away : DisjointRead (C.sp - BitVec.ofNat 64 67696) (67696 + 800) row 16)
    (first : readLE m row 8 = a) (last : readLE m (row + 8#64) 8 = a + word l)
    (small : l ≤ 4000000) :
    CheckedArrives p ⟨programEntry + 1120, r, m⟩ fun t =>
      Regs (C.annexing vec src c row) t.regs ∧ t.mem = m ∧
      if l = 0 then t.pc = programEntry + 1140
      else t.pc = coreRV64Sha256WriteBase ∧ t.regs 1 = programEntry + 1140 ∧
        t.regs 10 = C.sp + 448#64 ∧ t.regs 11 = a ∧ t.regs 12 = word l := by
  obtain ⟨r2, -, r24, r25, -⟩ := annexingRegs hold
  have v0 := first_access read even 8 (by decide) (by decide)
  have v8 := field_access read even 8#64 8 (by decide) (by decide)
  have g0 : DisjointRead (C.sp - BitVec.ofNat 64 67696) (67696 + 800) row 8 :=
    fun i lt => away i (by omega)
  have g8 := away.field 8 8 (by decide)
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
  refine enterPiece .annex 48 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex linked [r2, r24, r25, first, last, empty,
    X86.StackReads.foreign g0, X86.StackReads.foreign g8]
  by_cases none : l = 0
  · simp only [none, decide_true, ↓reduceIte]
    exact ⟨_, .refl, keepRegs hold (by annex_kept), rfl, by dsimp only; decide⟩
  · simp only [none, decide_false, Bool.false_eq_true, ↓reduceIte]
    rv_steps 1 code ex linked [r25, X86.Counts.distance]
    exact ⟨_, .refl, keepRegs hold (by annex_kept), rfl, by dsimp only; decide, rfl, rfl, rfl,
      rfl⟩

/-- The slots of the digest. -/
def digestSlots : List (Word × Nat) := [(216#64, 32)]

/-- The digest gets a cleared place in the frame. -/
theorem annexFinish (linked : Linked p m) (room : Room p 67696 800 0 C.sp)
    (hold : Regs (C.annexing vec src c row) r) :
    CheckedArrives p ⟨programEntry + 1140, r, m⟩ fun t =>
      t.pc = coreRV64Sha256FinalizeBase ∧ t.regs 1 = programEntry + 1160 ∧
      t.regs 10 = C.sp + 448#64 ∧ t.regs 11 = C.sp + 216#64 ∧
      Regs (C.annexing vec src c (C.sp + 216#64)) t.regs ∧
      Changes (spots C.sp digestSlots) m t.mem := by
  obtain ⟨r2, r19, -, r25, -⟩ := annexingRegs hold
  refine enterPiece .annex 68 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_walk code ex room [r2, r25]
  refine ⟨_, .refl, by dsimp only; decide, rfl, rfl, rfl, annexingMove hold (by
    simp [put_apply]) (by simp [put_apply, r19]) (by simp [put_apply]), ?_⟩
  simp only [digestSlots]
  repeat first
    | with_reducible exact Changes.refl
    | with_reducible refine X86.StackReads.spot ?_ _ (by decide)

/-- The digest goes into the execution data. -/
theorem annexCopy (linked : Linked p m) (hold : Regs (C.annexing vec src c (C.sp + 216#64)) r) :
    CheckedArrives p ⟨programEntry + 1160, r, m⟩ fun t =>
      t.pc = coreRV64MemcpyPLTBase ∧ t.regs 1 = programEntry + 1176 ∧
      t.regs 10 = C.sp + 594#64 ∧ t.regs 11 = C.sp + 216#64 ∧ t.regs 12 = 32 ∧
      Regs (C.annexing vec src c (C.sp + 216#64)) t.regs ∧ t.mem = m := by
  obtain ⟨r2, -, r24, -, r27⟩ := annexingRegs hold
  refine enterPiece .annex 88 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_walk code ex linked [r2, r24, r27]
  exact ⟨_, .refl, by dsimp only; decide, rfl, rfl, rfl, rfl, keepRegs hold (by annex_kept), rfl⟩

/-- The annex is marked as present. -/
theorem annexDone (linked : Linked p m) {s8 : Word} (hold : Regs (C.annexing vec src c s8) r) :
    CheckedArrives p ⟨programEntry + 1176, r, m⟩ fun t =>
      t.pc = programEntry + 914 ∧ Regs (C.marking vec src c) t.regs ∧ t.regs 14 = 1 ∧
      t.mem = m := by
  refine enterPiece .annex 104 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_walk code ex linked []
  exact ⟨_, .refl, by dsimp only; decide, keepRegs (headRegs hold) (by
    simp [ProgramCall.marking, ProgramCall.ground, ProgramCall.live, put_apply]),
    by simp [put_apply], rfl⟩

end BtcLean.Impl.ISA.RV64.CoreTaproot
