import BtcLean.Impl.ISA.RV64.CoreProgramEnterCode
import BtcLean.Impl.ISA.RV64.CoreTaprootPieces

/-!
  # The Taproot tests of RV64 VerifyWitnessProgram

  The prologue is the one of version 0. It also keeps the witness vector in
  S1 and the argument for P2SH in S9, which the Taproot rules need.

  Checked claims:
  * The prologue saves the witness vector and the argument for P2SH.
  * For version 1, a program of 32 bytes outside P2SH leads to the Taproot
    rules with the TAPROOT flag and to the exit with success without it.
-/

namespace BtcLean.Impl.ISA.RV64.CoreTaproot

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put put_apply)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreEval (Regs thirdAt third)
open CoreScriptHash (keepRegs joinRegs headRegs)
open CoreSpend hiding Linked
open CoreWitness
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {C : ProgramCall} {r : Nat → Word}
  {vec src ptr : Word} {n : Nat}

/-- The registers during the prologue of version 1: those of version 0, the
witness vector in S1, the place of the leaf hash in S7 and the argument for P2SH
in S9. -/
def _root_.BtcLean.Impl.ISA.RV64.CoreWitness.ProgramCall.tapOpening (C : ProgramCall)
    (vec src : Word) (n : Nat) : List (Nat × Word) :=
  C.opening src n 1 0 ++ [(9, vec), (23, C.sp + 553#64)]

/-- The registers of the Taproot rules: those of the body, the witness vector
in S1 and the places of the leaf hash and of the annex hash in S7 and S11. -/
def _root_.BtcLean.Impl.ISA.RV64.CoreWitness.ProgramCall.tap (C : ProgramCall)
    (vec src : Word) (n : Nat) : List (Nat × Word) :=
  C.main src n ++ [(9, vec), (23, C.sp + 553#64), (27, C.sp + 594#64)]

/-- Every callee keeps the registers of the prologue. -/
theorem tapOpeningOwn : ∀ v ∈ C.tapOpening vec src n, v.1 ∈ CoreSha.saved ∨ v = (2, C.sp) := by
  simp [ProgramCall.tapOpening, ProgramCall.opening, ProgramCall.main, ProgramCall.ground,
    ProgramCall.live, CoreSha.saved]

/-- Every callee keeps the registers of the Taproot rules. -/
theorem tapOwn : ∀ v ∈ C.tap vec src n, v.1 ∈ CoreSha.saved ∨ v = (2, C.sp) := by
  simp [ProgramCall.tap, ProgramCall.main, ProgramCall.ground, ProgramCall.live, CoreSha.saved]

/-- The registers of the version 0 prologue are among them. -/
theorem tapOpeningRegs (h : Regs (C.tapOpening vec src n) r) : Regs (C.opening src n 1 0) r :=
  fun v mem => h v (List.mem_append_left _ mem)

/-- The prologue of version 1. -/
theorem tapEnter (linked : Linked p m) (room : Room p 67696 800 0 C.sp)
    (top : r 2 = C.sp + 800#64) (kept : ∀ j ∈ CoreSha.saved, r j = C.g j) (link : r 1 = C.back)
    (seen : GuardSeen p m (C.sp - BitVec.ofNat 64 67696) (67696 + 800) C.cell C.guard)
    (r10 : r 10 = vec) (r11 : r 11 = 1) (r12 : r 12 = C.program) (r13 : r 13 = C.flags)
    (r14 : r 14 = C.checker) (r15 : r 15 = C.err) (r16 : r 16 = 0)
    (read : Span p.readable vec 16) (even : vec.toNat % 8 = 0)
    (away : Btcd.RiscV.DisjointRead (C.sp - BitVec.ofNat 64 67696) (67696 + 800) vec 16)
    (first : readLE m vec 8 = src) (last : readLE m (vec + 8#64) 8 = src + word (24 * n))
    (few : n ≤ 2048) (ratio : readLE m thirdAt 8 = third)
    (ratioRead : DataAccess p.readable thirdAt 8)
    (ratioGap : Btcd.RiscV.DisjointRead (C.sp - BitVec.ofNat 64 67696) (67696 + 800) thirdAt 8) :
    CheckedArrives p ⟨programEntry, r, m⟩ fun t =>
      t.pc = coreRV64MemsetPLTBase ∧ t.regs 1 = programEntry + 152 ∧
      t.regs 10 = C.sp + 553#64 ∧ t.regs 11 = 0 ∧ t.regs 12 = 32 ∧
      Regs (C.tapOpening vec src n) t.regs ∧
      Changes (spots C.sp prologueSlots) m t.mem ∧
      Cells t.mem C.sp ((552#64, 1, 0) :: (176#64, 8, 0) :: C.cells) := by
  rw [saved_all] at kept
  obtain ⟨k3, k4, k8, k9, k18, k19, k20, k21, k22, k23, k24, k25, k26, k27⟩ := kept
  have s1 := seen.slotRead
  have s2 := seen.read
  have v0 := first_access read even 8 (by decide) (by decide)
  have v8 := field_access read even 8#64 8 (by decide) (by decide)
  have g0 : Btcd.RiscV.DisjointRead (C.sp - BitVec.ofNat 64 67696) (67696 + 800) vec 8 :=
    fun i lt => away i (by omega)
  have g8 := away.field 8 8 (by decide)
  have count : (word (24 * n)).sshiftRight 3 * third = word n := by
    have := Eval.count 0 (n := n) (by omega)
    simpa using this
  refine Program.enterPiece .start 0 linked (by decide) fun code ex => ?_
  simp only [Program.Piece.image] at code ex
  rv_walk code ex room [top, programGuard, programThird, r10, r11, r12, r13, r14, r15, r16,
    first, last, ratio, seen.slot, seen.value, X86.Counts.distance, count,
    X86.StackReads.foreign seen.slotGap, X86.StackReads.foreign seen.gap,
    X86.StackReads.foreign g0, X86.StackReads.foreign g8, X86.StackReads.foreign ratioGap]
  refine ⟨_, .refl, ?_, rfl, rfl, rfl, rfl, ?_, by rv_spots, ?_⟩
  · dsimp only; decide
  · simp [Regs, ProgramCall.tapOpening, ProgramCall.opening, ProgramCall.main,
      ProgramCall.ground, ProgramCall.live, put_apply, k3, k4]
  · simp only [Cells, ProgramCall.cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
      implies_true, and_true]
    rv_norm [k8, k9, k18, k19, k20, k21, k22, k23, k24, k25, k26, k27, link, and_self]
    decide

/-- The last part of the execution data is cleared. -/
theorem tapAgain (linked : Linked p m) (room : Room p 67696 800 0 C.sp)
    (hold : Regs (C.tapOpening vec src n) r) :
    CheckedArrives p ⟨programEntry + 152, r, m⟩ fun t =>
      t.pc = coreRV64MemsetPLTBase ∧ t.regs 1 = programEntry + 176 ∧
      t.regs 10 = C.sp + 594#64 ∧ t.regs 11 = 0 ∧ t.regs 12 = 32 ∧
      Regs (C.tapOpening vec src n) t.regs ∧ Changes (spots C.sp middleSlots) m t.mem ∧
      readLE t.mem (C.sp + 585#64) 1 = 0 ∧ readLE t.mem (C.sp + 592#64) 1 = 0 := by
  have r2 := (groundRegs (headRegs (headRegs (tapOpeningRegs hold)))).1
  have r27 : r 27 = C.sp + 594#64 := hold (27, _) (by simp [ProgramCall.tapOpening,
    ProgramCall.opening])
  refine Program.enterPiece .start 152 linked (by decide) fun code ex => ?_
  simp only [Program.Piece.image] at code ex
  rv_walk code ex room [r2, r27]
  refine ⟨_, .refl, by dsimp only; decide, rfl, rfl, rfl, rfl, ?_, by rv_spots,
    by rv_norm [BitVec.add_zero]; decide, by rv_norm [BitVec.add_zero]; decide⟩
  exact keepRegs hold (by simp [ProgramCall.tapOpening, ProgramCall.opening, ProgramCall.main,
    ProgramCall.ground, ProgramCall.live, put_apply])

/-- For version 1 with a program of 32 bytes outside P2SH the TAPROOT flag
selects the next block. -/
theorem tapKind (linked : Linked p m) (room : Room p 67696 800 0 C.sp)
    (hold : Regs (C.tapOpening vec src n) r) (read : Span p.readable C.program 16)
    (even : C.program.toNat % 8 = 0)
    (first : readLE m C.program 8 = C.data)
    (last : readLE m (C.program + 8#64) 8 = C.data + word C.hash.length)
    (away : Btcd.RiscV.DisjointRead (C.sp - BitVec.ofNat 64 67696) (67696 + 800) C.program 16)
    (size : C.hash.length = 32) :
    CheckedArrives p ⟨programEntry + 176, r, m⟩ fun t =>
      t.pc = programEntry + (if C.flags &&& 131072#64 = 0 then 402 else 870) ∧
      Regs (C.tap vec src n) t.regs ∧ Changes (spots C.sp lastSlots) m t.mem ∧
      readLE t.mem (C.sp + 626#64) 1 = 0 ∧ readLE t.mem (C.sp + 672#64) 1 = 0 := by
  obtain ⟨r2, -, -, -, -, -, -, r26⟩ := groundRegs (headRegs (headRegs (tapOpeningRegs hold)))
  have r24 : r 24 = 1 := hold (24, _) (by simp [ProgramCall.tapOpening, ProgramCall.opening])
  have r25 : r 25 = 0 := hold (25, _) (by simp [ProgramCall.tapOpening, ProgramCall.opening])
  have r8 : r 8 = C.flags := (groundRegs (headRegs (headRegs (tapOpeningRegs hold)))).2.2.2.2.1
  have v0 := first_access read even 8 (by decide) (by decide)
  have v8 := field_access read even 8#64 8 (by decide) (by decide)
  have g0 : Btcd.RiscV.DisjointRead (C.sp - BitVec.ofNat 64 67696) (67696 + 800) C.program 8 :=
    fun i lt => away i (by omega)
  have g8 := away.field 8 8 (by decide)
  have one : (1#64 != 0#64) = true := rfl
  have same : (1#64 == 1#64) = true := rfl
  refine enterPiece .route 0 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_walk code ex room [r2, r24, one, same, r25, r26, r8, first, last, size,
    X86.Counts.distance, X86.StackReads.foreign g0, X86.StackReads.foreign g8]
  have keep : Changes (spots C.sp lastSlots) m
      (storeLE 1 (storeLE 1 m (C.sp + 626#64) 0#64) (C.sp + 672#64) 0#64) := by
    simp only [lastSlots]
    repeat first
      | with_reducible exact Changes.refl
      | with_reducible refine X86.StackReads.spot ?_ _ (by decide)
  have regs : ∀ w, Regs (C.tap vec src n) (put (put (put (put (put (put (put r 14 32#64) 15 1#64)
      15 (C.data + word 32)) 13 C.data) 15 (word 32)) 15 (C.flags >>> 17)) 15 w) :=
    fun w => keepRegs (joinRegs (headRegs (tapOpeningRegs hold)) ?_) (by
      simp [ProgramCall.tap, ProgramCall.main, ProgramCall.ground, ProgramCall.live, put_apply])
  · refine ⟨_, .refl, ?_, regs _, keep, by rv_norm [BitVec.add_zero]; decide,
      by rv_norm [BitVec.add_zero]; decide⟩
    by_cases off : C.flags &&& 131072#64 = 0#64
    · have bit : (C.flags >>> 17 &&& 1#64 != 0#64) = false := by
        simp only [bne_eq_false_iff_eq]
        bv_decide
      simp only [bit, off, Bool.false_eq_true, ↓reduceIte]
      decide
    · have bit : (C.flags >>> 17 &&& 1#64 != 0#64) = true := by
        simp only [bne_iff_ne, ne_eq]
        bv_decide
      simp only [bit, off, ↓reduceIte]
      decide
  · intro v mem
    refine hold v ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl <;> simp [ProgramCall.tapOpening, ProgramCall.opening]

/-- Without the TAPROOT flag the status is cleared and the result is true. -/
theorem tapOff (linked : Linked p m) (hold : Regs (C.tap vec src n) r)
    (some : C.err ≠ 0) (own : DataAccess p.writable C.err 4) :
    CheckedArrives p ⟨programEntry + 402, r, m⟩ fun t =>
      t.pc = programEntry + 278 ∧ Regs (C.leaving 1) t.regs ∧
      t.mem = storeLE 4 m C.err 0#64 := by
  obtain ⟨r2, r3, r4, r21, -, r18, -⟩ := groundRegs (headRegs (headRegs hold))
  have present : (C.err == 0#64) = false := by simpa using some
  refine enterPiece .route 226 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex linked [r18, present, Bool.false_eq_true, ↓reduceIte]
  rv_steps 2 code ex linked [r18]
  exact ⟨_, .refl, by dsimp only; decide, by
    simp [Regs, ProgramCall.leaving, ProgramCall.live, put_apply, r2, r3, r4, r21], rfl⟩

end BtcLean.Impl.ISA.RV64.CoreTaproot
