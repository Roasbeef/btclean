import BtcLean.Impl.ISA.HeapPoke
import BtcLean.Impl.ISA.RV64.CoreCounts
import BtcLean.Impl.ISA.RV64.CoreEvalWord
import BtcLean.Impl.ISA.RV64.CoreExecuteEnterCode
import BtcLean.Impl.ISA.RV64.CoreProgramCall
import BtcLean.Impl.ISA.RV64.CoreShaService

/-!
  # The prologue of RV64 VerifyWitnessProgram

  The function saves its arguments, counts the witness items, clears the
  local script and then the execution data. For version 0 the size of the
  program selects the next block.

  Checked claims:
  * Every part has the expected registers and stores.
-/

namespace BtcLean.Impl.ISA.RV64.CoreWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put put_apply)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreEval (Regs thirdAt third)
open CoreScriptHash (keepRegs joinRegs headRegs)
open CoreSpend hiding Linked
open Program
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {C : ProgramCall} {r : Nat → Word}
  {vec src version nested ptr : Word} {n : Nat}

/-- The table entry of the stack guard, relative to the function. -/
theorem programGuard : Piece.start.base + 7041614#64 = guardSlot := by decide

/-- The constant for the count of the items, relative to the function. -/
theorem programThird : Piece.start.base + 2780286#64 = thirdAt := by decide

/-- The slots that the prologue writes. -/
def prologueSlots : List (Word × Nat) :=
  [(8#64, 8), (152#64, 32), (552#64, 1), (680#64, 8), (696#64, 104)]

/-- The registers during the prologue. S8 has the version and S9 the argument
for P2SH. -/
def ProgramCall.opening (C : ProgramCall) (src : Word) (n : Nat) (version nested : Word) :
    List (Nat × Word) :=
  C.main src n ++ [(24, version), (25, nested), (27, C.sp + 594#64)]

/-- The arguments and registers are saved, the items are counted and the
script is empty. -/
theorem programEnter (linked : Linked p m) (room : Room p 67696 800 0 C.sp)
    (top : r 2 = C.sp + 800#64) (kept : ∀ j ∈ CoreSha.saved, r j = C.g j) (link : r 1 = C.back)
    (seen : GuardSeen p m (C.sp - BitVec.ofNat 64 67696) (67696 + 800) C.cell C.guard)
    (r10 : r 10 = vec) (r11 : r 11 = version) (r12 : r 12 = C.program) (r13 : r 13 = C.flags)
    (r14 : r 14 = C.checker) (r15 : r 15 = C.err) (r16 : r 16 = nested)
    (read : Span p.readable vec 16) (even : vec.toNat % 8 = 0)
    (away : Btcd.RiscV.DisjointRead (C.sp - BitVec.ofNat 64 67696) (67696 + 800) vec 16)
    (first : readLE m vec 8 = src) (last : readLE m (vec + 8#64) 8 = src + word (24 * n))
    (few : n ≤ 4000000) (ratio : readLE m thirdAt 8 = third)
    (ratioRead : DataAccess p.readable thirdAt 8)
    (ratioGap : Btcd.RiscV.DisjointRead (C.sp - BitVec.ofNat 64 67696) (67696 + 800) thirdAt 8) :
    CheckedArrives p ⟨programEntry, r, m⟩ fun t =>
      t.pc = coreRV64MemsetPLTBase ∧ t.regs 1 = programEntry + 152 ∧
      t.regs 10 = C.sp + 553#64 ∧ t.regs 11 = 0 ∧ t.regs 12 = 32 ∧
      Regs (C.opening src n version nested) t.regs ∧
      Changes (spots C.sp prologueSlots) m t.mem ∧
      Cells t.mem C.sp ((176#64, 8, 0) :: C.cells) := by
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
  refine enterPiece .start 0 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_walk code ex room [top, programGuard, programThird, r10, r11, r12, r13, r14, r15, r16,
    first, last, ratio, seen.slot, seen.value, X86.Counts.distance, count,
    X86.StackReads.foreign seen.slotGap, X86.StackReads.foreign seen.gap,
    X86.StackReads.foreign g0, X86.StackReads.foreign g8, X86.StackReads.foreign ratioGap]
  refine ⟨_, .refl, ?_, rfl, rfl, rfl, rfl, ?_, by rv_spots, ?_⟩
  · dsimp only; decide
  · simp [Regs, ProgramCall.opening, ProgramCall.main, ProgramCall.ground, ProgramCall.live,
      put_apply, k3, k4]
  · simp only [Cells, ProgramCall.cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
      implies_true, and_true]
    rv_norm [k8, k9, k18, k19, k20, k21, k22, k23, k24, k25, k26, k27, link, and_self]

/-- The slots that the code between the two calls of memset writes. -/
def middleSlots : List (Word × Nat) := [(585#64, 1), (592#64, 1)]

/-- The last part of the execution data is cleared. -/
theorem programAgain (linked : Linked p m) (room : Room p 67696 800 0 C.sp)
    (hold : Regs (C.opening src n version nested) r) :
    CheckedArrives p ⟨programEntry + 152, r, m⟩ fun t =>
      t.pc = coreRV64MemsetPLTBase ∧ t.regs 1 = programEntry + 176 ∧
      t.regs 10 = C.sp + 594#64 ∧ t.regs 11 = 0 ∧ t.regs 12 = 32 ∧
      Regs (C.opening src n version nested) t.regs ∧ Changes (spots C.sp middleSlots) m t.mem := by
  have r2 := (groundRegs (headRegs (headRegs hold))).1
  have r27 : r 27 = C.sp + 594#64 := hold (27, _) (by simp [ProgramCall.opening])
  refine enterPiece .start 152 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_walk code ex room [r2, r27]
  refine ⟨_, .refl, by dsimp only; decide, rfl, rfl, rfl, rfl, ?_, by rv_spots⟩
  exact keepRegs hold (by simp [ProgramCall.opening, ProgramCall.main, ProgramCall.ground,
    ProgramCall.live, put_apply])

/-- The slots that the test of the version writes. -/
def lastSlots : List (Word × Nat) := [(626#64, 1), (672#64, 1)]

/-- A version above 0 jumps over the rules for version 0. -/
theorem programSkip (linked : Linked p m) (room : Room p 67696 800 0 C.sp)
    (hold : Regs (C.opening src n version nested) r) (some : version ≠ 0) :
    CheckedArrives p ⟨programEntry + 176, r, m⟩ fun t =>
      t.pc = programEntry + 228 ∧ Regs (C.opening src n version nested) t.regs ∧
      t.regs 14 = 32 ∧ Changes (spots C.sp lastSlots) m t.mem := by
  have r2 := (groundRegs (headRegs (headRegs hold))).1
  have r24 : r 24 = version := hold (24, _) (by simp [ProgramCall.opening])
  have test : (version == 0#64) = false := beq_false_of_ne some
  refine enterPiece .start 176 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 3 code ex room [r2, r24, test, bne, Bool.not_false, ↓reduceIte]
  exact ⟨_, .refl, by dsimp only; decide, keepRegs hold (by simp [ProgramCall.opening,
    ProgramCall.main, ProgramCall.ground, ProgramCall.live, put_apply]), rfl, by rv_spots⟩

/-- The size of the program selects the kind of spend. -/
theorem programKind (linked : Linked p m) (room : Room p 67696 800 0 C.sp)
    (hold : Regs (C.opening src n 0 nested) r) (read : Span p.readable C.program 16)
    (even : C.program.toNat % 8 = 0)
    (first : readLE m C.program 8 = C.data)
    (last : readLE m (C.program + 8#64) 8 = C.data + word C.hash.length)
    (away : Btcd.RiscV.DisjointRead (C.sp - BitVec.ofNat 64 67696) (67696 + 800) C.program 16)
    (small : C.hash.length < 2 ^ 32) :
    CheckedArrives p ⟨programEntry + 176, r, m⟩ fun t =>
      t.pc = programEntry + (if C.hash.length = 32 then 354 else if C.hash.length = 20 then 654
        else 212) ∧ Regs (C.main src n) t.regs ∧
      Changes (spots C.sp lastSlots) m t.mem := by
  obtain ⟨r2, -, -, -, -, -, -, r26⟩ := groundRegs (headRegs (headRegs hold))
  have r24 : r 24 = 0 := hold (24, _) (by simp [ProgramCall.opening])
  have v0 := first_access read even 8 (by decide) (by decide)
  have v8 := field_access read even 8#64 8 (by decide) (by decide)
  have g0 : Btcd.RiscV.DisjointRead (C.sp - BitVec.ofNat 64 67696) (67696 + 800) C.program 8 :=
    fun i lt => away i (by omega)
  have g8 := away.field 8 8 (by decide)
  have t32 : (word C.hash.length == 32#64) = decide (C.hash.length = 32) :=
    X86.Counts.same (by omega) (by decide)
  have t20 : (word C.hash.length == 20#64) = decide (C.hash.length = 20) :=
    X86.Counts.same (by omega) (by decide)
  refine enterPiece .start 176 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 4 code ex room [r2, r24, r26, first, last, X86.Counts.distance, t32,
    X86.StackReads.foreign g0, X86.StackReads.foreign g8]
  have base := headRegs hold
  by_cases h32 : C.hash.length = 32
  · simp only [h32, decide_true, ↓reduceIte]
    exact ⟨_, .refl, by dsimp only; decide, keepRegs base (by vwp_kept), by rv_spots⟩
  simp only [h32, decide_false, Bool.false_eq_true, ↓reduceIte]
  rv_steps 1 code ex room [t20]
  by_cases h20 : C.hash.length = 20
  · simp only [h20, decide_true, ↓reduceIte]
    exact ⟨_, .refl, by dsimp only; decide, keepRegs base (by vwp_kept), by rv_spots⟩
  simp only [h20, decide_false, Bool.false_eq_true, ↓reduceIte]
  exact ⟨_, .refl, by dsimp only; decide, keepRegs base (by vwp_kept), by rv_spots⟩

end BtcLean.Impl.ISA.RV64.CoreWitness
