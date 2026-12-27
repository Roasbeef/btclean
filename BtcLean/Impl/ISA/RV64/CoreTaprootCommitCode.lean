import BtcLean.Impl.ISA.CoreTaprootImages
import BtcLean.Impl.ISA.RV64.CoreTaprootItemsCode

/-!
  # The commitment check in RV64 VerifyWitnessProgram

  Core inlines VerifyTaprootCommitment here. Six calls follow each other:
  the leaf hash, its copy into the execution data, the constructors of the
  internal and the output key, the merkle root and the check of the tweak.

  Checked claims:
  * Each call has the arguments of the reference in its registers.
  * The verdict leads to the test of the leaf version or to the error for a
    mismatch.
  * The leaf version 0xc0 leads to the tapscript, and every other version is
    valid unless the flags discourage it.
-/

namespace BtcLean.Impl.ISA.RV64.CoreTaproot

open BtcLean.Impl.Btcd.RiscV (Word Memory State DisjointRead readLE storeLE put put_apply)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreEval (Regs)
open CoreScriptHash (keepRegs joinRegs headRegs)
open CoreSpend hiding Linked
open CoreWitness
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {C : ProgramCall} {r : Nat → Word}
  {vec src control ctrl sptr : Word} {n c len : Nat}

/-- The registers while the commitment is checked: those that every path
keeps, the count, the witness, and the rows of the script and the control
block. -/
def _root_.BtcLean.Impl.ISA.RV64.CoreWitness.ProgramCall.committing (C : ProgramCall)
    (vec src : Word) (c : Nat) (script control : Word) : List (Nat × Word) :=
  C.live ++ [(8, C.flags), (18, C.err), (22, src), (19, word c), (9, vec), (24, script),
    (25, control)]

/-- Every callee keeps them. -/
theorem committingOwn {script : Word} : ∀ v ∈ C.committing vec src c script control,
    v.1 ∈ CoreSha.saved ∨ v = (2, C.sp) := by
  simp [ProgramCall.committing, ProgramCall.live, CoreSha.saved]

/-- The registers one by one. -/
theorem committingRegs {script : Word} (h : Regs (C.committing vec src c script control) r) :
    r 2 = C.sp ∧ r 8 = C.flags ∧ r 18 = C.err ∧ r 24 = script ∧ r 25 = control := by
  refine ⟨h (2, _) ?_, h (8, _) ?_, h (18, _) ?_, h (24, _) ?_, h (25, _) ?_⟩ <;>
    simp [ProgramCall.committing, ProgramCall.live]

/-- The registers of the marks lead to those of the commitment. -/
theorem committingOf {script : Word} {t : Nat → Word} (hold : Regs (C.marking vec src c) r)
    (r24 : t 24 = script) (r25 : t 25 = control)
    (keep : ∀ j ∈ [2, 3, 4, 21, 8, 18, 22, 19, 9], t j = r j) :
    Regs (C.committing vec src c script control) t := by
  intro v mem
  simp only [ProgramCall.committing, ProgramCall.live, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at mem
  have old (v : Nat × Word) (inside : v ∈ C.marking vec src c)
      (j : v.1 ∈ [2, 3, 4, 21, 8, 18, 22, 19, 9]) : t v.1 = v.2 := (keep _ j).trans (hold v inside)
  rcases mem with (rfl | rfl | rfl | rfl) | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact r24
    | exact r25
    | exact old _ (by simp [ProgramCall.marking, ProgramCall.ground, ProgramCall.live]) (by simp)

/-- The registers that a return needs, with the value in S7. -/
theorem committingLeaving {script value : Word} {t : Nat → Word}
    (hold : Regs (C.committing vec src c script control) r)
    (keep : ∀ j ∈ [2, 3, 4, 21], t j = r j) (result : t 23 = value) :
    Regs (C.leaving value) t := by
  intro v mem
  simp only [ProgramCall.leaving, ProgramCall.live, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at mem
  rcases mem with (rfl | rfl | rfl | rfl) | rfl
  all_goals first
    | exact result
    | exact (keep _ (by simp)).trans (hold _ (by simp [ProgramCall.committing, ProgramCall.live]))

/-- Show that a step keeps the registers of the commitment. -/
local macro "commit_kept" : tactic => `(tactic| simp [ProgramCall.committing,
  ProgramCall.marking, ProgramCall.ground, ProgramCall.live, put_apply])

/-- A range outside the frame of the function. -/
abbrev Far (sp a : Word) (n : Nat) : Prop :=
  DisjointRead (sp - BitVec.ofNat 64 67696) (67696 + 800) a n

/-- The arguments of ComputeTapleafHash. -/
theorem leafCall (linked : Linked p m) (room : Room p 67696 800 0 C.sp)
    (hold : Regs (C.marking vec src (n + 2)) r) (r25 : r 25 = control)
    (r15 : r 15 = word (24 * (n + 1))) (r13 : r 13 = ctrl)
    (read : Span p.readable (src + word (24 * n)) 16) (even : (src + word (24 * n)).toNat % 8 = 0)
    (away : Far C.sp (src + word (24 * n)) 16)
    (first : readLE m (src + word (24 * n)) 8 = sptr)
    (last : readLE m (src + word (24 * n) + 8#64) 8 = sptr + word len)
    (byte : Span p.readable ctrl 1) :
    CheckedArrives p ⟨programEntry + 1188, r, m⟩ fun t =>
      t.pc = coreRV64ComputeTapleafHashBase ∧ t.regs 1 = programEntry + 1228 ∧
      t.regs 10 = C.sp + 16#64 ∧ t.regs 11 = readLE m ctrl 1 &&& 254#64 ∧ t.regs 12 = sptr ∧
      t.regs 13 = word len ∧
      Regs (C.committing vec src (n + 2) (src + word (24 * n)) control) t.regs ∧
      t.regs 23 = C.sp + 553#64 ∧ t.regs 26 = C.program ∧ t.regs 27 = C.sp + 16#64 ∧
      Changes (spots C.sp [(88#64, 16)]) m t.mem := by
  obtain ⟨r2, -, -, -, -, r18, r22, r26⟩ := groundRegs (headRegs hold)
  have r23 : r 23 = C.sp + 553#64 := hold (23, _) (by simp [ProgramCall.marking])
  have v0 := first_access read even 8 (by decide) (by decide)
  have v8 := field_access read even 8#64 8 (by decide) (by decide)
  have g0 : Far C.sp (src + word (24 * n)) 8 := fun i lt => away i (by omega)
  have g8 := away.field 8 8 (by decide)
  have at0 : src + (word (24 * (n + 1)) + 18446744073709551592#64) = src + word (24 * n) := by
    rw [show 24 * (n + 1) = 24 * n + 24 by ring, ← X86.Counts.add, BitVec.add_assoc,
      show (word 24 + 18446744073709551592#64 : Word) = 0#64 by decide, BitVec.add_zero]
  have at8 : src + (word (24 * (n + 1)) + 18446744073709551600#64) =
      src + (word (24 * n) + 8#64) := by
    rw [show 24 * (n + 1) = 24 * n + 24 by ring, ← X86.Counts.add, BitVec.add_assoc,
      show (word 24 + 18446744073709551600#64 : Word) = 8#64 by decide]
  have access : DataAccess p.readable ctrl 1 := ⟨Nat.mod_one _, byte⟩
  rw [BitVec.add_assoc] at last v8
  rw [show src + word (24 * n) + BitVec.ofNat 64 8 = src + (word (24 * n) + 8#64)
    from BitVec.add_assoc ..] at g8
  refine enterPiece .commit 0 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_walk code ex room [r2, r13, r15, r22, at0, at8, first, last, X86.Counts.distance,
    X86.StackReads.foreign g0, X86.StackReads.foreign g8]
  exact ⟨_, .refl, by dsimp only; decide,
    by simp only [put_apply, Nat.reduceEqDiff, ↓reduceIte]; decide, rfl, rfl, rfl, rfl,
    committingOf hold (by simp [put_apply]) (by simp [put_apply, r25]) (by simp [put_apply]),
    by simp [put_apply, r23], by simp [put_apply, r26], by simp [put_apply], by rv_spots⟩

/-- The leaf hash goes into the execution data. -/
theorem leafCopy {script : Word} (linked : Linked p m)
    (hold : Regs (C.committing vec src c script control) r) (r23 : r 23 = C.sp + 553#64)
    (r27 : r 27 = C.sp + 16#64) :
    CheckedArrives p ⟨programEntry + 1228, r, m⟩ fun t =>
      t.pc = coreRV64MemcpyPLTBase ∧ t.regs 1 = programEntry + 1244 ∧
      t.regs 10 = C.sp + 553#64 ∧ t.regs 11 = C.sp + 16#64 ∧ t.regs 12 = 32 ∧
      Regs (C.committing vec src c script control) t.regs ∧ t.regs 23 = C.sp + 553#64 ∧
      (∀ j, j ∈ [20, 26] → t.regs j = r j) ∧ t.mem = m := by
  refine enterPiece .commit 40 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_walk code ex linked [r23, r27]
  exact ⟨_, .refl, by dsimp only; decide,
    by simp only [put_apply, Nat.reduceEqDiff, ↓reduceIte]; decide, rfl, rfl, rfl,
    keepRegs hold (by commit_kept), by simp [put_apply, r23], by simp [put_apply], rfl⟩

/-- The arguments of the constructor of the internal key. -/
theorem innerCall {script : Word} (linked : Linked p m) (room : Room p 67696 800 0 C.sp)
    (hold : Regs (C.committing vec src c script control) r) (r23 : r 23 = C.sp + 553#64)
    (r26 : r 26 = C.program)
    (read : Span p.readable control 16) (even : control.toNat % 8 = 0)
    (away : Far C.sp control 16)
    (first : readLE m control 8 = ctrl) (last : readLE m (control + 8#64) 8 = ctrl + word len)
    (long : 32 < len) (small : len ≤ 4000000)
    (program : Span p.readable C.program 16) (programEven : C.program.toNat % 8 = 0)
    (programAway : Far C.sp C.program 16)
    (data : readLE m C.program 8 = C.data)
    (dataEnd : readLE m (C.program + 8#64) 8 = C.data + word 32) :
    CheckedArrives p ⟨programEntry + 1244, r, m⟩ fun t =>
      t.pc = coreRV64XOnlyPubKeyCtorBase ∧ t.regs 1 = programEntry + 1298 ∧
      t.regs 10 = C.sp + 248#64 ∧ t.regs 11 = ctrl + 1#64 ∧ t.regs 12 = 32 ∧
      Regs (C.committing vec src c script control) t.regs ∧ t.regs 23 = C.sp + 553#64 ∧
      t.regs 26 = C.program ∧ t.regs 20 = C.sp + 248#64 ∧
      Changes (spots C.sp [(136#64, 16)]) m t.mem := by
  obtain ⟨r2, -, -, -, r25⟩ := committingRegs hold
  have v0 := first_access read even 8 (by decide) (by decide)
  have v8 := field_access read even 8#64 8 (by decide) (by decide)
  have g0 : Far C.sp control 8 := fun i lt => away i (by omega)
  have g8 := away.field 8 8 (by decide)
  have p0 := first_access program programEven 8 (by decide) (by decide)
  have p8 := field_access program programEven 8#64 8 (by decide) (by decide)
  have h0 : Far C.sp C.program 8 := fun i lt => programAway i (by omega)
  have h8 := programAway.field 8 8 (by decide)
  have near : decide ((word len).toNat ≤ 32) = false := by
    rw [X86.Counts.value (by omega)]
    exact decide_eq_false (by omega)
  have full : decide ((word 32).toNat ≤ 31) = false := by decide
  refine enterPiece .commit 56 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_walk code ex room [r2, r25, r26, first, last, data, dataEnd, X86.Counts.distance, near, full,
    Bool.false_eq_true, ↓reduceIte,
    X86.StackReads.foreign g0, X86.StackReads.foreign g8,
    X86.StackReads.foreign h0, X86.StackReads.foreign h8]
  exact ⟨_, .refl, by dsimp only; decide,
    by simp only [put_apply, Nat.reduceEqDiff, ↓reduceIte]; decide, rfl, rfl, rfl,
    keepRegs hold (by commit_kept), by simp [put_apply, r23], by simp [put_apply, r26],
    by simp [put_apply], by rv_spots⟩

/-- The arguments of the constructor of the output key. -/
theorem outerCall {script : Word} (linked : Linked p m) (room : Room p 67696 800 0 C.sp)
    (hold : Regs (C.committing vec src c script control) r) (r23 : r 23 = C.sp + 553#64)
    (r26 : r 26 = C.program) (r20 : r 20 = C.sp + 248#64)
    (program : Span p.readable C.program 16) (programEven : C.program.toNat % 8 = 0)
    (programAway : Far C.sp C.program 16)
    (data : readLE m C.program 8 = C.data)
    (dataEnd : readLE m (C.program + 8#64) 8 = C.data + word 32) :
    CheckedArrives p ⟨programEntry + 1298, r, m⟩ fun t =>
      t.pc = coreRV64XOnlyPubKeyCtorBase ∧ t.regs 1 = programEntry + 1322 ∧
      t.regs 10 = C.sp + 280#64 ∧ t.regs 11 = C.data ∧ t.regs 12 = 32 ∧
      Regs (C.committing vec src c script control) t.regs ∧ t.regs 23 = C.sp + 553#64 ∧
      t.regs 26 = C.sp + 280#64 ∧ t.regs 20 = C.sp + 248#64 ∧
      Changes (spots C.sp [(120#64, 16)]) m t.mem := by
  obtain ⟨r2, -, -, -, -⟩ := committingRegs hold
  have p0 := first_access program programEven 8 (by decide) (by decide)
  have p8 := field_access program programEven 8#64 8 (by decide) (by decide)
  have h0 : Far C.sp C.program 8 := fun i lt => programAway i (by omega)
  have h8 := programAway.field 8 8 (by decide)
  refine enterPiece .commit 110 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_walk code ex room [r2, r26, data, dataEnd, X86.Counts.distance,
    X86.StackReads.foreign h0, X86.StackReads.foreign h8]
  exact ⟨_, .refl, by dsimp only; decide,
    by simp only [put_apply, Nat.reduceEqDiff, ↓reduceIte]; decide, rfl, rfl, rfl,
    keepRegs hold (by commit_kept), by simp [put_apply, r23], by simp [put_apply],
    by simp [put_apply, r20], by rv_spots⟩

/-- The arguments of ComputeTaprootMerkleRoot. -/
theorem rootCall {script : Word} (linked : Linked p m) (room : Room p 67696 800 0 C.sp)
    (hold : Regs (C.committing vec src c script control) r) (r23 : r 23 = C.sp + 553#64)
    (r26 : r 26 = C.sp + 280#64) (r20 : r 20 = C.sp + 248#64)
    (read : Span p.readable control 16) (even : control.toNat % 8 = 0)
    (away : Far C.sp control 16)
    (first : readLE m control 8 = ctrl) (last : readLE m (control + 8#64) 8 = ctrl + word len) :
    CheckedArrives p ⟨programEntry + 1322, r, m⟩ fun t =>
      t.pc = coreRV64ComputeTaprootMerkleRootBase ∧ t.regs 1 = programEntry + 1348 ∧
      t.regs 10 = C.sp + 312#64 ∧ t.regs 11 = ctrl ∧ t.regs 12 = word len ∧
      t.regs 13 = C.sp + 553#64 ∧
      Regs (C.committing vec src c script control) t.regs ∧
      t.regs 26 = C.sp + 280#64 ∧ t.regs 20 = C.sp + 248#64 ∧ t.regs 27 = C.sp + 312#64 ∧
      Changes (spots C.sp [(104#64, 16)]) m t.mem := by
  obtain ⟨r2, -, -, -, r25⟩ := committingRegs hold
  have v0 := first_access read even 8 (by decide) (by decide)
  have v8 := field_access read even 8#64 8 (by decide) (by decide)
  have g0 : Far C.sp control 8 := fun i lt => away i (by omega)
  have g8 := away.field 8 8 (by decide)
  refine enterPiece .commit 134 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_walk code ex room [r2, r23, r25, first, last, X86.Counts.distance,
    X86.StackReads.foreign g0, X86.StackReads.foreign g8]
  exact ⟨_, .refl, by dsimp only; decide,
    by simp only [put_apply, Nat.reduceEqDiff, ↓reduceIte]; decide, rfl, rfl, rfl, rfl,
    keepRegs hold (by commit_kept), by simp [put_apply, r26], by simp [put_apply, r20],
    by simp [put_apply], by rv_spots⟩

/-- The arguments of CheckTapTweak. -/
theorem tweakCall {script : Word} (linked : Linked p m)
    (hold : Regs (C.committing vec src c script control) r)
    (r26 : r 26 = C.sp + 280#64) (r20 : r 20 = C.sp + 248#64) (r27 : r 27 = C.sp + 312#64)
    (read : Span p.readable control 8) (even : control.toNat % 8 = 0)
    (first : readLE m control 8 = ctrl) (byte : Span p.readable ctrl 1) :
    CheckedArrives p ⟨programEntry + 1348, r, m⟩ fun t =>
      t.pc = coreRV64XOnlyCheckTapTweakBase ∧ t.regs 1 = programEntry + 1368 ∧
      t.regs 10 = C.sp + 280#64 ∧ t.regs 11 = C.sp + 248#64 ∧ t.regs 12 = C.sp + 312#64 ∧
      t.regs 13 = readLE m ctrl 1 &&& 1#64 ∧
      Regs (C.committing vec src c script control) t.regs ∧ t.mem = m := by
  obtain ⟨-, -, -, -, r25⟩ := committingRegs hold
  have v0 := first_access read even 8 (by decide) (by decide)
  have access : DataAccess p.readable ctrl 1 := ⟨Nat.mod_one _, byte⟩
  refine enterPiece .commit 160 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_walk code ex linked [r20, r25, r26, r27, first]
  exact ⟨_, .refl, by dsimp only; decide,
    by simp only [put_apply, Nat.reduceEqDiff, ↓reduceIte]; decide, rfl, rfl, rfl, rfl,
    keepRegs hold (by commit_kept), rfl⟩

/-- The commitment is wrong. -/
theorem tweakBad {script : Word} (linked : Linked p m) (room : Room p 67696 800 0 C.sp)
    (hold : Regs (C.committing vec src c script control) r) (r10 : r 10 = 0)
    (field : readLE m (C.sp + 180#64) 4 = 0) (some : C.err ≠ 0)
    (own : DataAccess p.writable C.err 4) :
    CheckedArrives p ⟨programEntry + 1368, r, m⟩ fun t =>
      t.pc = programEntry + 262 ∧ Regs (C.leaving 0) t.regs ∧ t.regs 14 = 0 ∧
      t.mem = storeLE 4 m C.err 39 := by
  obtain ⟨r2, -, r18, -, -⟩ := committingRegs hold
  have none : (C.err == 0#64) = false := beq_false_of_ne some
  refine enterPiece .commit 180 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  have yes : (C.err != 0#64) = true := by simpa using some
  have zero : BitVec.signExtend 64 (BitVec.truncate 32 (0#64 : Word)) = 0#64 := by decide
  rv_steps 1 code ex room [r10, r2, r18, field, none]
  rv_steps 1 code ex room [r2, r18, field, yes, zero, ↓reduceIte]
  refine Program.enterPiece .copy 208 linked (by decide) fun code ex => ?_
  simp only [Program.Piece.image] at code ex
  rv_walk code ex linked [r18]
  exact ⟨_, .refl, by dsimp only; decide,
    committingLeaving hold (by simp [put_apply]) (by simp [put_apply]), by simp [put_apply], rfl⟩

/-- The commitment is right, and the leaf version chooses the rules. Version
0xc0 is a tapscript. Every other version is valid unless the flags
discourage it. -/
theorem leafChoice {script : Word} (linked : Linked p m) (room : Room p 67696 800 0 C.sp)
    (hold : Regs (C.committing vec src c script control) r) (r10 : r 10 = 1)
    (read : Span p.readable control 8) (even : control.toNat % 8 = 0)
    (first : readLE m control 8 = ctrl) (byte : Span p.readable ctrl 1)
    (byteAway : Far C.sp ctrl 1)
    (field : readLE m (C.sp + 180#64) 4 = 0) (some : C.err ≠ 0)
    (own : DataAccess p.writable C.err 4) :
    CheckedArrives p ⟨programEntry + 1368, r, m⟩ fun t =>
      if readLE m ctrl 1 &&& 254#64 = 192#64 then
        t.pc = programEntry + 1542 ∧ Regs (C.committing vec src c script control) t.regs ∧
          t.regs 23 = 1 ∧ t.mem = storeLE 1 m (C.sp + 552#64) 1
      else t.pc = programEntry + 262 ∧ t.regs 14 = 0 ∧
        if C.flags &&& 262144#64 = 0 then
          Regs (C.leaving 1) t.regs ∧ t.mem = storeLE 4 (storeLE 1 m (C.sp + 552#64) 1) C.err 0
        else Regs (C.leaving 0) t.regs ∧
          t.mem = storeLE 4 (storeLE 1 m (C.sp + 552#64) 1) C.err 34 := by
  obtain ⟨r2, r8, r18, -, r25⟩ := committingRegs hold
  have v0 := first_access read even 8 (by decide) (by decide)
  have access : DataAccess p.readable ctrl 1 := ⟨Nat.mod_one _, byte⟩
  have yes : (C.err != 0#64) = true := by simpa using some
  have none : (C.err == 0#64) = false := beq_false_of_ne some
  have zero : BitVec.signExtend 64 (BitVec.truncate 32 (0#64 : Word)) = 0#64 := by decide
  have one : ((1#64 : Word) != 0#64) = true := by decide
  refine enterPiece .commit 180 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex room [r10, one, ↓reduceIte]
  rv_steps 1 code ex room [r2, r25, first, X86.StackReads.foreign byteAway]
  rv_steps 1 code ex room [X86.StackReads.foreign byteAway]
  by_cases v : readLE m ctrl 1 &&& 254#64 = 192#64
  · simp only [v, beq_self_eq_true, ↓reduceIte]
    exact ⟨_, .refl, by dsimp only; decide, keepRegs hold (by commit_kept), by simp [put_apply],
      rfl⟩
  · have differ : (readLE m ctrl 1 &&& 254#64 == 192#64) = false := by simpa using v
    simp only [differ, v, Bool.false_eq_true, ↓reduceIte]
    have field' : readLE (storeLE 1 m (C.sp + 552#64) 1#64) (C.sp + 180#64) 4 = 0 :=
      ((storeLE_changes (n := 1)).read (.single
        (Btcd.RiscV.DisjointRead.atOffsets C.sp (by decide)))).trans field
    have bit : (C.flags >>> 18 &&& 1#64 == 0#64) = decide (C.flags &&& 262144#64 = 0#64) := by
      by_cases e : C.flags &&& 262144#64 = 0#64
      · have : C.flags >>> 18 &&& 1#64 = 0#64 := by bv_decide
        simp [this, e]
      · have : C.flags >>> 18 &&& 1#64 ≠ 0#64 := by bv_decide
        simp [this, e]
    rv_steps 1 code ex room [r2, r8, field', zero, bit]
    by_cases flag : C.flags &&& 262144#64 = 0#64
    · simp only [flag, decide_true, ↓reduceIte]
      have stored : Linked p (storeLE 1 m (C.sp + 552#64) 1#64) :=
        linked.changes storeLE_changes fun q mem => by
          obtain rfl := List.mem_singleton.mp mem
          exact room.own 552#64 1 (by decide)
      refine enterPiece .key 48 stored (by decide) fun code ex => ?_
      simp only [Piece.image] at code ex
      rv_walk code ex room [r18, none, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, .refl, by dsimp only; decide, by simp [put_apply],
        committingLeaving hold (by simp [put_apply]) (by simp [put_apply]), rfl⟩
    · simp only [flag, decide_false, Bool.false_eq_true, ↓reduceIte]
      rv_walk code ex room [r18, none, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, .refl, by dsimp only; decide, by simp [put_apply],
        committingLeaving hold (by simp [put_apply]) (by simp [put_apply]), rfl⟩

end BtcLean.Impl.ISA.RV64.CoreTaproot
