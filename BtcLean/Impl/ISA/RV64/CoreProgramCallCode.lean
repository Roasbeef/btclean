import BtcLean.Impl.ISA.RV64.CoreProgramLeaveCode

/-!
  # The RV64 calls of ExecuteWitnessScript in VerifyWitnessProgram

  A key hash runs its script with both witness items. A script hash runs the
  last item with the others. Both calls have the same local script object.

  Checked claims:
  * Both calls pass the expected arguments.
  * The result waits in S7 when the exit starts.
  * A script with another hash is an error.
-/

namespace BtcLean.Impl.ISA.RV64.CoreWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put put_apply)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreEval (Regs)
open CoreScriptHash (keepRegs joinRegs headRegs)
open CoreSpend hiding Linked
open Program
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {C : ProgramCall} {r : Nat → Word}
  {src value back : Word} {n cap l : Nat} {u : State}

/-- The arguments of ExecuteWitnessScript for the first `n` items at `src`,
the local script and the signature version `version`. -/
structure ExecuteArgs (C : ProgramCall) (src : Word) (n : Nat) (back version : Word)
    (u : State) : Prop where
  /-- The program counter. -/
  pc : u.pc = executeEntry
  /-- The return address. -/
  link : u.regs 1 = back
  /-- The start of the items. -/
  items : u.regs 10 = src
  /-- Their number. -/
  count : u.regs 11 = word n
  /-- The local script. -/
  script : u.regs 12 = C.sp + 152#64
  /-- The flags. -/
  flags : u.regs 13 = C.flags
  /-- The signature version. -/
  version : u.regs 14 = version
  /-- The checker. -/
  checker : u.regs 15 = C.checker
  /-- The execution data. -/
  exec : u.regs 16 = C.sp + 552#64
  /-- The status pointer. -/
  err : u.regs 17 = C.err

/-- The script of a key hash runs with two items. -/
theorem keyCall (linked : Linked p m) (room : Room p 67696 800 0 C.sp)
    (hold : Regs (C.making src) r) (checker : readLE m (C.sp + 8#64) 8 = C.checker) :
    CheckedArrives p ⟨programEntry + 816, r, m⟩ fun t =>
      ExecuteArgs C src 2 (programEntry + 838) 1 t ∧ Regs (C.ground src) t.regs ∧ t.mem = m := by
  obtain ⟨r2, -, -, -, r8, r18, r22, -⟩ := groundRegs (headRegs hold)
  have r19 := makingRegs hold
  refine enterPiece .key 162 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_walk code ex room [r2, r8, r18, r19, r22, checker]
  exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    keepRegs (headRegs hold) (by vwp_kept), rfl⟩

/-- The last item is the script, and the others are its stack. -/
theorem scriptCall (linked : Linked p m) (room : Room p 67696 800 0 C.sp)
    (hold : Regs (C.main src (n + 1)) r) (checker : readLE m (C.sp + 8#64) 8 = C.checker) :
    CheckedArrives p ⟨programEntry + 844, r, m⟩ fun t =>
      ExecuteArgs C src n (programEntry + 868) 1 t ∧ Regs (C.ground src) t.regs ∧ t.mem = m := by
  obtain ⟨r2, -, -, -, r8, r18, r22, -⟩ := groundRegs (headRegs hold)
  have r19 := (mainSizes hold).1
  have less : word (n + 1) + 18446744073709551615#64 = word n := by
    rw [← X86.Counts.add n 1, BitVec.add_assoc]
    exact BitVec.add_zero _
  refine enterPiece .key 190 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_walk code ex room [r2, r8, r18, r19, r22, checker, less]
  exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    keepRegs (headRegs hold) (by vwp_kept), rfl⟩

/-- The registers at the release of the script. -/
theorem leavingOf (hold : Regs C.live r) (same : ∀ j ∈ [2, 3, 4, 21], u.regs j = r j)
    (result : u.regs 23 = value) : Regs (C.leaving value) u.regs := by
  simp only [Regs, ProgramCall.live, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true] at hold
  obtain ⟨r2, r3, r4, r21⟩ := hold
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true] at same
  obtain ⟨s2, s3, s4, s21⟩ := same
  simp [Regs, ProgramCall.leaving, ProgramCall.live, s2, s3, s4, s21, r2, r3, r4, r21, result]

/-- After a call the result moves to S7 and the size field is read. -/
theorem programResume (linked : Linked p m) (room : Room p 67696 800 0 C.sp)
    (hold : Regs C.live r) (field : readLE m (C.sp + 180#64) 4 = word l)
    (small : l < 2 ^ 31) :
    CheckedArrives p ⟨programEntry + 838, r, m⟩ fun t =>
      t.pc = programEntry + 262 ∧ Regs (C.leaving (r 10)) t.regs ∧ t.regs 14 = word l ∧
      t.mem = m := by
  have r2 : r 2 = C.sp := hold (2, _) (by simp [ProgramCall.live])
  refine enterPiece .key 184 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_walk code ex room [r2, field, X86.Counts.signed small]
  exact ⟨_, .refl, by dsimp only; decide, leavingOf hold (by simp [put_apply]) rfl, rfl, rfl⟩

/-- The call for a script hash returns to a jump. -/
theorem programBack (linked : Linked p m) :
    CheckedArrives p ⟨programEntry + 868, r, m⟩ fun t =>
      t.pc = programEntry + 838 ∧ t.regs = r ∧ t.mem = m := by
  refine enterPiece .key 214 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex linked []
  exact ⟨_, .refl, by dsimp only; decide, rfl, rfl⟩

/-- The comparison with the program decides between the call and an error. -/
theorem digestTest (linked : Linked p m) (room : Room p 67696 800 0 C.sp)
    (hold : Regs (C.main src n) r) (some : C.err ≠ 0) (own : DataAccess p.writable C.err 4)
    (field : readLE m (C.sp + 180#64) 4 = word l) (small : l < 2 ^ 31) :
    CheckedArrives p ⟨programEntry + 616, r, m⟩ fun t =>
      if r 10 = 0 then t.pc = programEntry + 844 ∧ Regs (C.main src n) t.regs ∧ t.mem = m
      else t.pc = programEntry + 262 ∧ Regs (C.leaving 0) t.regs ∧ t.regs 14 = word l ∧
        t.mem = storeLE 4 m C.err 39#64 := by
  obtain ⟨r2, r3, r4, r21, -, r18, -⟩ := groundRegs (headRegs hold)
  have present : (C.err == 0#64) = false := by simpa using some
  refine enterPiece .copy 198 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex room []
  by_cases same : r 10 = 0
  · simp only [same, beq_self_eq_true, ↓reduceIte]
    exact ⟨_, .refl, by dsimp only; decide, hold, rfl⟩
  · simp only [same, beq_iff_eq, ↓reduceIte]
    rv_steps 1 code ex room [r2, r18, field, X86.Counts.signed small, present,
      Bool.false_eq_true, ↓reduceIte]
    rv_steps 2 code ex linked [r18]
    exact ⟨_, .refl, by dsimp only; decide, by simp [Regs, ProgramCall.leaving,
      ProgramCall.live, put_apply, r2, r3, r4, r21], rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.CoreWitness
