import BtcLean.Impl.ISA.HeapPoke
import BtcLean.Impl.ISA.RV64.CoreGuard
import BtcLean.Impl.ISA.RV64.CoreScriptHashFixed
import BtcLean.Impl.ISA.RV64.CoreScriptHashPieces
import BtcLean.Impl.ISA.RV64.CoreScriptHashSite
import BtcLean.Impl.ISA.RV64.CoreShaService

/-!
  # The prologue of RV64 VerifyScript

  The prologue saves the arguments, checks the guard of the empty witness,
  sets the status to "unknown error" and prepares the first EvalScript call.

  Checked claims:
  * Every argument is in its register, both stacks are empty and the
    arguments of the first call are in place.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put_apply)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreEval (Linked Regs evalEntry)
open CoreSpend hiding Linked
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {R : VerifyCall} {r : Nat → Word}

/-- The table entry of the stack guard, relative to the function. -/
theorem verifyGuard : Piece.start.base + 7039750#64 = guardSlot := by decide

/-- The registers and arguments are saved, and the guard is asked for. -/
theorem enterSave (linked : Linked p m) (room : Room p 68496 720 0 R.sp)
    (top : r 2 = R.sp + 720#64) (kept : ∀ j ∈ CoreSha.saved, r j = R.g j) (link : r 1 = R.back)
    (seen : GuardSeen p m (R.sp - BitVec.ofNat 64 68496) (68496 + 720) R.cell R.guard)
    (r10 : r 10 = R.sig) (r11 : r 11 = R.lock) (r12 : r 12 = R.witness) (r13 : r 13 = R.flags)
    (r14 : r 14 = R.checker) (r15 : r 15 = R.err) :
    CheckedArrives p ⟨verifyEntry, r, m⟩ fun t =>
      Changes (spots R.sp [(600#64, 120)]) m t.mem ∧ Regs (R.early) t.regs ∧
      Cells t.mem R.sp R.cells ∧ t.pc = coreRV64GuardAcquireBase ∧
      t.regs 1 = verifyEntry + 102 ∧ t.regs 10 = coreRV64WitnessGuard := by
  rw [saved_all] at kept
  obtain ⟨k3, k4, k8, k9, k18, k19, k20, k21, k22, k23, k24, k25, k26, k27⟩ := kept
  have s1 := seen.slotRead
  have s2 := seen.read
  refine enterPiece .start 0 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 15 code ex room [top, verifyGuard, r10, r11, r12, r13, r14, r15, seen.slot, seen.value,
    X86.StackReads.foreign seen.slotGap, X86.StackReads.foreign seen.gap]
  refine ⟨_, .refl, by rv_spots, by
      simp [Regs, VerifyCall.early, VerifyCall.held, VerifyCall.live, put_apply, k3, k4], ?_,
    by dsimp only; decide, rfl, by change Piece.start.base + 7090918#64 = _; decide⟩
  simp only [Cells, VerifyCall.cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true]
  rv_norm [k8, k9, k18, k19, k20, k21, k22, k23, k24, k25, k26, k27, link, and_self]

/-- Core has built the empty witness, and no unlocking script has to consist
of pushes only. The status is set, both stacks are empty, and the first
execution data is cleared up to the second call of memset. -/
theorem enterFirst (linked : Linked p m) (room : Room p 68496 720 0 R.sp)
    (hold : Regs (R.early) r) (r10 : r 10 = 0) (some : R.witness ≠ 0) (errSome : R.err ≠ 0)
    (write : DataAccess p.writable R.err 4) (free : R.flags &&& 32#64 = 0) :
    CheckedArrives p ⟨verifyEntry + 102, r, m⟩ fun t =>
      Regs (R.early) t.regs ∧ t.pc = coreRV64MemsetPLTBase ∧
      t.regs 1 = verifyEntry + 168 ∧ t.regs 10 = R.sp + 217#64 ∧ t.regs 11 = 0 ∧
      t.regs 12 = word 32 ∧
      Changes ((R.err, 4) :: spots R.sp [(56#64, 48), (216#64, 1)]) m t.mem ∧
      Cells t.mem R.sp [(56#64, 8, 0), (64#64, 8, 0), (72#64, 8, 0), (80#64, 8, 0), (88#64, 8, 0),
        (96#64, 8, 0)] := by
  obtain ⟨r2, -, -, -, r8, r18, -, -, r9, -⟩ := earlyRegs hold
  have one : (R.witness == 0#64) = false := by simpa using some
  have two : (R.err == 0#64) = false := by simpa using errSome
  have off : BitVec.signExtend 64 32#12 = 32#64 := by decide
  refine enterPiece .start 102 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 5 code ex room [r10, r2, r8, r9, r18, one, two, free, off, bne, beq_self_eq_true]
  rv_steps 8 code ex room [r2]
  refine ⟨_, .refl, keepRegs hold (by rv_kept),
    by dsimp only; decide, rfl, rfl, rfl, rfl,
    (storeLE_changes (v := 1#64)).wider.trans (Changes.behind ?_), ?_⟩
  · rv_spots
  simp only [Cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  rv_norm [and_self]

/-- The last registers of the first call. -/
def callRegs (R : VerifyCall) (script exec : Word) : List (Nat × Word) :=
  [(10, R.sp + 56#64), (11, script), (12, R.flags), (13, R.checker), (14, 0), (15, exec),
    (16, R.err)]

/-- The execution data is cleared further. -/
theorem enterSecond (linked : Linked p m) (room : Room p 68496 720 0 R.sp)
    (hold : Regs (R.early) r) :
    CheckedArrives p ⟨verifyEntry + 168, r, m⟩ fun t =>
      Regs R.main t.regs ∧ t.pc = coreRV64MemsetPLTBase ∧
      t.regs 1 = verifyEntry + 198 ∧ t.regs 10 = R.sp + 258#64 ∧ t.regs 11 = 0 ∧
      t.regs 12 = word 32 ∧ Changes (spots R.sp [(216#64, 128)]) m t.mem := by
  have r2 := (earlyRegs hold).1
  refine enterPiece .start 168 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 3 code ex room [r2]
  refine ⟨_, .refl, joinRegs (keepRegs hold (by rv_kept)) (by simp [Regs, put_apply]),
    by dsimp only; decide, rfl, rfl, rfl, rfl, by rv_spots⟩

/-- The arguments of the first call are ready. -/
theorem enterCall (linked : Linked p m) (room : Room p 68496 720 0 R.sp)
    (hold : Regs R.main r) :
    CheckedArrives p ⟨verifyEntry + 198, r, m⟩ fun t =>
      Regs R.main t.regs ∧ t.pc = evalEntry ∧ t.regs 1 = verifyEntry + 224 ∧
      Regs (callRegs R R.sig (R.sp + 216#64)) t.regs ∧
      Changes (spots R.sp [(216#64, 128)]) m t.mem := by
  refine enterPiece .start 198 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  obtain ⟨r2, -, -, -, r8, r18, r19, r20, r9, r23, r26⟩ := mainRegs hold
  rv_steps 3 code ex room [r2, r26, r8, r19, r9, r20]
  exact ⟨_, .refl, keepRegs hold (by rv_kept), by dsimp only; decide, rfl,
    by simp [Regs, callRegs, put_apply], by rv_spots⟩

end BtcLean.Impl.ISA.RV64.CoreScriptHash
