import BtcLean.Impl.ISA.HeapScriptSnoc
import BtcLean.Impl.ISA.RV64.CoreProgramEnterCode

/-!
  # The exits of RV64 VerifyWitnessProgram

  Every way out ends with the same block. The result waits in S7, and a
  script that does not fit in its object goes back to the storage first.

  Checked claims:
  * A malformed program or witness sets its status, and the result is false.
  * The caller's registers and its stack are restored.
-/

namespace BtcLean.Impl.ISA.RV64.CoreWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put put_apply)
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreEval (Regs)
open CoreScriptHash (keepRegs joinRegs headRegs)
open CoreSpend hiding Linked
open Program
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {C : ProgramCall} {r : Nat → Word}
  {src value data : Word} {n cap : Nat}

/-- Show that a step gives the registers of a list. -/
local macro "vwp_regs" "[" facts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp [Regs, ProgramCall.leaving, ProgramCall.live, put_apply, $facts,*])

/-- The size of the program is neither 20 nor 32. -/
theorem badSize (linked : Linked p m) (hold : Regs (C.main src n) r)
    (some : C.err ≠ 0) (own : DataAccess p.writable C.err 4) :
    CheckedArrives p ⟨programEntry + 212, r, m⟩ fun t =>
      t.pc = programEntry + 278 ∧ Regs (C.leaving 0) t.regs ∧
      t.mem = storeLE 4 m C.err 37#64 := by
  obtain ⟨r2, r3, r4, r21, -, r18, -⟩ := groundRegs (headRegs hold)
  have present : (C.err == 0#64) = false := by simpa using some
  refine enterPiece .start 212 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex linked [r18, present, Bool.false_eq_true, ↓reduceIte]
  rv_steps 2 code ex linked [r18]
  exact ⟨_, .refl, by dsimp only; decide, by vwp_regs [r2, r3, r4, r21], rfl⟩

/-- The witness of a script hash is not empty. -/
theorem anyItem (linked : Linked p m) (hold : Regs (C.main src n) r) (few : n ≤ 4000000)
    (some : C.err ≠ 0) (own : DataAccess p.writable C.err 4) :
    CheckedArrives p ⟨programEntry + 354, r, m⟩ fun t =>
      if n = 0 then t.pc = programEntry + 278 ∧ Regs (C.leaving 0) t.regs ∧
        t.mem = storeLE 4 m C.err 38#64
      else t.pc = programEntry + 418 ∧ Regs (C.main src n) t.regs ∧ t.mem = m := by
  obtain ⟨r2, r3, r4, r21, -, r18, -⟩ := groundRegs (headRegs hold)
  have r19 := (mainSizes hold).1
  have present : (C.err == 0#64) = false := by simpa using some
  have test : (word n == 0#64) = decide (n = 0) := by
    rw [show (0#64 : Word) = word 0 from rfl, X86.Counts.same (by omega) (by decide)]
  refine enterPiece .empty 0 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex linked [r19, test, bne]
  by_cases none : n = 0
  · simp only [none, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rv_steps 1 code ex linked [r18, present, Bool.false_eq_true, ↓reduceIte]
    rv_steps 2 code ex linked [r18]
    exact ⟨_, .refl, by dsimp only; decide, by vwp_regs [r2, r3, r4, r21], rfl⟩
  · simp only [none, decide_false, Bool.not_false, ↓reduceIte]
    exact ⟨_, .refl, by dsimp only; decide, hold, rfl⟩

/-- The witness of a key hash has two items. -/
theorem countTwo (linked : Linked p m) (hold : Regs (C.main src n) r) (few : n ≤ 4000000)
    (some : C.err ≠ 0) (own : DataAccess p.writable C.err 4) :
    CheckedArrives p ⟨programEntry + 654, r, m⟩ fun t =>
      if n = 2 then t.pc = programEntry + 678 ∧ Regs (C.main src n) t.regs ∧ t.mem = m
      else t.pc = programEntry + 278 ∧ Regs (C.leaving 0) t.regs ∧
        t.mem = storeLE 4 m C.err 39#64 := by
  have whole := linked
  obtain ⟨r2, r3, r4, r21, -, r18, -⟩ := groundRegs (headRegs hold)
  have r19 := (mainSizes hold).1
  have present : (C.err == 0#64) = false := by simpa using some
  have test : (word n == 2#64) = decide (n = 2) := X86.Counts.same (by omega) (by decide)
  refine enterPiece .key 0 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex linked [r19, test]
  by_cases two : n = 2
  · simp only [two, decide_true, ↓reduceIte]
    exact ⟨_, .refl, by dsimp only; decide, keepRegs (two ▸ hold) (by vwp_kept), rfl⟩
  · simp only [two, decide_false, Bool.false_eq_true, ↓reduceIte]
    rv_steps 1 code ex linked [r18, present, Bool.false_eq_true, ↓reduceIte]
    rv_steps 2 code ex linked [r18]
    refine enterPiece .start 224 (whole.changes (rs := [(C.err, 4)]) storeLE_changes
      (List.forall_mem_singleton.mpr own.2)) (by decide) fun code ex => ?_
    simp only [Piece.image] at code ex
    rv_steps 1 code ex linked []
    exact ⟨_, .refl, by dsimp only; decide, by vwp_regs [r2, r3, r4, r21], rfl⟩

/-- An external script goes back to the storage. -/
theorem programFree (linked : Linked p m) (room : Room p 67696 800 0 C.sp)
    (hold : Regs (C.leaving value) r) (size : r 14 = word (sizeField cap n))
    (inline : cap = 0 → n ≤ 28) (small : n < 2 ^ 31)
    (ptr : cap ≠ 0 → readLE m (C.sp + 152#64) 8 = data) :
    CheckedArrives p ⟨programEntry + 262, r, m⟩ fun t =>
      Regs (C.leaving value) t.regs ∧ t.mem = m ∧
      if cap = 0 then t.pc = programEntry + 278
      else t.pc = (HeapService.free).base ∧ t.regs 1 = programEntry + 278 ∧ t.regs 10 = data := by
  obtain ⟨r2, r3, r4, r21, r23⟩ := leavingRegs hold
  refine enterPiece .leave 0 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  by_cases none : cap = 0
  · have short := inline none
    rw [sizeField, ite_eq_left none] at size
    rv_steps 1 code ex room [size, X86.Counts.value (n := n) (by omega), short, decide_true,
      ↓reduceIte]
    simp only [none, ↓reduceIte]
    exact ⟨_, .refl, by vwp_regs [r2, r3, r4, r21, r23], rfl, by dsimp only; decide⟩
  · rw [sizeField, ite_eq_right none] at size
    have ptr := ptr none
    rv_steps 2 code ex room [r2, size, ptr, X86.Counts.value (n := n + 29) (by omega),
      show ¬n + 29 ≤ 28 by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
    simp only [none, ↓reduceIte]
    exact ⟨_, .refl, by vwp_regs [r2, r3, r4, r21, r23], rfl,
      by dsimp only [HeapService.base]; decide, rfl, rfl⟩

/-- The epilogue. -/
theorem programLeave (linked : Linked p m) (room : Room p 67696 800 0 C.sp)
    (hold : Regs (C.leaving value) r)
    (seen : GuardSeen p m (C.sp - BitVec.ofNat 64 67696) (67696 + 800) C.cell C.guard)
    (cells : Cells m C.sp C.cells) (even : C.back.toNat % 2 = 0) :
    CheckedArrives p ⟨programEntry + 278, r, m⟩ fun t =>
      CallSite (C.sp + 800#64) C.g C.back t ∧ t.regs 10 = value ∧ t.mem = m := by
  obtain ⟨r2, r3, r4, r21, r23⟩ := leavingRegs hold
  have s2 := seen.read
  simp only [Cells, ProgramCall.cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true] at cells
  obtain ⟨-, c0, c27, c26, c25, c24, c23, c22, c21, c20, c19, c18, c9, c8, c1⟩ := cells
  refine enterPiece .leave 16 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex room [r2, r21, c0, seen.value, bne, BitVec.xor_self, beq_self_eq_true,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rv_steps 1 code ex room [r2, r23, c27, c26, c25, c24, c23, c22, c21, c20, c19, c18, c9, c8, c1]
  exact ⟨_, .refl, ⟨even_link even, rfl, by simp [CoreSha.saved, put_apply, r3, r4]⟩, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.CoreWitness
