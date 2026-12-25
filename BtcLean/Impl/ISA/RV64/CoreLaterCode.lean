import BtcLean.Impl.ISA.RV64.CoreAnchorCode
import BtcLean.Impl.ISA.RV64.CoreLaterPieces
import BtcLean.Impl.ISA.RV64.CoreProgramLeaveCode

/-!
  # The tests on a program without a rule on RV64

  VerifyWitnessProgram accepts a witness program without a rule. Outside P2SH
  it first asks IsPayToAnchor, but the answer changes nothing.

  Checked claims:
  * With the flag for upgradable witness programs off, every path leads to the
    exit with success.
  * Without the TAPROOT flag a version 1 program of 32 bytes is accepted too,
    and the status is cleared.
-/

namespace BtcLean.Impl.ISA.RV64.CoreWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put put_apply)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreEval (Regs)
open CoreScriptHash (keepRegs joinRegs headRegs)
open CoreSpend hiding Linked
open Later

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {C : ProgramCall} {r : Nat → Word} {src : Word}
  {v n k : Nat} {wrapped : Bool}

/-- The argument for P2SH as VerifyScript passes it. -/
def nestedArg (wrapped : Bool) : Word := if wrapped then 1 else 0

/-- Show that a step gives the registers of a list. -/
local macro "vwp_regs" "[" facts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp [Regs, ProgramCall.leaving, ProgramCall.live, put_apply, $facts,*])

/-- The empty script needs no release. The function goes to its exit with
success. -/
private theorem laterAccept (linked : Linked p m) (hold : Regs (C.leaving 1) r) (size : r 14 = 0) :
    CheckedArrives p ⟨programEntry + 262, r, m⟩ fun t =>
      t.pc = programEntry + 278 ∧ Regs (C.leaving 1) t.regs ∧ t.mem = m := by
  refine Program.enterPiece .leave 0 linked (by decide) fun code ex => ?_
  simp only [Program.Piece.image] at code ex
  rv_steps 1 code ex linked [size]
  exact ⟨_, .refl, by dsimp only; decide, keepRegs hold (by vwp_kept), rfl⟩

/-- The flag for upgradable witness programs is left to test. -/
private theorem laterFlag (linked : Linked p m) (room : Room p 67696 800 0 C.sp)
    (hold : Regs (C.ground src) r) (size : readLE m (C.sp + 180#64) 4 = 0)
    (off : C.flags &&& 4096#64 = 0) :
    CheckedArrives p ⟨programEntry + 238, r, m⟩ fun t =>
      t.pc = programEntry + 278 ∧ Regs (C.leaving 1) t.regs ∧ t.mem = m := by
  obtain ⟨r2, r3, r4, r21, r8, -⟩ := groundRegs hold
  have whole := linked
  have clear : (C.flags >>> 12 &&& 1#64 == 0#64) = true := by
    rw [beq_iff_eq]
    generalize C.flags = flags at off
    bv_decide
  refine enterPiece .route 10 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex room [r2, r8, size, clear, ↓reduceIte]
  rw [show Piece.route.base + 34#64 = programEntry + 262 by decide]
  exact laterAccept whole (by vwp_regs [r2, r3, r4, r21]) (by simp [put_apply])

/-- A version above 0 leads to the test for an anchor, or straight to the exit
inside P2SH. -/
theorem laterRoute (linked : Linked p m) (room : Room p 67696 800 0 C.sp)
    (hold : Regs (C.opening src k (word v) (nestedArg wrapped)) r) (full : r 14 = 32)
    (few : v < 2 ^ 32) (free : ¬(v = 1 ∧ C.hash.length = 32 ∧ wrapped = false))
    (read : Span p.readable C.program 16) (even : C.program.toNat % 8 = 0)
    (first : readLE m C.program 8 = C.data)
    (last : readLE m (C.program + 8#64) 8 = C.data + word C.hash.length)
    (small : C.hash.length < 2 ^ 32) (size : readLE m (C.sp + 180#64) 4 = 0)
    (off : C.flags &&& 4096#64 = 0) :
    CheckedArrives p ⟨programEntry + 228, r, m⟩ fun t => t.mem = m ∧
      if wrapped then t.pc = programEntry + 278 ∧ Regs (C.leaving 1) t.regs
      else t.pc = programEntry + 636 ∧ Regs (C.ground src) t.regs ∧ t.regs 24 = word v := by
  have base := headRegs (headRegs hold)
  obtain ⟨r2, -, -, -, r8, -, -, r26⟩ := groundRegs base
  have r24 : r 24 = word v := hold (24, _)
    (List.mem_append_right _ List.mem_cons_self)
  have r25 : r 25 = nestedArg wrapped := hold (25, _)
    (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have whole := linked
  have finish {g : Nat → Word} (regs : Regs (C.ground src) g) (g24 : g 24 = word v)
      (g25 : g 25 = nestedArg wrapped) :
      CheckedArrives p ⟨programEntry + 234, g, m⟩ fun t => t.mem = m ∧
        if wrapped then t.pc = programEntry + 278 ∧ Regs (C.leaving 1) t.regs
        else t.pc = programEntry + 636 ∧ Regs (C.ground src) t.regs ∧ t.regs 24 = word v := by
    refine enterPiece .route 6 linked (by decide) fun code ex => ?_
    simp only [Piece.image] at code ex
    cases wrapped
    · rv_steps 1 code ex room [g25, show (nestedArg false == 0#64) = true by decide, ↓reduceIte]
      exact ⟨_, .refl, rfl, by dsimp only; decide, regs, g24⟩
    · rv_steps 1 code ex room [g25, show (nestedArg true == 0#64) = false by decide,
        Bool.false_eq_true, ↓reduceIte] 238
      obtain ⟨t, path, pc, regs, same⟩ := laterFlag whole room regs size off
      exact ⟨t, path, same, pc, regs⟩
  have one : (word v == 1#64) = decide (v = 1) := X86.Counts.same (by omega) (by decide)
  have long : (word C.hash.length == 32#64) = decide (C.hash.length = 32) :=
    X86.Counts.same (by omega) (by decide)
  have o0 := first_access read even 8 (by decide) (by decide)
  have o8 := field_access read even 8#64 8 (by decide) (by decide)
  refine enterPiece .route 0 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex room [r24, one] 234
  by_cases tap : v = 1
  · simp only [decide_eq_true tap, ↓reduceIte]
    refine enterPiece .form 0 whole (by decide) fun code ex => ?_
    simp only [Piece.image] at code ex
    rv_steps 1 code ex room [r26, first, last, full, X86.Counts.distance, long, bne]
    by_cases wide : C.hash.length = 32
    · obtain rfl : wrapped = true := by
        cases wrapped
        · exact absurd ⟨tap, wide, rfl⟩ free
        · rfl
      simp only [wide, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rv_steps 1 code ex room [r25, show (nestedArg true == 0#64) = false by decide, bne,
        Bool.not_false, ↓reduceIte]
      have regs : Regs (C.ground src) (put (put (put (put r 15 1) 15 (C.data + word 32)) 13
        C.data) 15 (word 32)) := keepRegs base (by vwp_kept)
      obtain ⟨t, path, pc, regs, same⟩ := laterFlag whole room regs size off
      exact ⟨t, path, same, pc, regs⟩
    · simp only [wide, decide_false, Bool.not_false, ↓reduceIte]
      rw [show Piece.form.base + 18446744073709551476#64 = programEntry + 234 by decide]
      refine finish ?_ (by simpa [put_apply] using r24) (by simpa [put_apply] using r25)
      exact keepRegs base (by vwp_kept)
  · simp only [tap, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact finish (keepRegs base (by vwp_kept)) (by simpa [put_apply] using r24)
      (by simpa [put_apply] using r25)

/-- IsPayToAnchor is called for the program. -/
theorem laterCall (linked : Linked p m) (hold : Regs (C.ground src) r) :
    CheckedArrives p ⟨programEntry + 636, r, m⟩ fun t => t.pc = anchorEntry ∧
      t.regs 1 = programEntry + 644 ∧ Regs (C.ground src) t.regs ∧ t.regs 11 = C.program ∧
      t.mem = m := by
  obtain ⟨-, -, -, -, -, -, -, r26⟩ := groundRegs hold
  refine enterPiece .anchor 0 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex linked [r26]
  exact ⟨_, .refl, by dsimp only; decide, rfl, keepRegs hold (by vwp_kept), rfl, rfl⟩

/-- The answer for an anchor changes nothing. -/
theorem laterAnswer (linked : Linked p m) (room : Room p 67696 800 0 C.sp)
    (hold : Regs (C.ground src) r) (size : readLE m (C.sp + 180#64) 4 = 0)
    (off : C.flags &&& 4096#64 = 0) (answer : r 10 = 0 ∨ r 10 = 1) :
    CheckedArrives p ⟨programEntry + 644, r, m⟩ fun t =>
      t.pc = programEntry + 278 ∧ Regs (C.leaving 1) t.regs ∧ t.mem = m := by
  obtain ⟨r2, r3, r4, r21, -⟩ := groundRegs hold
  have whole := linked
  refine enterPiece .anchor 8 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rcases answer with zero | one
  · rv_steps 1 code ex room [zero, beq_self_eq_true, ↓reduceIte]
    rw [show Piece.anchor.base + 18446744073709551218#64 = programEntry + 238 by decide]
    exact laterFlag whole room (keepRegs hold (by vwp_kept)) size off
  · rv_steps 2 code ex room [r2, one, size, show (1#64 == 0#64) = false by decide,
      Bool.false_eq_true, ↓reduceIte]
    rw [show Piece.anchor.base + 18446744073709551242#64 = programEntry + 262 by decide]
    exact laterAccept whole (by vwp_regs [r2, r3, r4, r21, one]) (by simp [put_apply])

/-- Without the TAPROOT flag the status is cleared, and the result is
success. -/
theorem taprootOff (linked : Linked p m) (hold : Regs (C.opening src k 1 0) r) (full : r 14 = 32)
    (read : Span p.readable C.program 16) (even : C.program.toNat % 8 = 0)
    (first : readLE m C.program 8 = C.data)
    (last : readLE m (C.program + 8#64) 8 = C.data + 32) (off : C.flags &&& 131072#64 = 0)
    (some : C.err ≠ 0) (own : DataAccess p.writable C.err 4) :
    CheckedArrives p ⟨programEntry + 228, r, m⟩ fun t =>
      t.pc = programEntry + 278 ∧ Regs (C.leaving 1) t.regs ∧ t.mem = storeLE 4 m C.err 0 := by
  obtain ⟨r2, r3, r4, r21, r8, r18, -, r26⟩ := groundRegs (headRegs (headRegs hold))
  have r24 : r 24 = 1 := hold (24, _) (List.mem_append_right _ List.mem_cons_self)
  have r25 : r 25 = 0 := hold (25, _)
    (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have whole := linked
  have present : (C.err == 0#64) = false := by simpa using some
  have clear : (C.flags >>> 17 &&& 1#64 == 0#64) = true := by
    rw [beq_iff_eq]
    generalize C.flags = flags at off
    bv_decide
  have o0 := first_access read even 8 (by decide) (by decide)
  have o8 := field_access read even 8#64 8 (by decide) (by decide)
  have distance : C.data + (32#64 + -C.data) = 32#64 := by grind
  refine enterPiece .route 0 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex linked [r24, beq_self_eq_true, ↓reduceIte] 234
  refine enterPiece .form 0 whole (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex linked [r26, first, last, full, distance, bne_self_eq_false,
    Bool.false_eq_true, ↓reduceIte]
  rv_steps 1 code ex linked [r25, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rv_steps 1 code ex linked [r8, clear, bne, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rv_steps 1 code ex linked [r18, present, Bool.false_eq_true, ↓reduceIte]
  rv_steps 2 code ex linked [r18]
  exact ⟨_, .refl, by dsimp only; decide, by vwp_regs [r2, r3, r4, r21], rfl⟩

end BtcLean.Impl.ISA.RV64.CoreWitness
