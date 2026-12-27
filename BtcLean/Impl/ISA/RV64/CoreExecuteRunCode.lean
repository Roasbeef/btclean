import BtcLean.Impl.ISA.RV64.CoreExecuteLeaveCode
import BtcLean.Impl.ISA.RV64.CoreScriptHashTopCode

/-!
  # The interpreter call of RV64 ExecuteWitnessScript

  After the length test the function runs the script on its copy of the
  items. A witness script must leave exactly one element, and this element
  must be true.

  Checked claims:
  * The arguments of EvalScript are in place.
  * The tests on the result have the expected outcome and status.
-/

namespace BtcLean.Impl.ISA.RV64.CoreWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put put_apply)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (castToBool castToBool_zero_cons)
open CoreEval (Regs evalEntry)
open CoreScriptHash (keepRegs joinRegs headRegs byteZero byteSign below_end)
open CoreSpend hiding Linked
open Execute
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {C : ExecuteCall} {r : Nat → Word}
  {out stop data v : Word} {bytes : List UInt8} {i left n : Nat}

/-- Show that a step gives the registers of a list. -/
local macro "run_regs" "[" facts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp [Regs, ExecuteCall.freeing, ExecuteCall.holding, ExecuteCall.main, ExecuteCall.live,
    put_apply, $facts,*])

/-- The empty stack needs no test. -/
theorem checkEmpty (linked : Linked p m) (room : Room p 67520 176 0 C.sp)
    (hold : Regs C.main r) (last : r 8 = 0) (first : readLE m (C.sp + 32#64) 8 = 0) :
    CheckedArrives p ⟨executeEntry + 230, r, m⟩ fun t =>
      t.pc = executeEntry + 494 ∧ Regs C.main t.regs ∧ t.mem = m := by
  have r2 := (executeRegs hold).1
  refine enterPiece .check 8 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex room [r2, last, first, beq_self_eq_true, ↓reduceIte]
  exact ⟨_, .refl, by dsimp only; decide, keepRegs hold (by ews_kept), rfl⟩

/-- The arguments of the call are in place. -/
theorem runCall (linked : Linked p m) (room : Room p 67520 176 0 C.sp) (hold : Regs C.main r)
    (checker : readLE m (C.sp + 0#64) 8 = C.checker) (exec : readLE m (C.sp + 8#64) 8 = C.exec) :
    CheckedArrives p ⟨executeEntry + 494, r, m⟩ fun t =>
      t.pc = evalEntry ∧ Regs C.main t.regs ∧ t.regs 1 = executeEntry + 516 ∧ t.mem = m ∧
      Regs [(10, C.sp + 32#64), (11, C.script), (12, C.flags), (13, C.checker), (14, C.version),
        (15, C.exec), (16, C.err)] t.regs := by
  obtain ⟨r2, r3, r4, r27, r19, r24, r22, r21⟩ := executeRegs hold
  rw [BitVec.add_zero] at checker
  refine enterPiece .call 16 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex room [r2, r19, r24, r22, r21, checker, exec]
  exact ⟨_, .refl, by dsimp only; decide, keepRegs hold (by ews_kept), rfl, rfl,
    by simp [Regs, put_apply]⟩

/-- The return value is tested. -/
theorem runBack {ok : Prop} [Decidable ok] (linked : Linked p m)
    (room : Room p 67520 176 0 C.sp) (hold : Regs C.main r) (value : r 10 = if ok then 1 else 0)
    (first : readLE m (C.sp + 32#64) 8 = out) (last : readLE m (C.sp + 40#64) 8 = stop) :
    CheckedArrives p ⟨executeEntry + 516, r, m⟩ fun t =>
      t.pc = executeEntry + (if ok then 524 else 478) ∧ Regs (C.holding out stop) t.regs ∧
      (ok → t.regs 18 = 1) ∧ t.mem = m := by
  obtain ⟨r2, r3, r4, r27, r19, r24, r22, r21⟩ := executeRegs hold
  refine enterPiece .call 38 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  by_cases yes : ok
  · simp only [yes, ↓reduceIte] at value ⊢
    have one : r 10 = 1#64 := value
    have some : (1#64 == 0#64) = false := by decide
    rv_steps 1 code ex room [r2, first, last, one, some, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, .refl, by dsimp only; decide, joinRegs (keepRegs hold (by ews_kept))
      (by simp [Regs, put_apply]), fun _ => rfl, rfl⟩
  · simp only [yes, ↓reduceIte] at value ⊢
    have zero : r 10 = 0#64 := value
    rv_steps 1 code ex room [r2, first, last, zero, beq_self_eq_true, ↓reduceIte]
    exact ⟨_, .refl, by dsimp only; decide, joinRegs (keepRegs hold (by ews_kept))
      (by simp [Regs, put_apply]), False.elim, rfl⟩

/-- A failure returns zero. -/
theorem failStart (linked : Linked p m) (hold : Regs (C.holding out stop) r) :
    CheckedArrives p ⟨executeEntry + 478, r, m⟩ fun t =>
      t.pc = executeEntry + (if stop = out then 296 else 272) ∧
      Regs (C.freeing 0 out stop) t.regs ∧ t.mem = m := by
  obtain ⟨r2, r9, r8⟩ := holdingRegs hold
  obtain ⟨-, r3, r4, r27, r19, r24, r22, r21⟩ := executeRegs (headRegs hold)
  refine enterPiece .call 0 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex linked [r9, r8, bne]
  by_cases same : stop = out
  · simp only [same, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rv_steps 1 code ex linked []
    exact ⟨_, .refl, by dsimp only; decide, by run_regs [r2, r3, r4, r27, r9, r8, same], rfl⟩
  · simp only [beq_eq_false_iff_ne.mpr same, same, Bool.not_false, ↓reduceIte]
    exact ⟨_, .refl, by dsimp only; decide, by run_regs [r2, r3, r4, r27, r9, r8], rfl⟩

/-- Exactly one element must be left. -/
theorem runCount (linked : Linked p m) (hold : Regs (C.holding out (out + word (24 * n))) r)
    (few : n ≤ 8000512) (some : C.err ≠ 0) (own : DataAccess p.writable C.err 4) :
    CheckedArrives p ⟨executeEntry + 524, r, m⟩ fun t =>
      if n = 1 then t.pc = executeEntry + 628 ∧ Regs (C.holding out (out + word (24 * n))) t.regs ∧
        t.regs 18 = r 18 ∧ t.mem = m
      else t.pc = executeEntry + (if n = 0 then 296 else 272) ∧
        Regs (C.freeing 0 out (out + word (24 * n))) t.regs ∧
        t.mem = storeLE 4 m C.err 29#64 := by
  obtain ⟨r2, r9, r8⟩ := holdingRegs hold
  obtain ⟨-, r3, r4, r27, r19, r24, r22, r21⟩ := executeRegs (headRegs hold)
  have present : (C.err == 0#64) = false := by simpa using some
  have test : (out + word (24 * n) + 18446744073709551592#64 == out) = decide (n = 1) := by
    by_cases none : n = 0
    · subst none
      refine (beq_eq_false_iff_ne.mpr fun eq => ?_).trans (by decide)
      rw [show out + word (24 * 0) = out from BitVec.add_zero _] at eq
      exact absurd (BitVec.add_right_eq_self.mp eq) (by decide)
    · rw [BitVec.add_assoc, (below_end none).1]
      by_cases one : n = 1
      · subst one
        simp [word]
      · rw [X86.Counts.differ out (by omega) (by omega), decide_eq_false one]
  refine enterPiece .call 46 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rw [BitVec.add_assoc] at test
  by_cases one : n = 1
  · subst one
    simp only [decide_true] at test
    rv_steps 1 code ex linked [r9, r8, test, ↓reduceIte]
    exact ⟨_, .refl, by dsimp only; decide, keepRegs hold (by ews_kept), rfl, rfl⟩
  · simp only [one, decide_false] at test
    rv_steps 1 code ex linked [r9, r8, test, Bool.false_eq_true, ↓reduceIte]
    rv_steps 1 code ex linked [r21, present, Bool.false_eq_true, ↓reduceIte]
    have ends : (out + word (24 * n) == out) = decide (n = 0) := by
      by_cases none : n = 0
      · simp [none, word]
      · rw [X86.Counts.differ out (by omega) (by omega), decide_eq_false none]
    rv_steps 3 code ex linked [r21, r9, r8, ends, bne]
    simp only [one, ↓reduceIte]
    by_cases none : n = 0
    · subst none
      simp only [decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rv_steps 1 code ex linked []
      exact ⟨_, .refl, by dsimp only; decide, by run_regs [r2, r3, r4, r27, r9, r8], rfl⟩
    · simp only [none, decide_false, Bool.not_false, ↓reduceIte]
      exact ⟨_, .refl, by dsimp only; decide, by run_regs [r2, r3, r4, r27, r9, r8], rfl⟩

/-- The search for the first byte that is not zero. -/
private theorem verdictLoop (linked : Linked p m) (hold : Regs (C.holding out stop) r)
    (value : r 18 = 1) (at_ : r 12 = data) (count : r 11 = word bytes.length)
    (index : r 14 = word i) (same : r 15 = word i) (small : bytes.length ≤ 520)
    (can : Span p.readable data bytes.length)
    (from_ : ShaReply.argument m data (word bytes.length) = bytes)
    (more : i + left = bytes.length) (pos : 0 < left) :
    CheckedArrives p ⟨executeEntry + 662, r, m⟩ fun t =>
      t.pc = executeEntry + (if castToBool (bytes.drop i) then 686 else 706) ∧
      Regs (C.holding out stop) t.regs ∧ t.regs 18 = 1 ∧ t.mem = m := by
  induction left generalizing i r with
  | zero => omega
  | succ left hyp =>
    have lt : i < bytes.length := by omega
    have byte := slice_byte from_ lt
    have load : DataAccess p.readable (data + word i) 1 :=
      ⟨Nat.mod_one _, can.field i 1 (by omega)⟩
    have next : BitVec.signExtend 64 (BitVec.truncate 32 (word i + 1#64)) = word (i + 1) :=
      CoreEval.addSigned (by omega)
    rw [List.drop_eq_getElem_cons lt]
    refine enterPiece .verdict 34 linked (by decide) fun code ex => ?_
    simp only [Piece.image] at code ex
    rv_steps 1 code ex linked [at_, count, index, same, Btcd.RiscV.readByte, byte, byteZero]
    by_cases zero : bytes[i] = 0
    · rw [zero, castToBool_zero_cons]
      simp only [decide_true, ↓reduceIte]
      rv_steps 1 code ex linked [at_, count, index, same, next, shifts (n := i + 1) (by omega),
        X86.Counts.value (show i + 1 < 2 ^ 64 by omega),
        X86.Counts.value (show bytes.length < 2 ^ 64 by omega)]
      by_cases last : i + 1 < bytes.length
      · simp only [Nat.not_le.mpr last, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact hyp (keepRegs hold (by ews_kept)) value at_ count rfl rfl (by omega) (by omega)
      · simp only [Nat.le_of_not_lt last, decide_true, ↓reduceIte]
        rw [List.drop_eq_nil_of_le (by omega)]
        exact ⟨_, .refl, by dsimp only; decide, keepRegs hold (by ews_kept), value, rfl⟩
    · simp only [zero, decide_false, Bool.false_eq_true, ↓reduceIte]
      have ends : (word bytes.length + 18446744073709551615#64 == word i) =
          decide (bytes.drop (i + 1) = []) := by
        rw [X86.lastByte lt small, decide_eq_decide, List.drop_eq_nil_iff]
        omega
      rw [X86.castToBool_some zero]
      rv_steps 1 code ex linked [at_, count, index, same, ends, bne]
      by_cases last : bytes.drop (i + 1) = []
      · simp only [last, decide_true, Bool.true_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rv_steps 1 code ex linked [byteSign]
        by_cases sign : bytes[i] = 0x80
        · simp only [sign, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact ⟨_, .refl, by dsimp only; decide, keepRegs hold (by ews_kept), value, rfl⟩
        · simp only [sign, decide_false, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
          exact ⟨_, .refl, by dsimp only; decide, keepRegs hold (by ews_kept), value, rfl⟩
      · simp only [last, decide_false, Bool.false_and, Bool.not_false, ↓reduceIte]
        exact ⟨_, .refl, by dsimp only; decide, keepRegs hold (by ews_kept), value, rfl⟩

/-- The only element is tested. -/
theorem verdictTest (linked : Linked p m) (hold : Regs (C.holding out (out + 24#64)) r)
    (value : r 18 = 1) (read : Span p.readable out 24) (even : out.toNat % 8 = 0)
    (head : readLE m out 8 = data) (tail : readLE m (out + 8#64) 8 = data + word bytes.length)
    (small : bytes.length ≤ 520) (can : Span p.readable data bytes.length)
    (from_ : ShaReply.argument m data (word bytes.length) = bytes) :
    CheckedArrives p ⟨executeEntry + 628, r, m⟩ fun t =>
      t.pc = executeEntry + (if castToBool bytes then 686 else 706) ∧
      Regs (C.holding out (out + 24#64)) t.regs ∧ t.regs 18 = 1 ∧ t.mem = m := by
  obtain ⟨r2, r9, r8⟩ := holdingRegs hold
  have whole := linked
  have s8 := field_access read even 8#64 8 (by decide) (by decide)
  have s0 := first_access read even 8 (by decide) (by decide)
  have different : (data + word bytes.length == data) = decide (bytes.length = 0) := by
    by_cases empty : bytes.length = 0
    · simp [empty, word]
    · rw [X86.Counts.differ data (by omega) (by omega), decide_eq_false empty]
  refine enterPiece .verdict 0 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex linked [r8, head, tail, X86.Counts.distance, different, bne]
  by_cases empty : bytes.length = 0
  · obtain rfl := List.length_eq_zero_iff.mp empty
    simp only [List.length_nil, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rv_steps 1 code ex linked []
    exact ⟨_, .refl, by dsimp only; decide, keepRegs hold (by ews_kept), value, rfl⟩
  · simp only [empty, decide_false, Bool.not_false, ↓reduceIte]
    exact verdictLoop (i := 0) (left := bytes.length) whole (keepRegs hold (by ews_kept)) value rfl
      rfl rfl rfl small can from_ (by omega) (by omega)

/-- A true element leads to the release of the items. -/
theorem verdictTrue (linked : Linked p m) (hold : Regs (C.holding out (out + 24#64)) r)
    (value : r 18 = 1) :
    CheckedArrives p ⟨executeEntry + 686, r, m⟩ fun t =>
      t.pc = executeEntry + 272 ∧ Regs (C.freeing 1 out (out + 24#64)) t.regs ∧ t.mem = m := by
  obtain ⟨r2, r9, r8⟩ := holdingRegs hold
  obtain ⟨-, r3, r4, r27, r19, r24, r22, r21⟩ := executeRegs (headRegs hold)
  have test : (out + 24#64 == out) = false :=
    X86.Counts.differ (n := 24) out (by decide) (by decide)
  refine enterPiece .verdict 58 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex linked [r9, r8, test, bne, Bool.not_false, ↓reduceIte]
  exact ⟨_, .refl, by dsimp only; decide, by run_regs [r2, r3, r4, r27, r9, r8, value], rfl⟩

/-- A false element stores the status and clears the result. -/
theorem verdictFalse (linked : Linked p m) (hold : Regs (C.holding out (out + 24#64)) r)
    (some : C.err ≠ 0) (own : DataAccess p.writable C.err 4) :
    CheckedArrives p ⟨executeEntry + 706, r, m⟩ fun t =>
      t.pc = executeEntry + 270 ∧ Regs (C.holding out (out + 24#64)) t.regs ∧
      t.mem = storeLE 4 m C.err 2#64 := by
  obtain ⟨r2, r9, r8⟩ := holdingRegs hold
  have r21 := (executeRegs (headRegs hold)).2.2.2.2.2.2.2
  have present : (C.err == 0#64) = false := by simpa using some
  have test : (out + 24#64 == out) = false :=
    X86.Counts.differ (n := 24) out (by decide) (by decide)
  refine enterPiece .verdict 78 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex linked [r21, present, Bool.false_eq_true, ↓reduceIte]
  rv_steps 2 code ex linked [r21, r9, r8, test, bne, Bool.not_false, ↓reduceIte]
  exact ⟨_, .refl, by dsimp only; decide, keepRegs hold (by ews_kept), rfl⟩

end BtcLean.Impl.ISA.RV64.CoreWitness
