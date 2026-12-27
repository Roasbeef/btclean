import BtcLean.Impl.ISA.RV64.CoreExecuteLeaveCode
import BtcLean.Impl.ISA.RV64.CoreIsOpSuccess
import BtcLean.Impl.ISA.RV64.CoreScriptHashObject

/-!
  # The code of the OP_SUCCESS scan on RV64

  ExecuteWitnessScript reads a tapscript one opcode at a time. The cursor
  lies at offset 24 of its frame and the opcode at offset 20. An OP_SUCCESS
  and a malformed script leave to the release of the stack. A script that
  parses to its end goes on to the limit of the stack.

  Checked claims:
  * Each part of the loop arrives at the next part or at an exit with the registers of the body.
  * The status words are 0 for OP_SUCCESS, 15 for a malformed script and 7 for a large stack.
-/

namespace BtcLean.Impl.ISA.RV64.CoreWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put put_apply)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreEval (Regs)
open CoreScriptHash (keepRegs joinRegs headRegs)
open CoreSha (saved)
open CoreSpend hiding Linked
open Execute

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {C : ExecuteCall} {r : Nat → Word}
  {src dst stop out : Word} {n k l : Nat}

/-- The registers of the scan: the places of the opcode, the cursor and the
stack, and the size limit of a script object without a block. -/
def ExecuteCall.scanning (C : ExecuteCall) : List (Nat × Word) :=
  C.main ++ [(20, 28), (8, C.sp + 20#64), (23, C.sp + 24#64), (9, C.sp + 32#64)]

/-- Show that a step keeps the listed registers. -/
local macro "scan_kept" : tactic => `(tactic| simp [ExecuteCall.scanning, ExecuteCall.main,
  ExecuteCall.live, put_apply])

/-- Show that a step gives the registers of a list. -/
local macro "scan_regs" "[" facts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp [Regs, ExecuteCall.scanning, ExecuteCall.freeing, ExecuteCall.main, ExecuteCall.live,
    put_apply, $facts,*])

/-- The registers of the scan one by one. -/
theorem scanningRegs (h : Regs C.scanning r) :
    r 2 = C.sp ∧ r 20 = 28 ∧ r 8 = C.sp + 20#64 ∧ r 23 = C.sp + 24#64 ∧ r 9 = C.sp + 32#64 :=
  ⟨(executeRegs (headRegs h)).1, h (20, _) (by simp [ExecuteCall.scanning]),
    h (8, _) (by simp [ExecuteCall.scanning]), h (23, _) (by simp [ExecuteCall.scanning]),
    h (9, _) (by simp [ExecuteCall.scanning])⟩

/-- The registers of the scan are kept by every callee. -/
theorem scanningOwn : ∀ v ∈ C.scanning, v.1 ∈ saved ∨ v = (2, C.sp) := by
  simp [ExecuteCall.scanning, ExecuteCall.main, ExecuteCall.live, saved]

/-- The loop starts at one of two places. A script object with the size field
`w` keeps the bytes in the object or in a block. -/
def scanAt (w : Word) : Word :=
  if w.toNat ≤ 28 then executeEntry + 388 else executeEntry + 438

/-- The end of the script is reached exactly when all bytes are read. -/
private theorem positions (fits : C.data.toNat + n < 2 ^ 64) (inside : k ≤ n) :
    decide ((C.data + word n).toNat ≤ (C.data + word k).toNat) = decide (k = n) := by
  have one : (word k).toNat = k := X86.Counts.value (by omega)
  have two : (word n).toNat = n := X86.Counts.value (by omega)
  rw [BitVec.toNat_add, BitVec.toNat_add, one, two, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), decide_eq_decide]
  omega

/-- The size of a script in a block. -/
private theorem unbiased (small : n ≤ 4000000) : BitVec.signExtend 64 (BitVec.truncate 32
    (word (n + 29) + 18446744073709551587#64)) = word n := by
  rw [X86.Counts.unbias]
  exact X86.Counts.signed (by omega)

/-- After the copy a tapscript goes to the scan. -/
theorem tapStart (linked : Linked p m) (room : Room p 67520 176 0 C.sp)
    (hold : Regs (C.copying src dst stop) r) (tap : C.version = 3#64) :
    CheckedArrives p ⟨executeEntry + 222, r, m⟩ fun t =>
      t.pc = executeEntry + 358 ∧ Regs C.main t.regs ∧
      t.mem = storeLE 8 m (C.sp + 40#64) dst := by
  obtain ⟨r2, r9, r8, r20, r23⟩ := copyingRegs hold
  have r22 := (executeRegs (headRegs hold)).2.2.2.2.2.2.1
  rw [tap] at r22
  refine enterPiece .check 0 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 2 code ex room [r2, r8, r22, beq_self_eq_true, ↓reduceIte]
  exact ⟨_, .refl, by dsimp only; decide, keepRegs (headRegs hold) (by ews_kept), rfl⟩

/-- The places of the loop are set up. -/
private theorem scanSet (linked : Linked p m) (room : Room p 67520 176 0 C.sp)
    (hold : Regs C.main r) (size : r 15 = word l) (small : l < 2 ^ 31) (cur : r 14 = C.data) :
    CheckedArrives p ⟨executeEntry + 372, r, m⟩ fun t =>
      t.pc = scanAt (word l) ∧ Regs C.scanning t.regs ∧ t.regs 15 = word l ∧
      t.regs 14 = C.data ∧ t.mem = storeLE 8 m (C.sp + 24#64) C.data := by
  obtain ⟨r2, -⟩ := executeRegs hold
  have low : (28#64 : Word).toNat = 28 := by decide
  have value : (word l).toNat = l := X86.Counts.value (by omega)
  refine enterPiece .scan 14 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  by_cases short : l ≤ 28
  · rv_steps 2 code ex room [r2, cur, size, low, value, short, show ¬28 < l by omega]
    exact ⟨_, .refl, by simp only [scanAt, value, short, ↓reduceIte]; decide,
      joinRegs (keepRegs hold (by scan_kept)) (by scan_regs [r2]), size, cur, rfl⟩
  · rv_steps 2 code ex room [r2, cur, size, low, value, short, show 28 < l by omega]
    exact ⟨_, .refl, by simp only [scanAt, value, short, ↓reduceIte]; decide,
      joinRegs (keepRegs hold (by scan_kept)) (by scan_regs [r2]), size, cur, rfl⟩

/-- The scan starts at the first byte of the script. -/
theorem scanOpen (linked : Linked p m) (room : Room p 67520 176 0 C.sp) (hold : Regs C.main r)
    (own : Core.Storage m C.script C.data n) (read : Span p.readable C.script 32)
    (even : C.script.toNat % 8 = 0) (small : n ≤ 4000000) :
    CheckedArrives p ⟨executeEntry + 358, r, m⟩ fun t =>
      t.pc = scanAt (readLE m (C.script + 28#64) 4) ∧ Regs C.scanning t.regs ∧
      t.regs 15 = readLE m (C.script + 28#64) 4 ∧ t.regs 14 = C.data ∧
      t.mem = storeLE 8 m (C.sp + 24#64) C.data := by
  obtain ⟨r2, r3, r4, r27, r19, r24, r22, r21⟩ := executeRegs hold
  have a28 : DataAccess p.readable (C.script + 28#64) 4 :=
    field_access read even 28#64 4 (by decide) (by decide)
  have a0 : DataAccess p.readable C.script 8 := first_access read even 8 (by decide) (by decide)
  have low : (28#64 : Word).toNat = 28 := by decide
  have whole := linked
  refine enterPiece .scan 0 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rcases own with ⟨size, short, same⟩ | ⟨size, ptr⟩
  · rw [show C.script + 28 = C.script + 28#64 from rfl] at size
    rw [size]
    have value : (word n).toNat = n := X86.Counts.value (n := n) (by omega)
    rv_steps 1 code ex room [r2, r19, size, X86.Counts.signed (n := n) (by omega), low, value,
      short]
    refine enterPiece .call 68 whole (by decide) fun code ex => ?_
    simp only [Piece.image] at code ex
    rv_steps 1 code ex room [r19]
    exact scanSet whole room (keepRegs hold (by scan_kept)) (by simp [put_apply]) (by omega)
      (by simp [put_apply, same])
  · rw [show C.script + 28 = C.script + 28#64 from rfl] at size
    rw [size]
    have value : (word (n + 29)).toNat = n + 29 := X86.Counts.value (n := n + 29) (by omega)
    rv_steps 1 code ex room [r2, r19, size, X86.Counts.signed (n := n + 29) (by omega), low, value,
      show ¬n + 29 ≤ 28 by omega]
    rv_steps 1 code ex room [r19, ptr] 14
    exact scanSet whole room (keepRegs hold (by scan_kept)) (by simp [put_apply]) (by omega)
      (by simp [put_apply])

/-- The next opcode is read. -/
private theorem scanCall (linked : Linked p m) (hold : Regs C.scanning r)
    (stop : r 11 = C.data + word n) :
    CheckedArrives p ⟨executeEntry + 400, r, m⟩ fun t =>
      Regs C.scanning t.regs ∧ t.mem = m ∧ t.pc = coreRV64GetOpBase ∧
        t.regs 1 = executeEntry + 412 ∧ t.regs 10 = C.sp + 24#64 ∧
        t.regs 11 = C.data + word n ∧ t.regs 12 = C.sp + 20#64 ∧ t.regs 13 = 0 := by
  obtain ⟨r2, r20, r8, r23, r9⟩ := scanningRegs hold
  refine enterPiece .scan 42 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex linked [r8, r23, r9]
  exact ⟨_, .refl, keepRegs hold (by scan_kept), rfl, by dsimp only; decide, rfl,
    by simp [put_apply], by simp [put_apply, stop], by simp [put_apply], rfl⟩

/-- The script ends or its next opcode is read. -/
theorem scanHead (linked : Linked p m)
    (hold : Regs C.scanning r) (own : Core.Storage m C.script C.data n)
    (read : Span p.readable C.script 32) (even : C.script.toNat % 8 = 0) (small : n ≤ 4000000)
    (inside : k ≤ n) (fits : C.data.toNat + n < 2 ^ 64)
    (size : r 15 = readLE m (C.script + 28#64) 4) (cur : r 14 = C.data + word k) :
    CheckedArrives p ⟨scanAt (readLE m (C.script + 28#64) 4), r, m⟩ fun t =>
      Regs C.scanning t.regs ∧ t.mem = m ∧
      if k = n then t.pc = executeEntry + 450
      else t.pc = coreRV64GetOpBase ∧ t.regs 1 = executeEntry + 412 ∧
        t.regs 10 = C.sp + 24#64 ∧ t.regs 11 = C.data + word n ∧ t.regs 12 = C.sp + 20#64 ∧
        t.regs 13 = 0 := by
  have r19 := (executeRegs (headRegs hold)).2.2.2.2.1
  have a0 : DataAccess p.readable C.script 8 := first_access read even 8 (by decide) (by decide)
  have test := positions fits inside
  have test2 : decide ((C.data + word k).toNat < (C.data + word n).toNat) = !decide (k = n) := by
    rw [← test, ← decide_not, decide_eq_decide]
    omega
  have whole := linked
  rcases own with ⟨field, short, same⟩ | ⟨field, ptr⟩
  · rw [show C.script + 28 = C.script + 28#64 from rfl] at field
    have value : (word n).toNat = n := X86.Counts.value (n := n) (by omega)
    rw [field] at size ⊢
    simp only [scanAt, value, short, ↓reduceIte]
    refine enterPiece .scan 30 linked (by decide) fun code ex => ?_
    simp only [Piece.image] at code ex
    rv_steps 1 code ex linked [r19, size, cur, same, CoreSpend.shifts (n := n) (by omega), test]
    by_cases last : k = n
    · simp only [last, decide_true, ↓reduceIte]
      exact ⟨_, .refl, keepRegs hold (by scan_kept), rfl, by dsimp only; decide⟩
    · simp only [last, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact scanCall whole (keepRegs hold (by scan_kept)) (by simp [put_apply])
  · rw [show C.script + 28 = C.script + 28#64 from rfl] at field
    have value : (word (n + 29)).toNat = n + 29 := X86.Counts.value (n := n + 29) (by omega)
    rw [field] at size ⊢
    simp only [scanAt, value, show ¬n + 29 ≤ 28 by omega, ↓reduceIte]
    refine enterPiece .scan 80 linked (by decide) fun code ex => ?_
    simp only [Piece.image] at code ex
    rv_steps 1 code ex linked [r19, size, cur, ptr, unbiased small, test2]
    by_cases last : k = n
    · simp only [last, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, .refl, keepRegs hold (by scan_kept), rfl, by dsimp only; decide⟩
    · simp only [last, decide_false, Bool.not_false, ↓reduceIte]
      exact scanCall whole (keepRegs hold (by scan_kept)) (by simp [put_apply])

/-- A permitted store keeps the code. -/
private theorem linkedStore {a v : Word} {c : Nat} (h : Linked p m)
    (own : DataAccess p.writable a c) : Linked p (storeLE c m a v) := fun x =>
  ⟨(h x).1.afterStore c v (writeApart own.2 (h x).2.2), (h x).2⟩

/-- The reader has returned. A failure ends the scan, otherwise the opcode
is tested. -/
theorem scanRead (linked : Linked p m) (room : Room p 67520 176 0 C.sp)
    (hold : Regs C.scanning r) (value : r 10 = 0 ∨ r 10 = 1)
    (first : readLE m (C.sp + 32#64) 8 = out) (last : readLE m (C.sp + 40#64) 8 = stop)
    (some : C.err ≠ 0) (own : DataAccess p.writable C.err 4) :
    CheckedArrives p ⟨executeEntry + 412, r, m⟩ fun t =>
      if r 10 = 0 then t.pc = executeEntry + (if stop = out then 296 else 272) ∧
        Regs (C.freeing 0 out stop) t.regs ∧ t.mem = storeLE 4 m C.err 15#64
      else Regs C.scanning t.regs ∧ t.mem = m ∧ t.pc = coreRV64IsOpSuccessBase ∧
        t.regs 1 = executeEntry + 424 ∧ t.regs 10 = C.sp + 20#64 := by
  obtain ⟨r2, r20, r8, r23, r9⟩ := scanningRegs hold
  obtain ⟨-, r3, r4, r27, r19, r24, r22, r21⟩ := executeRegs (headRegs hold)
  have present : (C.err == 0#64) = false := by simpa using some
  have whole := linked
  refine enterPiece .scan 54 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rcases value with zero | one
  · rv_steps 1 code ex room [zero, beq_self_eq_true]
    refine enterPiece .call 102 whole (by decide) fun code ex => ?_
    simp only [Piece.image] at code ex
    rv_steps 1 code ex room [r2, r21, first, last, present]
    rv_steps 2 code ex room [r2, r21, bne]
    by_cases none : stop = out
    · subst none
      simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rv_steps 1 code ex linked []
      exact ⟨_, .refl, by dsimp only; decide, by scan_regs [r2, r3, r4, r27], rfl⟩
    · simp only [beq_eq_false_iff_ne.mpr none, Bool.not_false, none, ↓reduceIte]
      exact ⟨_, .refl, by dsimp only; decide, by scan_regs [r2, r3, r4, r27], rfl⟩
  · rv_steps 1 code ex room [one, show ((1#64 : Word) == 0#64) = false by decide]
    rv_steps 1 code ex room [r8]
    exact ⟨_, .refl, keepRegs hold (by scan_kept), rfl, by dsimp only; decide, rfl,
      by simp [put_apply]⟩

/-- An opcode that is not OP_SUCCESS: the scan goes on with the next one. -/
theorem scanOn (linked : Linked p m) (room : Room p 67520 176 0 C.sp)
    (hold : Regs C.scanning r) (own : Core.Storage m C.script C.data n)
    (read : Span p.readable C.script 32) (even : C.script.toNat % 8 = 0) (small : n ≤ 4000000)
    (value : r 10 = 0) (cur : readLE m (C.sp + 24#64) 8 = stop) :
    CheckedArrives p ⟨executeEntry + 424, r, m⟩ fun t =>
      t.pc = scanAt (readLE m (C.script + 28#64) 4) ∧ Regs C.scanning t.regs ∧
        t.regs 15 = readLE m (C.script + 28#64) 4 ∧ t.regs 14 = stop ∧ t.mem = m := by
  obtain ⟨r2, r20, r8, r23, r9⟩ := scanningRegs hold
  have r19 := (executeRegs (headRegs hold)).2.2.2.2.1
  have a28 : DataAccess p.readable (C.script + 28#64) 4 :=
    field_access read even 28#64 4 (by decide) (by decide)
  have low : (28#64 : Word).toNat = 28 := by decide
  obtain ⟨l, field, bound⟩ : ∃ l, readLE m (C.script + 28#64) 4 = word l ∧ l < 2 ^ 31 := by
    rcases own with ⟨field, -, -⟩ | ⟨field, -⟩ <;> exact ⟨_, field, by omega⟩
  have count : (word l).toNat = l := X86.Counts.value (by omega)
  rw [field]
  refine enterPiece .scan 66 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex room [value, bne, beq_self_eq_true]
  rv_steps 1 code ex room [r2, r19, r20, field, X86.Counts.signed bound, cur, low, count]
  by_cases short : l ≤ 28
  · simp only [scanAt, count, short, decide_true, ↓reduceIte]
    exact ⟨_, .refl, by dsimp only; decide, keepRegs hold (by scan_kept), rfl, rfl, rfl⟩
  · simp only [scanAt, count, short, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, .refl, by dsimp only; decide, keepRegs hold (by scan_kept), rfl, rfl, rfl⟩

/-- OP_SUCCESS without the flag that discourages it. -/
theorem scanFound (linked : Linked p m) (room : Room p 67520 176 0 C.sp)
    (hold : Regs C.scanning r) (value : r 10 = 1) (policy : C.flags &&& 524288#64 = 0)
    (first : readLE m (C.sp + 32#64) 8 = out) (last : readLE m (C.sp + 40#64) 8 = stop)
    (some : C.err ≠ 0) (own : DataAccess p.writable C.err 4) :
    CheckedArrives p ⟨executeEntry + 424, r, m⟩ fun t =>
      t.pc = executeEntry + (if stop = out then 296 else 272) ∧
        Regs (C.freeing 1 out stop) t.regs ∧ t.mem = storeLE 4 m C.err 0#64 := by
  obtain ⟨r2, r20, r8, r23, r9⟩ := scanningRegs hold
  obtain ⟨-, r3, r4, r27, r19, r24, r22, r21⟩ := executeRegs (headRegs hold)
  have present : (C.err == 0#64) = false := by simpa using some
  have off : C.flags >>> 19 &&& 1#64 = 0#64 := by bv_decide
  have whole := linked
  refine enterPiece .scan 66 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex room [value, bne, show ((1#64 : Word) == 0#64) = false by decide]
  refine enterPiece .call 122 whole (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex room [r2, r24, first, last, off, beq_self_eq_true]
  refine enterPiece .verdict 64 whole (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 2 code ex room [r21, present]
  rv_steps 1 code ex room [bne]
  by_cases none : stop = out
  · subst none
    simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rv_steps 1 code ex linked []
    exact ⟨_, .refl, by dsimp only; decide, by scan_regs [r2, r3, r4, r27], rfl⟩
  · simp only [beq_eq_false_iff_ne.mpr none, Bool.not_false, none, ↓reduceIte]
    exact ⟨_, .refl, by dsimp only; decide, by scan_regs [r2, r3, r4, r27], rfl⟩

/-- The whole script parses. The stack may have 1000 elements. -/
theorem scanSize (linked : Linked p m) (room : Room p 67520 176 0 C.sp)
    (hold : Regs C.scanning r) (few : k ≤ 8000512)
    (first : readLE m (C.sp + 32#64) 8 = out)
    (last : readLE m (C.sp + 40#64) 8 = out + word (24 * k))
    (some : C.err ≠ 0) (own : DataAccess p.writable C.err 4) :
    CheckedArrives p ⟨executeEntry + 450, r, m⟩ fun t =>
      if 1000 < k then t.pc = executeEntry + 272 ∧
        Regs (C.freeing 0 out (out + word (24 * k))) t.regs ∧ t.mem = storeLE 4 m C.err 7#64
      else t.mem = m ∧ if k = 0 then t.pc = executeEntry + 494 ∧ Regs C.main t.regs
        else t.pc = executeEntry + 250 ∧
          Regs (C.measuring out out (out + word (24 * k))) t.regs := by
  obtain ⟨r2, r3, r4, r27, r19, r24, r22, r21⟩ := executeRegs (headRegs hold)
  have present : (C.err == 0#64) = false := by simpa using some
  have low : (24000#64 : Word).toNat = 24000 := by decide
  have count : (word (24 * k)).toNat = 24 * k := X86.Counts.value (by omega)
  have whole := linked
  refine enterPiece .scan 92 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex room [r2, first, last, X86.Counts.distance, low, count]
  by_cases many : 1000 < k
  · simp only [show ¬24 * k ≤ 24000 by omega, many, decide_false, Bool.false_eq_true, ↓reduceIte]
    rv_steps 2 code ex room [r21, present] 120
    refine enterPiece .call 0 (linkedStore whole own) (by decide) fun code ex => ?_
    simp only [Piece.image] at code ex
    have differ : (out + word (24 * k) == out) = false :=
      X86.Counts.differ out (by omega) (by omega)
    rv_steps 1 code ex room [differ, bne]
    exact ⟨_, .refl, by dsimp only; decide, by scan_regs [r2, r3, r4, r27], rfl⟩
  · simp only [show 24 * k ≤ 24000 by omega, many, decide_true, ↓reduceIte]
    refine enterPiece .check 10 whole (by decide) fun code ex => ?_
    simp only [Piece.image] at code ex
    by_cases none : k = 0
    · subst none
      rv_steps 1 code ex room [Nat.mul_zero, beq_self_eq_true]
      exact ⟨_, .refl, rfl, by dsimp only; decide, keepRegs (headRegs hold) (by scan_kept)⟩
    · have differ : (out == out + word (24 * k)) = false := by
        rw [Bool.beq_comm]
        exact X86.Counts.differ out (by omega) (by omega)
      rv_steps 2 code ex room [differ, none] 28
      exact ⟨_, .refl, rfl, by dsimp only; decide, joinRegs (joinRegs (keepRegs (headRegs hold)
        (by scan_kept)) (by simp [Regs, put_apply])) (by simp [Regs, put_apply])⟩

end BtcLean.Impl.ISA.RV64.CoreWitness
