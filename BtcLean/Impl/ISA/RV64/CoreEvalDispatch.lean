import BtcLean.Impl.ISA.Dispatch
import BtcLean.Impl.ISA.RV64.CoreEvalClassify
import BtcLean.Impl.ISA.RV64.CoreEvalSlice
import BtcLean.Impl.ISA.RV64.CoreEvalTarget
import BtcLean.Script.Interpreter.Opcode

/-!
  # From a checked token to the handler on RV64

  After the count of the opcode EvalScript rejects the disabled opcodes. A
  tapscript comes here without a count and with every opcode. In a branch
  that is executed every other opcode goes to its handler. In a branch that
  is not executed only the conditional opcodes do. All others go to the end
  of the loop. OP_CODESEPARATOR has a test and a jump of its own.

  Checked claims:
  * `jumpTable`: the jump through the table leads to the listed handler.
  * `jumpUncounted`, `skipUncounted`: the two outcomes for an opcode that is
    not counted.
  * `counting`: a count below the limit is accepted.
  * `jumpLive`, `jumpConditional`, `jumpSkipped`, `jumpDisabled`: these are
    the outcomes after the count. Only OP_CODESEPARATOR has a test of its
    own.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (Opcode)
open CoreSpend

set_option maxRecDepth 65536

private def branchRaw := isa_region coreRV64EvalScript 15438 42

private def branchCode := branchRaw.val

private def branchSlice : Slice :=
  ⟨15438, branchCode, by decide +kernel, _, by decide +kernel, branchRaw.property⟩

variable {p : Permissions} {m : Memory} {sp err altHi altLo vec out c : Word} {r : Nat → Word}
  {op count n : Nat}

/-- The machine has moved to `pc` with the opcode in X11 and X12. -/
def Moved (r : Nat → Word) (m : Memory) (op : Nat) (pc : Word) (t : State) : Prop :=
  t.pc = pc ∧ (∀ j ∈ evalKept, t.regs j = r j) ∧ t.regs 11 = word op ∧ t.regs 12 = word op ∧
    t.regs 8 = 1 ∧ t.mem = m

/-- The distance to the first disabled opcode. -/
private def distance (op : Nat) : Word :=
  BitVec.signExtend 64 (BitVec.truncate 32 (word op + 18446744073709551490#64))

/-- The distance is small between the first and the last of them. -/
private theorem distance_small : ∀ op < 154, 126 ≤ op → ¬27 < (distance op).toNat := by
  decide +kernel

/-- It is large for the other opcodes. -/
private theorem distance_large : ∀ op < 256, ¬(126 ≤ op ∧ op ≤ 153) →
    27 < (distance op).toNat := by
  decide +kernel

/-- The bit of the mask is set for the enabled opcodes in this range. -/
private theorem mask_bit : ∀ op < 154, 126 ≤ op →
    ((18446744073449405968#64 : Word).sshiftRight (distance op &&& 63#64).toNat &&& 1#64 == 0#64) =
      decide (op ∈ Opcode.disabledBytes) := by
  decide +kernel

/-- No disabled opcode is outside of the range. -/
private theorem disabled_listed : ∀ op ∈ Opcode.disabledBytes, 126 ≤ op ∧ op ≤ 153 := by decide

/-- The distance to the first conditional opcode. -/
private def branching (op : Nat) : Word :=
  BitVec.signExtend 64 (BitVec.truncate 32 (word op + 18446744073709551517#64))

/-- It is small for the conditional opcodes only. -/
private theorem branching_far : ∀ op < 256,
    (5 < (branching op).toNat ↔ ¬(0x63 ≤ op ∧ op ≤ 0x68)) := by
  decide +kernel

/-- The number of an entry of the table. -/
private theorem entry_word (big : 79 ≤ op) (byte : op < 256) :
    BitVec.signExtend 64 (BitVec.truncate 32 (word op + 18446744073709551537#64)) =
      word (op - 79) := by
  obtain ⟨i, rfl⟩ : ∃ i, op = i + 79 := ⟨op - 79, by omega⟩
  rw [← X86.Counts.add, BitVec.add_assoc, show word 79 + 18446744073709551537#64 = 0#64 from rfl,
    BitVec.add_zero, X86.Counts.signed (by omega), Nat.add_sub_cancel]

/-- Its offset in the table. -/
private theorem entry_place (byte : op < 256) :
    word op <<< 32 >>> 30 = BitVec.ofNat 64 (4 * op) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, X86.Counts.value (by omega),
    BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

/-- Every handler starts at an even address. -/
private theorem target_even : ∀ i < 108, (evalEntry + BitVec.ofNat 64 (handlerPlace (79 + i))) &&&
    ~~~1#64 = evalEntry + BitVec.ofNat 64 (handlerPlace (79 + i)) := by
  decide +kernel

/-- An opcode behind the table has no handler. -/
private theorem behind : ∀ op < 256, 186 < op → handlerPlace op = 840 := by decide +kernel

/-- An entry of the table can be read, and it leads to the handler. -/
private theorem entry_read (big : 79 ≤ op) (byte : op ≤ 186)
    (table : Mapped coreRV64EvalDispatchBase coreRV64EvalDispatch m)
    (read : Span p.readable coreRV64EvalDispatchBase 432) :
    DataAccess p.readable (BitVec.ofNat 64 (4 * (op - 79)) + (Piece.loop.base + 3563688#64)) 4 ∧
      (((readLE m (BitVec.ofNat 64 (4 * (op - 79)) + (Piece.loop.base + 3563688#64)) 4).truncate
        32).signExtend 64 + (Piece.loop.base + 3563688#64)) &&& ~~~1#64 =
        evalEntry + BitVec.ofNat 64 (handlerPlace op) := by
  obtain ⟨i, rfl⟩ : ∃ i, op = 79 + i := ⟨op - 79, by omega⟩
  rw [show 79 + i - 79 = i by omega,
    show Piece.loop.base + 3563688#64 = coreRV64EvalDispatchBase by decide, BitVec.add_comm
      (BitVec.ofNat 64 (4 * i)), dispatch_offset table (by decide +kernel)
        (show 4 * i + 4 ≤ 432 by omega)]
  refine ⟨⟨?_, read.field (4 * i) 4 (by omega)⟩, ?_⟩
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      show coreRV64EvalDispatchBase.toNat = 10154468 from rfl]
    omega
  · have := target_table i (by omega)
    rw [tableOffset] at this
    rw [this, target_even i (by omega)]

/-- The jump through the table. -/
theorem jumpTable (linked : Linked p m)
    (table : Mapped coreRV64EvalDispatchBase coreRV64EvalDispatch m)
    (read : Span p.readable coreRV64EvalDispatchBase 432) (code : r 11 = word op)
    (big : 79 ≤ op) (byte : op < 256) (sign : r 12 = word op) (one : r 8 = 1)
    {q : Nat → Word} (same : ∀ j ∈ evalKept, r j = q j) :
    CheckedArrives p ⟨evalEntry + 1322, r, m⟩
      (Moved q m op (evalEntry + BitVec.ofNat 64 (handlerPlace op))) := by
  have ex := (linked.piece .loop).2
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 1322 = Piece.loop.base + 1086 by decide]
  have kept (t : Nat → Word) (h : ∀ j ∈ evalKept, t j = r j) : ∀ j ∈ evalKept, t j = q j :=
    fun j mem => (h j mem).trans (same j mem)
  by_cases far : 186 < op
  · rv_steps 1 linked ex linked [code, entry_word big (by omega),
      X86.Counts.signed (n := op - 79) (by omega),
      X86.Counts.value (n := op - 79) (by omega), show 107 < op - 79 by omega]
    exact ⟨_, .refl, by rw [behind op byte far]; dsimp only; decide,
      kept _ (by simp [evalKept, put_apply]), code, sign, one, rfl⟩
  · rv_steps 2 linked ex linked [code, entry_word big (by omega),
      X86.Counts.signed (n := op - 79) (by omega),
      X86.Counts.value (n := op - 79) (by omega), show ¬107 < op - 79 by omega,
      entry_place (op := op - 79) (by omega)]
    obtain ⟨access, place⟩ := entry_read big (by omega) table read
    exact ⟨access, _, .refl, place, kept _ (by simp [evalKept, put_apply]), code, sign, one, rfl⟩

/-- An opcode up to 96 in a branch that runs goes to its handler. -/
theorem jumpUncounted (linked : Linked p m) (room : Room p 65776 1744 0 sp)
    (table : Mapped coreRV64EvalDispatchBase coreRV64EvalDispatch m)
    (read : Span p.readable coreRV64EvalDispatchBase 432) (top : r 2 = sp)
    (code : r 11 = word op) (again : r 15 = word op) (low : op ≤ 96) (one : r 8 = 1)
    (closed : r 24 = 18446744073709551615#64) (minimal : readLE m (sp + 112#64) 8 = 0) :
    CheckedArrives p ⟨evalEntry + 828, r, m⟩
      (Moved r m op (evalEntry + BitVec.ofNat 64 (handlerPlace op))) := by
  have whole := linked
  have ex := (linked.piece .loop).2
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 828 = Piece.loop.base + 592 by decide]
  by_cases push : op ≤ 78
  · rv_steps 4 linked ex room [top, code, again, closed, bne, minimal,
      signedNonneg (n := op) (by omega), signedOver (n := op) (k := 78) (by omega) (by decide),
      show ¬78 < op by omega, beq_self_eq_true] 928
    exact ⟨_, .refl, by rw [handlerPlace_push push]; dsimp only; decide,
      by simp [evalKept, put_apply], code, rfl, one, rfl⟩
  · rv_steps 3 linked ex room [top, code, again, closed, bne,
      signedNonneg (n := op) (by omega), signedOver (n := op) (k := 78) (by omega) (by decide),
      show 78 < op by omega, beq_self_eq_true] 1086
    rw [show Piece.loop.base + 1086#64 = evalEntry + 1322 by decide]
    exact jumpTable whole table read (by exact code) (by omega) (by omega) (by rfl) (by exact one)
      (by simp [evalKept, put_apply])

/-- In a branch that does not run it goes to the end of the loop. -/
theorem skipUncounted (linked : Linked p m) (closed : r 24 = c)
    (test : (c == 18446744073709551615#64) = false) :
    CheckedArrives p ⟨evalEntry + 828, r, m⟩ (fun t =>
      t.pc = evalEntry + 460 ∧ (∀ j ∈ evalKept, t.regs j = r j) ∧ t.mem = m) := by
  have ex := (linked.piece .loop).2
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 828 = Piece.loop.base + 592 by decide]
  rv_steps 1 linked ex linked [closed, bne, test] 224
  exact ⟨_, .refl, by dsimp only; decide, by simp [evalKept, put_apply], rfl⟩

/-- The count is below the limit. -/
theorem counting (linked : Linked p m) (counted : r 14 = word count) (few : count ≤ 201) :
    CheckedArrives p ⟨evalEntry + 734, r, m⟩ (fun t =>
      t.pc = evalEntry + 432 ∧ (∀ j ∈ evalKept, t.regs j = r j) ∧ t.regs 11 = r 11 ∧
      t.regs 8 = r 8 ∧ t.mem = m) := by
  have ex := (linked.piece .loop).2
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 734 = Piece.loop.base + 498 by decide]
  rv_steps 1 linked ex linked [counted,
    signedUpTo (n := count) (k := 201) (by omega) (by decide), few] 196
  exact ⟨_, .refl, by dsimp only; decide, by simp [evalKept, put_apply], rfl, rfl, rfl⟩

/-- An opcode in a branch that runs goes to its handler. -/
theorem jumpLive (linked : Linked p m) (room : Room p 65776 1744 0 sp)
    (table : Mapped coreRV64EvalDispatchBase coreRV64EvalDispatch m)
    (read : Span p.readable coreRV64EvalDispatchBase 432)
    (top : r 2 = sp) (code : r 11 = word op) (byte : op < 256)
    (enabled : op ∉ Opcode.disabledBytes) (other : op ≠ 171) (one : r 8 = 1)
    (closed : r 24 = 18446744073709551615#64) (minimal : readLE m (sp + 112#64) 8 = 0)
    (mask : readLE m (sp + 64#64) 8 = 18446744073449405968#64) :
    CheckedArrives p ⟨evalEntry + 432, r, m⟩
      (Moved r m op (evalEntry + BitVec.ofNat 64 (handlerPlace op))) := by
  have whole := linked
  have ex := (linked.piece .loop).2
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 432 = Piece.loop.base + 196 by decide]
  have fold : BitVec.signExtend 64 (BitVec.truncate 32 (word op + 18446744073709551490#64)) =
    distance op := rfl
  by_cases listed : 126 ≤ op ∧ op ≤ 153
  · rv_steps 3 linked ex room [top, code, closed, fold,
      distance_small op (by omega) listed.1, mask, mask_bit op (by omega) listed.1, enabled,
      bne, beq_self_eq_true] 1086
    rv_steps 1 linked ex room [code, X86.Counts.signed (n := op) (by omega)] 1086
    rw [show Piece.loop.base + 1086#64 = evalEntry + 1322 by decide]
    exact jumpTable whole table read (by exact code) (by omega) byte (by rfl) (by exact one)
      (by simp [evalKept, put_apply])
  · have not171 : (word op == 171#64) = false := by
      rw [show (171#64 : Word) = word 171 from rfl, X86.Counts.same (by omega) (by decide)]
      simpa using other
    rv_steps 3 linked ex room [top, code, closed, fold,
      distance_large op (by omega) listed, not171, bne, beq_self_eq_true] 1086
    refine enterSlice branchSlice branchCode 0 whole rfl (by decide) fun code2 ex2 => ?_
    rv_steps 2 code2 ex2 room [code, closed, bne, beq_self_eq_true,
      X86.Counts.signed (n := op) (by omega)]
    refine enterPiece .loop 598 whole (by decide) fun code3 ex3 => ?_
    simp only [Piece.image] at code3 ex3
    by_cases push : op ≤ 78
    · rv_steps 3 code3 ex3 room [top, minimal, signedNonneg (n := op) (by omega),
        signedOver (n := op) (k := 78) (by omega) (by decide), show ¬78 < op by omega,
        beq_self_eq_true] 928
      exact ⟨_, .refl, by rw [handlerPlace_push push]; dsimp only; decide,
        by simp [evalKept, put_apply], code, rfl, one, rfl⟩
    · rv_steps 2 code3 ex3 room [signedNonneg (n := op) (by omega),
        signedOver (n := op) (k := 78) (by omega) (by decide), show 78 < op by omega] 1086
      rw [show Piece.loop.base + 1086#64 = evalEntry + 1322 by decide]
      exact jumpTable whole table read (by exact code) (by omega) byte (by rfl) (by exact one)
        (by simp [evalKept, put_apply])

/-- A conditional opcode also does so in a branch that does not run. -/
theorem jumpConditional (linked : Linked p m)
    (table : Mapped coreRV64EvalDispatchBase coreRV64EvalDispatch m)
    (read : Span p.readable coreRV64EvalDispatchBase 432)
    (code : r 11 = word op) (cond : 0x63 ≤ op ∧ op ≤ 0x68) (one : r 8 = 1)
    (closed : r 24 = c) (test : (c == 18446744073709551615#64) = false) :
    CheckedArrives p ⟨evalEntry + 432, r, m⟩
      (Moved r m op (evalEntry + BitVec.ofNat 64 (handlerPlace op))) := by
  have whole := linked
  have ex := (linked.piece .loop).2
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 432 = Piece.loop.base + 196 by decide]
  have fold : BitVec.signExtend 64 (BitVec.truncate 32 (word op + 18446744073709551490#64)) =
    distance op := rfl
  have near : ¬5 < (branching op).toNat := by
    rw [branching_far op (by omega)]
    exact not_not.mpr cond
  have fold2 : BitVec.signExtend 64 (BitVec.truncate 32 (word op + 18446744073709551517#64)) =
    branching op := rfl
  have not171 : (word op == 171#64) = false := by
    rw [show (171#64 : Word) = word 171 from rfl, X86.Counts.same (by omega) (by decide)]
    simp only [decide_eq_false_iff_not]
    omega
  rv_steps 3 linked ex linked [code, closed, fold,
    distance_large op (by omega) (by omega), not171, bne] 1086
  refine enterSlice branchSlice branchCode 0 whole rfl (by decide) fun code2 ex2 => ?_
  rv_steps 3 code2 ex2 linked [code, closed, bne, test, fold2, near,
    X86.Counts.signed (n := op) (by omega)]
  rw [show branchSlice.base + 18446744073709537500#64 = evalEntry + 1322 by decide]
  exact jumpTable whole table read (by exact code) (by omega) (by omega) (by rfl) (by exact one)
    (by simp [evalKept, put_apply])

/-- Every other enabled opcode is skipped in a branch that does not run. -/
theorem jumpSkipped (linked : Linked p m) (room : Room p 65776 1744 0 sp)
    (top : r 2 = sp) (code : r 11 = word op) (byte : op < 256)
    (cond : ¬(0x63 ≤ op ∧ op ≤ 0x68)) (enabled : op ∉ Opcode.disabledBytes) (other : op ≠ 171)
    (closed : r 24 = c) (test : (c == 18446744073709551615#64) = false)
    (mask : readLE m (sp + 64#64) 8 = 18446744073449405968#64) :
    CheckedArrives p ⟨evalEntry + 432, r, m⟩ (fun t =>
      t.pc = evalEntry + 460 ∧ (∀ j ∈ evalKept, t.regs j = r j) ∧ t.mem = m) := by
  have whole := linked
  have ex := (linked.piece .loop).2
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 432 = Piece.loop.base + 196 by decide]
  have fold : BitVec.signExtend 64 (BitVec.truncate 32 (word op + 18446744073709551490#64)) =
    distance op := rfl
  by_cases listed : 126 ≤ op ∧ op ≤ 153
  · rv_steps 3 linked ex room [top, code, closed, test, fold,
      distance_small op (by omega) listed.1, mask, mask_bit op (by omega) listed.1, enabled,
      bne] 224
    exact ⟨_, .refl, by dsimp only; decide, by simp [evalKept, put_apply], rfl⟩
  · have not171 : (word op == 171#64) = false := by
      rw [show (171#64 : Word) = word 171 from rfl, X86.Counts.same (by omega) (by decide)]
      simpa using other
    have far : 5 < (branching op).toNat := (branching_far op byte).mpr cond
    have fold2 : BitVec.signExtend 64 (BitVec.truncate 32 (word op + 18446744073709551517#64)) =
      branching op := rfl
    rv_steps 3 linked ex room [top, code, closed, fold,
      distance_large op (by omega) listed, not171, bne] 1086
    refine enterSlice branchSlice branchCode 0 whole rfl (by decide) fun code2 ex2 => ?_
    rv_steps 3 code2 ex2 room [code, closed, bne, test, fold2, far,
      X86.Counts.signed (n := op) (by omega)]
    exact ⟨_, .refl, by dsimp only; decide, by simp [evalKept, put_apply], rfl⟩

/-- A disabled opcode leaves the loop. -/
theorem jumpDisabled (linked : Linked p m) (room : Room p 65776 1744 0 sp)
    (top : r 2 = sp) (code : r 11 = word op) (off : op ∈ Opcode.disabledBytes)
    (mask : readLE m (sp + 64#64) 8 = 18446744073449405968#64) (errAt : r 19 = err)
    (first : readLE m (sp + 336#64) 8 = altLo) (last : readLE m (sp + 344#64) 8 = altHi)
    (some : err ≠ 0) (write : DataAccess p.writable err 4) :
    CheckedArrives p ⟨evalEntry + 432, r, m⟩ (FailedAt r altHi altLo (storeLE 4 m err 16)) := by
  have ex := (linked.piece .loop).2
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 432 = Piece.loop.base + 196 by decide]
  have fold : BitVec.signExtend 64 (BitVec.truncate 32 (word op + 18446744073709551490#64)) =
    distance op := rfl
  have listed := disabled_listed op off
  have null : (err == 0#64) = false := by simpa using some
  rv_steps 5 linked ex room [top, code, errAt, first, last, null, fold,
    distance_small op (by omega) listed.1, mask, mask_bit op (by omega) listed.1, off] 302
  exact ⟨_, .refl, by dsimp only; decide, by simp [put_apply], rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.CoreEval
