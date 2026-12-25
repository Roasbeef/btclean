import BtcLean.Impl.ISA.X86.ScriptHashTopCode
import BtcLean.Impl.ISA.X86.WitnessScriptEnter

/-!
  # The interpreter call of x86-64 ExecuteWitnessScript

  After the length test the function runs the script on its copy of the
  items. A witness script must leave exactly one element, and this element
  must be true.

  Checked claims:
  * The arguments of EvalScript are in place.
  * The tests on the result have the expected outcome and status.
-/

namespace BtcLean.Impl.ISA.X86.Witness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open Execute
open StackBlock (spots)

set_option maxRecDepth 65536

open ScriptHash (someByte zeroByte castToBool_some lastByte signByte)
open BtcLean.Script (castToBool castToBool_zero_cons)
open Interpreter (evalEntry)

variable {p : Permissions} {m : Memory} {fs sp err checker flags exec out stop data v : Word}
  {r : Nat → Word} {f : Flags} {bytes : List UInt8} {i left : Nat}

/-- The arguments of the call are in place. -/
theorem runCall (linked : Linked p m) (room : StackRoom p 67632 176 0 sp) (top : r 4 = sp)
    (frame : r 5 = sp + 144#64) (cells : Cells m sp [(0#64, 8, exec), (8#64, 8, checker),
      (24#64, 8, err), (32#64, 4, flags), (36#64, 4, 1)])
    (low : (flags.truncate 32).zeroExtend 64 = flags) :
    CheckedArrives p ⟨executeEntry + 760, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry ∧ t.fsBase = fs ∧ t.regs 4 = sp + 18446744073709551592#64 ∧
      t.regs 5 = sp + 144#64 ∧ t.regs 7 = sp + 64#64 ∧ t.regs 6 = r 14 ∧ t.regs 2 = flags ∧
      t.regs 1 = checker ∧ t.regs 8 = 1 ∧ t.regs 9 = exec ∧
      Changes (spots sp [(18446744073709551592#64, 16)]) m t.mem ∧
      Cells t.mem sp [(18446744073709551600#64, 8, err),
        (18446744073709551592#64, 8, executeEntry + 803)]) := by
  have ex := (linkedPiece linked .call).2
  replace linked := (linkedPiece linked .call).1
  simp only [Piece.image] at linked ex
  simp only [Cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true, BitVec.add_zero] at cells
  obtain ⟨c0, c8, c24, c32, c36⟩ := cells
  rw [show executeEntry + 760 = Piece.call.base + 0 by decide]
  x86_steps 1 linked ex room [top, frame, c24]
  refine ⟨⟨by stack_access room, by stack_access room⟩, ?_⟩
  replace linked := linked.afterStore 8 err
    ((room.store 18446744073709551600#64 8 (by decide)).apart ex)
  x86_steps 1 linked ex room [top, frame, c0, c8, c24, c32, c36, low]
  refine ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, frame, rfl, rfl, rfl,
    rfl, rfl, rfl, by dsimp only; spot_changes, ?_⟩
  simp only [Cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true]
  stack_reads
  exact ⟨trivial, by decide⟩

/-- The return value is tested. -/
theorem runBack {ok : Prop} [Decidable ok] (linked : Linked p m)
    (room : StackRoom p 67632 176 0 sp) (top : r 4 = sp + 18446744073709551600#64)
    (frame : r 5 = sp + 144#64) (value : r 0 = if ok then 1 else 0)
    (first : readLE m (sp + 64#64) 8 = out) (last : readLE m (sp + 72#64) 8 = stop) :
    CheckedArrives p ⟨executeEntry + 803, r, f, m, fs⟩ (fun t =>
      t.pc = executeEntry + (if ok then 825 else 413) ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧
      t.regs 5 = sp + 144#64 ∧ t.regs 12 = stop ∧ t.regs 14 = out ∧
      (ok → t.regs 15 = 1) ∧ t.mem = m) := by
  have ex := (linkedPiece linked .call).2
  replace linked := (linkedPiece linked .call).1
  simp only [Piece.image] at linked ex
  rw [show executeEntry + 803 = Piece.call.base + 43 by decide]
  by_cases yes : ok
  · simp only [yes, ↓reduceIte] at value ⊢
    have test : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64
      (BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64))))) == 0#64) = false := by
      decide
    x86_steps 1 linked ex room [top, frame, first, last, value, test, Bool.false_eq_true,
      ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, frame, rfl, rfl,
      fun _ => by
        change BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64
        decide, rfl⟩
  · simp only [yes, ↓reduceIte] at value ⊢
    have test : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64
      (BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64))))) == 0#64) = true := by
      decide
    x86_steps 1 linked ex room [top, frame, first, last, value, test, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, frame, rfl, rfl,
      False.elim, rfl⟩

/-- Exactly one element must be left. -/
theorem runCount {n : Nat} (linked : Linked p m) (room : StackRoom p 67632 176 0 sp)
    (frame : r 5 = sp + 144#64) (last : r 12 = out + word (24 * n)) (first : r 14 = out)
    (few : n ≤ 1365) (at_ : readLE m (sp + 24#64) 8 = err) (some : err ≠ 0)
    (own : UserSpan p.writable err 4) :
    CheckedArrives p ⟨executeEntry + 825, r, f, m, fs⟩ (fun t =>
      t.pc = executeEntry + (if n = 1 then 969 else 413) ∧ t.fsBase = fs ∧
      (∀ j, j ≠ 0 → t.regs j = r j) ∧ t.mem = if n = 1 then m else storeLE 4 m err 29) := by
  have ex := (linkedPiece linked .call).2
  replace linked := (linkedPiece linked .call).1
  simp only [Piece.image] at linked ex
  rw [show executeEntry + 825 = Piece.call.base + 65 by decide]
  have test : (word (24 * n) == 24#64) = decide (n = 1) := by
    rw [show (24#64 : Word) = word 24 from rfl, Counts.same (by omega) (by decide),
      decide_eq_decide]
    omega
  by_cases one : n = 1
  · x86_steps 1 linked ex room [last, first, Counts.distance, test, one, decide_true, ↓reduceIte]
    simp only [show (word (24 * 1) == 24#64) = true by decide, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, fun j n0 => by
      simp [put_apply, n0], rfl⟩
  · have there : (err == 0#64) = false := by simpa using some
    x86_steps 1 linked ex room [last, first, Counts.distance, test, one, decide_false,
      Bool.false_eq_true, ↓reduceIte]
    x86_steps 3 linked ex room [frame, at_, there, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, fun j n0 => by
      simp [put_apply, n0], rfl⟩

/-- The registers of the Boolean test. -/
def verdictRegs : List Nat := [0, 1, 2, 6, 7]

/-- The search for the first byte that is not zero. -/
private theorem verdictLoop (linked : Linked p m) (at_ : r 7 = data)
    (count : r 6 = word bytes.length) (index : r 0 = word i) (same : r 2 = word i)
    (small : bytes.length ≤ 520) (can : UserSpan p.readable data bytes.length)
    (from_ : ShaReply.argument m data (word bytes.length) = bytes)
    (more : i + left = bytes.length) (pos : 0 < left) :
    CheckedArrives p ⟨executeEntry + 1003, r, f, m, fs⟩ (fun t =>
      t.pc = executeEntry + (if castToBool (bytes.drop i) then 1025 else 1060) ∧
      t.fsBase = fs ∧ (∀ j, j ∉ verdictRegs → t.regs j = r j) ∧ t.mem = m) := by
  induction left generalizing i r f with
  | zero => omega
  | succ left hyp =>
    have lt : i < bytes.length := by omega
    have code := linkedPiece linked .verdict
    simp only [Piece.image] at code
    obtain ⟨code, ex⟩ := code
    have byte := slice_byte from_ lt
    have load : UserSpan p.readable (data + word i) 1 := can.field i 1 (by omega)
    rw [show executeEntry + 1003 = Piece.verdict.base + 34 by decide, List.drop_eq_getElem_cons lt]
    by_cases zero : bytes[i] = 0
    · have none : m (data + word i) = 0#8 := byte.trans (by rw [zero]; rfl)
      rw [zero, castToBool_zero_cons]
      x86_steps 1 code ex linked [at_, count, index, same, Btcd.RiscV.readByte, none,
        zeroByte, ↓reduceIte]
      have next : BitVec.zeroExtend 64 (BitVec.truncate 32 (word i + 1#64)) = word (i + 1) := by
        rw [show (1#64 : Word) = word 1 from rfl, Counts.add,
          Counts.low (n := i + 1) (by omega)]
      x86_steps 1 code ex linked [at_, count, index, same, next,
        Counts.value (show i + 1 < 2 ^ 64 by omega),
        Counts.value (show bytes.length < 2 ^ 64 by omega)]
      by_cases last : i + 1 < bytes.length
      · simp only [last, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨-, t, path, pc, tls, regs, same⟩ := hyp (i := i + 1)
          (r := put (put (put r 1 _) 0 _) 2 _) (f := _) at_ count rfl rfl (by omega) (by omega)
        exact ⟨by dsimp only; decide, t, path, pc, tls, fun j other => (regs j other).trans (by
          simp only [verdictRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at other
          simp [put_apply, other]), same⟩
      · simp only [last, decide_false, Bool.not_false, ↓reduceIte]
        rw [List.drop_eq_nil_of_le (by omega)]
        exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, fun j other => by
          simp only [verdictRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at other
          simp [put_apply, other], rfl⟩
    · have some : bytes[i].toBitVec ≠ 0#8 := fun eq => zero (UInt8.toBitVec_inj.mp eq)
      x86_steps 1 code ex linked [at_, count, index, same, Btcd.RiscV.readByte, byte,
        someByte some, Bool.false_eq_true, ↓reduceIte]
      x86_steps 1 code ex linked [at_, count, index, same, lastByte lt small]
      rw [castToBool_some zero]
      by_cases last : bytes.length = i + 1
      · simp only [last, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        x86_steps 1 code ex linked [signByte]
        rw [List.drop_eq_nil_of_le (by omega)]
        simp only [decide_true, Bool.true_and]
        refine ⟨?_, _, .refl, ?_, rfl, fun j other => by
          simp only [verdictRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at other
          simp [put_apply, other], rfl⟩ <;> dsimp only <;>
          generalize decide (bytes[i] = 0x80) = b <;> cases b <;> decide
      · have rest : decide (bytes.drop (i + 1) = []) = false :=
          decide_eq_false fun none => last (by
            have := List.drop_eq_nil_iff.mp none
            omega)
        simp only [last, rest, decide_false, Bool.false_and, Bool.not_false, ↓reduceIte]
        exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, fun j other => by
          simp only [verdictRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at other
          simp [put_apply, other], rfl⟩

/-- The only element is tested. -/
theorem verdictTest (linked : Linked p m) (last : r 12 = out + 24#64)
    (read : UserSpan p.readable out 24) (head : readLE m out 8 = data)
    (tail : readLE m (out + 8#64) 8 = data + word bytes.length) (small : bytes.length ≤ 520)
    (can : UserSpan p.readable data bytes.length)
    (from_ : ShaReply.argument m data (word bytes.length) = bytes) :
    CheckedArrives p ⟨executeEntry + 969, r, f, m, fs⟩ (fun t =>
      t.pc = executeEntry + (if castToBool bytes then 1025 else 1060) ∧
      t.fsBase = fs ∧ (∀ j, j ∉ verdictRegs → t.regs j = r j) ∧ t.mem = m) := by
  have whole := linked
  have ex := (linkedPiece linked .verdict).2
  replace linked := (linkedPiece linked .verdict).1
  simp only [Piece.image] at linked ex
  rw [show executeEntry + 969 = Piece.verdict.base + 0 by decide]
  have r0 : UserSpan p.readable out 8 := by simpa using read.field 0 8 (by decide)
  have r8 := read.field 8 8 (by decide)
  have below : out + 24#64 + 18446744073709551592#64 = out := by
    rw [BitVec.add_assoc]; exact BitVec.add_zero _
  have below' : out + 24#64 + 18446744073709551600#64 = out + 8#64 := by
    rw [BitVec.add_assoc]; exact congrArg (out + ·) (by decide)
  have different : (data + word bytes.length == data) = decide (bytes.length = 0) := by
    by_cases empty : bytes.length = 0
    · simp [empty, word]
    · rw [Counts.differ data (by omega) (by omega), decide_eq_false empty]
  x86_steps 1 linked ex linked [last, below, below', head, tail, Counts.distance, different]
  by_cases empty : bytes.length = 0
  · obtain rfl := List.length_eq_zero_iff.mp empty
    simp only [List.length_nil, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    x86_steps 1 linked ex linked [last]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, fun j other => by
      simp only [verdictRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at other
      simp [put_apply, other], rfl⟩
  · simp only [empty, decide_false, Bool.not_false, ↓reduceIte]
    obtain ⟨-, t, path, pc, tls, regs, same⟩ := verdictLoop (i := 0) (left := bytes.length)
      (r := put (put (put (put (put r 7 _) 6 _) 2 _) 0 _) 6 _) (f := _) whole
      rfl rfl rfl rfl small can from_ (by omega) (by omega)
    exact ⟨by dsimp only; decide, t, path, pc, tls, fun j other => (regs j other).trans (by
      simp only [verdictRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at other
      simp [put_apply, other]), same⟩

/-- A true element leads to the release of the items. -/
theorem verdictTrue (linked : Linked p m) (last : r 12 = out + 24#64) (first : r 14 = out) :
    CheckedArrives p ⟨executeEntry + 1025, r, f, m, fs⟩ (fun t =>
      t.pc = executeEntry + 421 ∧ t.fsBase = fs ∧ (∀ j, t.regs j = r j) ∧ t.mem = m) := by
  have ex := (linkedPiece linked .verdict).2
  replace linked := (linkedPiece linked .verdict).1
  simp only [Piece.image] at linked ex
  rw [show executeEntry + 1025 = Piece.verdict.base + 56 by decide]
  have test : (out + 24#64 == out) = false :=
    Counts.differ (n := 24) out (by decide) (by decide)
  x86_steps 1 linked ex linked [last, first, test, Bool.not_false, ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, fun _ => rfl, rfl⟩

/-- A false element stores the status and clears the result. -/
theorem verdictFalse (linked : Linked p m) (room : StackRoom p 67632 176 0 sp)
    (frame : r 5 = sp + 144#64) (last : r 12 = out + 24#64) (first : r 14 = out)
    (at_ : readLE m (sp + 24#64) 8 = err) (some : err ≠ 0) (own : UserSpan p.writable err 4) :
    CheckedArrives p ⟨executeEntry + 1060, r, f, m, fs⟩ (fun t =>
      t.pc = executeEntry + 421 ∧ t.fsBase = fs ∧ t.regs 15 = 0 ∧
      (∀ j, j ≠ 0 → j ≠ 15 → t.regs j = r j) ∧ t.mem = storeLE 4 m err 2) := by
  have ex := (linkedPiece linked .verdict).2
  replace linked := (linkedPiece linked .verdict).1
  simp only [Piece.image] at linked ex
  rw [show executeEntry + 1060 = Piece.verdict.base + 91 by decide]
  have there : (err == 0#64) = false := by simpa using some
  have test : (out + 24#64 == out) = false :=
    Counts.differ (n := 24) out (by decide) (by decide)
  x86_steps 3 linked ex room [frame, at_, last, first, there, test, Bool.not_false,
    Bool.false_eq_true, ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, zeroLow,
    fun j n0 n15 => by simp [put_apply, n0, n15], rfl⟩

end BtcLean.Impl.ISA.X86.Witness
