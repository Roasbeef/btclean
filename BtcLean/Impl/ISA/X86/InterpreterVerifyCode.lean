import BtcLean.Impl.ISA.SameStore
import BtcLean.Impl.ISA.X86.BooleanTest
import BtcLean.Impl.ISA.X86.InterpreterClosedWord
import BtcLean.Impl.ISA.X86.InterpreterDupCode
import BtcLean.Impl.ISA.X86.InterpreterSlice

/-!
  # The code of OP_VERIFY on x86-64

  The handler looks for the first byte of the top element that is not zero.
  A true element is removed. A false one stays, and the script fails.

  Checked claims:
  * The test agrees with the reference function `castToBool`.
  * An empty stack gives the status 17 and a false element the status 10.
  * The machine steps of the removal, up to the size check of the loop.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script (castToBool castToBool_zero_cons)

set_option maxRecDepth 65536

private def mainRaw := isa_region coreAMD64EvalScript 5049 217
private def falseRaw := isa_region coreAMD64EvalScript 10407 44
private def emptyRaw := isa_region coreAMD64EvalScript 10505 44

private def mainCode := mainRaw.val
private def falseCode := falseRaw.val
private def emptyCode := emptyRaw.val

private def mainPart : Slice := ⟨5049, mainCode, _, by decide +kernel, mainRaw.property⟩
private def falsePart : Slice := ⟨10407, falseCode, _, by decide +kernel, falseRaw.property⟩
private def emptyPart : Slice := ⟨10505, emptyCode, _, by decide +kernel, emptyRaw.property⟩

variable {p : Permissions} {m : Memory} {fs sp err altHi altLo vec out head data a : Word}
  {r : Nat → Word} {f : Flags} {count i left : Nat} {bytes : List UInt8}

/-- OP_VERIFY fails on an empty stack. -/
theorem verifyNothing (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64)
    (vecAt : readLE m (sp + 160#64) 8 = vec) (read : UserSpan p.readable vec 24)
    (first : readLE m vec 8 = out) (last : readLE m (vec + 8#64) 8 = out)
    (errAt : readLE m (sp + 152#64) 8 = err) (alt : readLE m (sp + 320#64) 8 = altLo)
    (altEnd : readLE m (sp + 328#64) 8 = altHi) (some : err ≠ 0)
    (write : UserSpan p.writable err 4) :
    CheckedArrives p ⟨evalEntry + 5049, r, f, m, fs⟩
      (FailedAt fs sp (r 12) altHi altLo (storeLE 4 m err 17)) := by
  have whole := linked
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r0 : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  have null : (err == 0#64) = false := by simpa using some
  refine enterSlice mainPart mainCode 0 linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [top, frame, vecAt, first, last, beq_self_eq_true, ↓reduceIte]
  refine enterSlice emptyPart emptyCode 0 whole rfl (by decide) fun code ex => ?_
  x86_steps 3 code ex room [top, frame, errAt, alt, altEnd, null, Bool.false_eq_true, ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl, rfl, rfl,
    rfl, rfl⟩

/-- A false element stays on the stack and the script fails. -/
theorem verifyFalse (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64)
    (errAt : readLE m (sp + 152#64) 8 = err) (alt : readLE m (sp + 320#64) 8 = altLo)
    (altEnd : readLE m (sp + 328#64) 8 = altHi) (some : err ≠ 0)
    (write : UserSpan p.writable err 4) :
    CheckedArrives p ⟨evalEntry + 10407, r, f, m, fs⟩
      (FailedAt fs sp (r 12) altHi altLo (storeLE 4 m err 10)) := by
  have null : (err == 0#64) = false := by simpa using some
  refine enterSlice falsePart falseCode 0 linked rfl (by decide) fun code ex => ?_
  x86_steps 3 code ex room [top, frame, errAt, alt, altEnd, null, Bool.false_eq_true, ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl, rfl, rfl,
    rfl, rfl⟩

/-- The registers that the test uses. -/
def verifyRegs : List Nat := [0, 1, 2, 3, 6, 7, 8, 9]

/-- The search for the first byte that is not zero. -/
private theorem verifyLoop (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (frame : r 5 = sp + 1840#64) (at_ : r 8 = data) (size : r 6 = word bytes.length)
    (index : r 0 = word i) (same : r 2 = word i) (hold : r 3 = vec)
    (cell : readLE m (sp + 160#64) 8 = vec) (small : bytes.length ≤ 520)
    (can : UserSpan p.readable data bytes.length)
    (from_ : ShaReply.argument m data (word bytes.length) = bytes)
    (more : i + left = bytes.length) (pos : 0 < left) :
    CheckedArrives p ⟨evalEntry + 5143, r, f, m, fs⟩ (fun t =>
      t.pc = (if castToBool (bytes.drop i) then evalEntry + 5177 else evalEntry + 10407) ∧
      t.fsBase = fs ∧ (∀ j, j ≠ 0 → j ≠ 1 → j ≠ 2 → j ≠ 6 → t.regs j = r j) ∧ t.mem = m) := by
  induction left generalizing i r f with
  | zero => omega
  | succ left hyp =>
    have lt : i < bytes.length := by omega
    have byte := slice_byte from_ lt
    have load : UserSpan p.readable (data + word i) 1 := can.field i 1 (by omega)
    refine enterSlice mainPart mainCode 94 linked rfl (by decide) fun code ex => ?_
    rw [List.drop_eq_getElem_cons lt]
    by_cases zero : bytes[i] = 0
    · have none : m (data + word i) = 0#8 := byte.trans (by rw [zero]; rfl)
      rw [zero, castToBool_zero_cons]
      x86_steps 1 code ex room [frame, at_, size, index, same, hold, Btcd.RiscV.readByte, none,
        zeroByte, ↓reduceIte]
      have next : BitVec.zeroExtend 64 (BitVec.truncate 32 (word i + 1#64)) = word (i + 1) := by
        rw [show (1#64 : Word) = word 1 from rfl, Counts.add,
          Counts.low (n := i + 1) (by omega)]
      x86_steps 1 code ex room [frame, at_, size, index, same, hold, next,
        Counts.value (show i + 1 < 2 ^ 64 by omega),
        Counts.value (show bytes.length < 2 ^ 64 by omega)]
      by_cases last : i + 1 < bytes.length
      · simp only [last, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨-, t, path, pc, tls, regs, same⟩ := hyp (i := i + 1)
          (r := put (put (put r 1 _) 0 _) 2 _) (f := _) frame at_ size rfl rfl hold
          (by omega) (by omega)
        exact ⟨by dsimp only; decide, t, path, pc, tls, fun j n0 n1 n2 n6 =>
          (regs j n0 n1 n2 n6).trans (by simp [put_apply, n0, n1, n2]), same⟩
      · simp only [last, decide_false, Bool.not_false, ↓reduceIte]
        rw [List.drop_eq_nil_of_le (by omega)]
        exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl,
          fun j n0 n1 n2 _ => by simp [put_apply, n0, n1, n2], rfl⟩
    · have some : bytes[i].toBitVec ≠ 0#8 := fun eq => zero (UInt8.toBitVec_inj.mp eq)
      x86_steps 1 code ex room [frame, at_, size, index, same, hold, Btcd.RiscV.readByte, byte,
        someByte some, Bool.false_eq_true, ↓reduceIte]
      x86_steps 1 code ex room [frame, at_, size, index, same, hold, store_same cell,
        lastByte lt small]
      have rest : decide (bytes.length = i + 1) = decide (bytes.drop (i + 1) = []) := by
        rw [decide_eq_decide, List.drop_eq_nil_iff]
        omega
      rw [castToBool_some zero, ← rest]
      have ends := lastByte lt small
      by_cases last : bytes.length = i + 1
      · rw [show decide (bytes.length = i + 1) = true from decide_eq_true last] at ends ⊢
        x86_steps 1 code ex room [frame, at_, size, index, ends, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte]
        x86_steps 1 code ex room [frame, at_, size, index, signByte]
        refine ⟨?_, _, .refl, ?_, rfl, fun j n0 n1 n2 n6 => by simp [put_apply, n1, n6], rfl⟩ <;>
          (dsimp only; generalize decide (bytes[i] = 0x80) = b; cases b <;> decide)
      · rw [show decide (bytes.length = i + 1) = false from decide_eq_false last] at ends ⊢
        x86_steps 1 code ex room [frame, at_, size, index, ends, Bool.not_false, ↓reduceIte]
        exact ⟨by dsimp only; decide, _, .refl, by rw [Bool.false_and]; dsimp only; decide, rfl,
          fun j n0 n1 n2 n6 => by simp [put_apply, n1, n6], rfl⟩

/-- The top element is tested. -/
theorem verifyEnter (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (frame : r 5 = sp + 1840#64)
    (vecAt : readLE m (sp + 160#64) 8 = vec) (read : UserSpan p.readable vec 24)
    (first : readLE m vec 8 = out) (last : readLE m (vec + 8#64) 8 = head + 24#64)
    (at_ : head = out + word (24 * count)) (few : count ≤ 8000511)
    (source : UserSpan p.readable head 24) (begin_ : readLE m head 8 = data)
    (end_ : readLE m (head + 8#64) 8 = data + word bytes.length) (small : bytes.length ≤ 520)
    (can : UserSpan p.readable data bytes.length)
    (from_ : ShaReply.argument m data (word bytes.length) = bytes) :
    CheckedArrives p ⟨evalEntry + 5049, r, f, m, fs⟩ (fun t =>
      t.pc = (if castToBool bytes then evalEntry + 5177 else evalEntry + 10407) ∧
      t.fsBase = fs ∧ (∀ j ∉ verifyRegs, t.regs j = r j) ∧ t.regs 7 = out ∧
      t.regs 9 = head + 24#64 ∧ t.mem = m) := by
  have whole := linked
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r0 : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  have s8 : UserSpan p.readable (head + 8#64) 8 := source.field 8 8 (by decide)
  have s0 : UserSpan p.readable head 8 := by simpa using source.field 0 8 (by decide)
  obtain ⟨some, other, -⟩ := end_differs at_ few
  have some' : (out == head + 24#64) = false := by rw [Bool.beq_comm]; exact some
  refine enterSlice mainPart mainCode 0 linked rfl (by decide) fun code ex => ?_
  x86_steps 3 code ex room [frame, vecAt, first, last, some', other, end_cancels, begin_, end_,
    Counts.span, Counts.distance, Bool.false_eq_true, ↓reduceIte] 94
  by_cases none : bytes = []
  · subst none
    have zero : (data + word ([] : List UInt8).length == data) = true := by simp [word]
    simp only [zero, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, fun j other => by
      simp only [verifyRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at other
      simp [put_apply, other], rfl, rfl, rfl⟩
  · have pos := List.length_pos_of_ne_nil none
    have some := Counts.differ data (n := bytes.length) pos (by omega)
    simp only [some, Bool.false_eq_true, ↓reduceIte]
    x86_steps 1 code ex room [frame, vecAt] 94
    generalize regs : put _ _ _ = q
    have old (j : Nat) (other : j ∉ verifyRegs) : q j = r j := by
      simp only [verifyRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at other
      simp [← regs, put_apply, other]
    have reg (j : Nat) (v : Word) (at_ : put _ _ _ j = v) : q j = v := regs ▸ at_
    obtain ⟨-, t, path, pc, tls, kept, same⟩ := verifyLoop (i := 0) (left := bytes.length)
      (r := q) (f := _) whole room ((old 5 (by decide)).trans frame) (reg 8 _ rfl) (reg 6 _ rfl)
      (reg 0 _ rfl) (reg 2 _ rfl) (reg 3 _ rfl) vecAt small can from_ (by omega) pos
    exact ⟨by dsimp only; decide, t, path, pc, tls, fun j other => (kept j
      (by rintro rfl; exact other (by decide)) (by rintro rfl; exact other (by decide))
      (by rintro rfl; exact other (by decide)) (by rintro rfl; exact other (by decide))).trans
        (old j other), (kept 7 (by decide) (by decide) (by decide) (by decide)).trans
        (reg 7 _ rfl), (kept 9 (by decide) (by decide) (by decide) (by decide)).trans
        (reg 9 _ rfl), same⟩

/-- The end of the stack moves back by one header. The element is not empty,
so its block needs a release. -/
theorem verifyDrop {c : Nat} (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (vecAt : readLE m (sp + 160#64) 8 = vec)
    (writeVec : UserSpan p.writable vec 24) (ended : r 9 = head + 24#64) (start : r 7 = out)
    (source : UserSpan p.readable head 24) (apart : Apart (vec, 24) (head, 24))
    (begin_ : readLE m head 8 = a) (stop_ : readLE m (head + 16#64) 8 = a + word c) :
    CheckedArrives p ⟨evalEntry + 5177, r, f, m, fs⟩ (fun t => ∃ heap,
      Changes [(vec + 8#64, 8)] m heap ∧ readLE heap (vec + 8#64) 8 = head ∧
      if a = 0 then (t.pc = evalEntry + 5223 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧
        t.regs 5 = r 5 ∧ t.regs 12 = r 12 ∧ t.regs 0 = head ∧ t.regs 7 = out) ∧ t.mem = heap
      else Calling sp fs (put r 3 vec) heap (HeapService.delete).base (evalEntry + 5216) t ∧
        t.regs 7 = a ∧ t.regs 6 = word c) := by
  have w8 : UserSpan p.writable (vec + 8#64) 8 := writeVec.field 8 8 (by decide)
  have s16 : UserSpan p.readable (head + 16#64) 8 := source.field 16 8 (by decide)
  have s0 : UserSpan p.readable head 8 := by simpa using source.field 0 8 (by decide)
  have gap : DisjointRead (vec + 8#64) 8 (head + 16#64) 8 :=
    ((show DisjointRead vec 24 head 24 from apart.reads).storeField 8 8 (by decide)).field 16 8
      (by decide)
  have built : Changes [(vec + 8#64, 8)] m (storeLE 8 m (vec + 8#64) head) := storeLE_changes
  refine enterSlice mainPart mainCode 128 linked rfl (by decide) fun code ex => ?_
  x86_steps 2 code ex room [top, frame, vecAt, ended, begin_] 174
  by_cases none : a = 0#64
  · subst none
    simp only [beq_self_eq_true, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, _, built, StackReads.eight _ _ _,
      ⟨by dsimp only; decide, rfl, top, frame, rfl, rfl, start⟩, rfl⟩
  · have some' : (a == 0#64) = false := by simpa using none
    simp only [some', Bool.false_eq_true, ↓reduceIte]
    x86_steps 1 code ex room [top, ended, gap.read_store, stop_, Counts.span, Counts.distance]
    refine ⟨by dsimp only; decide, _, .refl, _, built, StackReads.eight _ _ _, ?_⟩
    rw [ite_eq_right (show ¬a = 0#64 from none)]
    exact ⟨⟨by dsimp only [HeapService.base]; decide, rfl, by rw [linkSlot_eq]; rfl,
      by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩, rfl, rfl⟩

/-- Both ends of the stack are read again after the release. -/
theorem verifyRemoved (linked : Linked p m) (at_ : r 3 = vec) (read : UserSpan p.readable vec 24)
    (first : readLE m vec 8 = out) (last : readLE m (vec + 8#64) 8 = head) :
    CheckedArrives p ⟨evalEntry + 5216, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 5223 ∧ t.fsBase = fs ∧ (∀ i, i ≠ 0 → i ≠ 7 → t.regs i = r i) ∧
      t.regs 0 = head ∧ t.regs 7 = out ∧ t.mem = m) := by
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r0 : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  refine enterSlice mainPart mainCode 167 linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex linked [at_, first, last] 174
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl,
    fun i n0 n7 => by simp [put_apply, n0, n7], rfl, rfl, rfl⟩

/-- The elements that are left are counted. -/
theorem verifyCount (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (frame : r 5 = sp + 1840#64) (from_ : r 7 = out) (ended : r 0 = out + word (24 * count))
    (small : count ≤ 8000512) (alt : readLE m (sp + 320#64) 8 = altLo)
    (altEnd : readLE m (sp + 328#64) 8 = altHi) :
    CheckedArrives p ⟨evalEntry + 5223, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 684 ∧ t.fsBase = fs ∧ t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧
      t.regs 12 = r 12 ∧ t.regs 13 = altHi ∧ t.regs 15 = altLo ∧ t.regs 2 = word count ∧
      t.mem = m) := by
  have headers := headerCount (out := out) small
  refine enterSlice mainPart mainCode 174 linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [frame, from_, ended, alt, altEnd, headers]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, frame, rfl, rfl, rfl,
    rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Interpreter
