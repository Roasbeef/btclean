import BtcLean.Impl.ISA.X86.CheckSigFrame
import BtcLean.Impl.ISA.X86.InterpreterEqualCode

/-!
  # The code of CHECKSIG on x86-64

  The handler passes both operands to EvalChecksig. After an accepted
  signature encoding it removes them. A rejected one ends the script with
  the status that EvalChecksig has set.

  Checked claims:
  * The machine steps up to the call and of the two removals.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs sp vec out a head altHi altLo : Word} {r : Nat → Word}
  {f : Flags} {count : Nat}

/-- The frame slots that the call uses, with its four stack arguments. -/
def checkSlots : List (Word × Nat) :=
  [(56#64, 8), (178#64, 1), (18446744073709551584#64, 32)]

/-- The lower half of a word. -/
theorem low_half (m : Memory) (a : Word) :
    readLE m a 4 = ((readLE m a 8).truncate 32).zeroExtend 64 := by
  simp only [readLE]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases small : i < 32 <;> simp (disch := omega)

/-- The arguments are loaded and pushed. -/
private theorem checkPass {data stop flags err version checker exec span : Word}
    (linked : Linked p m)
    (room : StackRoom p 65760 1856 0 sp) (top : r 4 = sp) (frame : r 5 = sp + 1840#64)
    (span_ : r 0 = span) (start : r 1 = out)
    (h48 : out + (span + 18446744073709551568#64) = head)
    (h24 : out + (span + 18446744073709551592#64) = head + 24#64)
    (dataAt : readLE m (sp + 88#64) 8 = data) (stopAt : readLE m (sp + 144#64) 8 = stop)
    (flagsAt : readLE m (sp + 104#64) 4 = flags) (errAt : readLE m (sp + 152#64) 8 = err)
    (versionAt : readLE m (sp + 168#64) 4 = version)
    (checkerAt : readLE m (sp + 72#64) 8 = checker) (execAt : readLE m (sp + 80#64) 8 = exec) :
    CheckedArrives p ⟨evalEntry + 13627, r, f, m, fs⟩ (fun t => ∃ heap,
      Changes (spots sp checkSlots) m heap ∧
      Calling (sp - 32#64) fs r heap coreAMD64EvalCheckSigBase (evalEntry + 13704) t ∧
      t.regs 7 = head ∧ t.regs 6 = head + 24#64 ∧ t.regs 2 = data ∧ t.regs 1 = stop ∧
      t.regs 9 = (flags.truncate 32).zeroExtend 64 ∧
      readLE t.mem (sp - 32#64) 8 = checker ∧
      readLE t.mem (sp - 24#64) 4 = (version.truncate 32).zeroExtend 64 ∧
      readLE t.mem (sp - 16#64) 8 = err ∧
      readLE t.mem (sp - 8#64) 8 = sp + 178#64 ∧ t.regs 8 = exec) := by
  have ex := (linked.piece .check).2
  replace linked := (linked.piece .check).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 13627 = Piece.check.base + 0 by decide]
  x86_steps 2 linked ex room [top, frame, span_, start, h48, h24, stopAt, flagsAt, execAt]
  x86_block linked
  x86_norm [top, frame, errAt, versionAt]
  refine ⟨room.load _ 4 (by decide), ⟨room.load _ 8 (by decide), room.store _ 8 (by decide)⟩,
    (store_next linked ex (room.store _ 8 (by decide)) fun linked => ?_).2⟩
  x86_steps 1 linked ex room [top, frame, dataAt]
  x86_block linked
  x86_norm [top, frame, checkerAt]
  refine ⟨⟨room.load _ 8 (by decide), room.store _ 8 (by decide)⟩,
    (store_next linked ex (room.store _ 8 (by decide)) fun linked => ?_).2⟩
  x86_steps 1 linked ex room [top, frame]
  have below : sp + 18446744073709551584#64 - 8 = sp + 18446744073709551576#64 := by bv_omega
  have built : Changes (spots sp checkSlots) m (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8
      (storeLE 1 m (sp + 178#64) (BitVec.zeroExtend 64 1#8)) (sp + 18446744073709551608#64)
      (sp + 178#64))
      (sp + 18446744073709551600#64) err) (sp + 18446744073709551592#64)
      (BitVec.zeroExtend 64 (BitVec.truncate 32 version))) (sp + 18446744073709551584#64)
      checker) := by spot_changes
  refine ⟨by dsimp only; decide, _, .refl, _, built, ⟨by dsimp only; decide, rfl, ?_, ?_, ?_⟩,
    rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, rfl⟩
  · rw [below]
    rfl
  · rw [below]
    rfl
  · simp [calleeSaved, put_apply]
  · x86_norm [top]
  · x86_norm [low_half]
    bv_decide
  · x86_norm [top]
  · x86_norm [top]

/-- The two operands are found and passed on. -/
theorem checkEnter {data stop flags err version checker exec : Word} (linked : Linked p m)
    (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64)
    (vecAt : readLE m (sp + 160#64) 8 = vec) (read : UserSpan p.readable vec 24)
    (first : readLE m vec 8 = out) (last : readLE m (vec + 8#64) 8 = head + 48#64)
    (at_ : head = out + word (24 * count)) (small : count ≤ 8000510)
    (dataAt : readLE m (sp + 88#64) 8 = data) (stopAt : readLE m (sp + 144#64) 8 = stop)
    (flagsAt : readLE m (sp + 104#64) 4 = flags)
    (errAt : readLE m (sp + 152#64) 8 = err) (versionAt : readLE m (sp + 168#64) 4 = version)
    (checkerAt : readLE m (sp + 72#64) 8 = checker) (execAt : readLE m (sp + 80#64) 8 = exec) :
    CheckedArrives p ⟨evalEntry + 3420, r, f, m, fs⟩ (fun t => ∃ heap,
      Changes (spots sp checkSlots) m heap ∧
      Calling (sp - 32#64) fs r heap coreAMD64EvalCheckSigBase (evalEntry + 13704) t ∧
      t.regs 7 = head ∧ t.regs 6 = head + 24#64 ∧ t.regs 2 = data ∧ t.regs 1 = stop ∧
      t.regs 9 = (flags.truncate 32).zeroExtend 64 ∧
      readLE t.mem (sp - 32#64) 8 = checker ∧
      readLE t.mem (sp - 24#64) 4 = (version.truncate 32).zeroExtend 64 ∧
      readLE t.mem (sp - 16#64) 8 = err ∧
      readLE t.mem (sp - 8#64) 8 = sp + 178#64 ∧ t.regs 8 = exec) := by
  have full := linked
  have ex := (linked.piece .equal).2
  replace linked := (linked.piece .equal).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 3420 = Piece.equal.base + 78 by decide]
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r0 : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  obtain ⟨total, h48, h24, size, many, carry⟩ := two_operands at_ small
  rw [total] at last
  x86_steps 3 linked ex room [top, frame, vecAt, first, last, Counts.span, Counts.distance, size,
    many, carry, Bool.false_eq_true, ↓reduceIte]
  have wrote : Changes (spots sp [(56#64, 8)]) m (storeLE 8 m (sp + 56#64)
      (out + word (24 * (count + 2)))) := by spot_changes
  have now := full.changes wrote (List.forall_mem_singleton.mpr
    (room.store 56#64 8 (by decide)))
  refine enterPiece .check 0 now (by decide) fun code exT => ?_
  simp only [Piece.image] at code exT
  have wrote : Changes (spots sp [(56#64, 8)]) m (storeLE 8 m (sp + 56#64)
      (out + word (24 * (count + 2)))) := by spot_changes
  have now := full.changes wrote (room.spots (by decide))
  rw [show Piece.check.base + 0#64 = evalEntry + 13627 by decide]
  have cell (o : Word) (n : Nat) (sep : SlotsApart (56#64, 8) (o, n)) :
      readLE (storeLE 8 m (sp + 56#64) (out + word (24 * (count + 2)))) (sp + o) n =
        readLE m (sp + o) n :=
    wrote.read (Clear.apart (r := (sp + o, n)) (List.forall_mem_singleton.mpr sep.spots))
  suffices step : ∀ (q : Nat → Word) (g : Flags), q 4 = sp → q 5 = sp + 1840#64 →
      q 0 = word (24 * (count + 2)) → q 1 = out → (∀ j ∈ calleeSaved, q j = r j) →
      CheckedArrives p ⟨evalEntry + 13627, q, g, storeLE 8 m (sp + 56#64)
        (out + word (24 * (count + 2))), fs⟩ _ from
    step _ _ top frame rfl rfl (by simp [calleeSaved, put_apply])
  intro q g topQ frameQ spanQ startQ keptQ
  obtain ⟨user, t, path, heap, keep, call, rest⟩ := checkPass (f := g) (fs := fs) now room
    topQ frameQ spanQ startQ h48 h24 ((cell _ _ (by decide)).trans dataAt)
    ((cell _ _ (by decide)).trans stopAt) ((cell _ _ (by decide)).trans flagsAt)
    ((cell _ _ (by decide)).trans errAt) ((cell _ _ (by decide)).trans versionAt)
    ((cell _ _ (by decide)).trans checkerAt) ((cell _ _ (by decide)).trans execAt)
  simp only [BitVec.sub_eq_add_neg, BitVec.reduceNeg] at rest call
  refine ⟨user, t, path, heap, ?_, ?_, rest⟩
  · refine Changes.trans (StackBlock.spots_mono wrote ?_) keep
    exact List.forall_mem_singleton.mpr List.mem_cons_self
  · exact ⟨call.pc, call.tls, call.mem, call.top,
      fun j mem => (call.kept j mem).trans (keptQ j mem)⟩

/-- The answer of EvalChecksig decides what follows. -/
theorem checkReturned {returned : Bool} (linked : Linked p m)
    (room : StackRoom p 65760 1856 0 sp) (top : r 4 = sp - 32#64) (frame : r 5 = sp + 1840#64)
    (answer : (r 0).truncate 8 = if returned then 1#8 else 0#8)
    (alt : readLE m (sp + 320#64) 8 = altLo) (altEnd : readLE m (sp + 328#64) 8 = altHi) :
    CheckedArrives p ⟨evalEntry + 13704, r, f, m, fs⟩ (fun t =>
      if returned then t.pc = evalEntry + 13719 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧
        t.regs 5 = r 5 ∧ t.regs 12 = r 12 ∧ t.mem = m
      else FailedAt fs sp (r 12) altHi altLo m t) := by
  have ex := (linked.piece .check).2
  replace linked := (linked.piece .check).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 13704 = Piece.check.base + 77 by decide]
  cases returned
  · simp only [Bool.false_eq_true, ↓reduceIte] at answer ⊢
    have test : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64 0#8)) ==
        0#64) = true := by decide
    x86_steps 2 linked ex room [top, frame, alt, altEnd, answer, test, ↓reduceIte]
    refine ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, frame, rfl, rfl, rfl,
      ?_, rfl⟩
    simp only [put_apply, show (14 : Nat) ≠ 15 by decide, show (14 : Nat) ≠ 13 by decide,
      show (14 : Nat) ≠ 4 by decide, ↓reduceIte]
    bv_decide
  · simp only [↓reduceIte] at answer ⊢
    have test : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64 1#8)) ==
        0#64) = false := by decide
    x86_steps 1 linked ex room [top, frame, answer, test, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, frame, rfl, rfl⟩

/-- The top operand is removed. The code first loads both ends of the stack. -/
theorem checkFirst {c : Nat} (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (vecAt : readLE m (sp + 160#64) 8 = vec)
    (read : UserSpan p.readable vec 24) (writeVec : UserSpan p.writable vec 24)
    (start : readLE m vec 8 = out) (ended : readLE m (vec + 8#64) 8 = head + 24#64)
    (at_ : head = out + word (24 * count)) (small : count ≤ 8000511)
    (source : UserSpan p.readable head 24) (apart : Apart (vec, 24) (head, 24))
    (begin_ : readLE m head 8 = a) (stop_ : readLE m (head + 16#64) 8 = a + word c) :
    CheckedArrives p ⟨evalEntry + 13719, r, f, m, fs⟩ (fun t => ∃ heap,
      Changes [(vec + 8#64, 8)] m heap ∧ readLE heap (vec + 8#64) 8 = head ∧
      if a = 0 then (t.pc = evalEntry + 13785 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧
        t.regs 5 = r 5 ∧ t.regs 12 = r 12 ∧ t.regs 0 = head ∧ t.regs 1 = out) ∧ t.mem = heap
      else Calling sp fs (put r 3 vec) heap (HeapService.delete).base (evalEntry + 13778) t ∧
        t.regs 7 = a ∧ t.regs 6 = word c) := by
  have full := linked
  have ex := (linked.piece .check).2
  replace linked := (linked.piece .check).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 13719 = Piece.check.base + 92 by decide]
  have w8 : UserSpan p.writable (vec + 8#64) 8 := writeVec.field 8 8 (by decide)
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r0 : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  have s16 : UserSpan p.readable (head + 16#64) 8 := source.field 16 8 (by decide)
  have s0 : UserSpan p.readable head 8 := by simpa using source.field 0 8 (by decide)
  obtain ⟨some, long, -⟩ := end_differs at_ small
  have gap : DisjointRead (vec + 8#64) 8 (head + 16#64) 8 :=
    ((show DisjointRead vec 24 head 24 from apart.reads).storeField 8 8 (by decide)).field 16 8
      (by decide)
  x86_steps 3 linked ex room [top, frame, vecAt, ended, start, some, begin_, Bool.false_eq_true,
    ↓reduceIte]
  have built : Changes [(vec + 8#64, 8)] m (storeLE 8 m (vec + 8#64) head) := storeLE_changes
  have now := full.changes built (List.forall_mem_singleton.mpr w8)
  by_cases none : a = 0#64
  · subst none
    simp only [beq_self_eq_true, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, _, built, StackReads.eight _ _ _,
      ⟨by dsimp only; decide, rfl, top, frame, rfl, rfl, rfl⟩, rfl⟩
  · have some' : (a == 0#64) = false := by simpa using none
    simp only [some', Bool.false_eq_true, ↓reduceIte]
    x86_steps 1 linked ex room [top, ended, gap.read_store, stop_, Counts.span, Counts.distance]
    refine ⟨by dsimp only; decide, _, .refl, _, built, StackReads.eight _ _ _, ?_⟩
    rw [ite_eq_right (show ¬a = 0#64 from none)]
    exact ⟨⟨by dsimp only [HeapService.base]; decide, rfl, by rw [linkSlot_eq]; rfl,
      by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩, rfl, rfl⟩

/-- Both ends of the stack are read again after the release. -/
theorem checkBetween (linked : Linked p m) (at_ : r 3 = vec) (read : UserSpan p.readable vec 24)
    (first : readLE m vec 8 = out) (last : readLE m (vec + 8#64) 8 = head) :
    CheckedArrives p ⟨evalEntry + 13778, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 13785 ∧ t.fsBase = fs ∧ (∀ i, i ≠ 0 → i ≠ 1 → t.regs i = r i) ∧
      t.regs 0 = head ∧ t.regs 1 = out ∧ t.mem = m) := by
  have ex := (linked.piece .check).2
  replace linked := (linked.piece .check).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 13778 = Piece.check.base + 151 by decide]
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r0 : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  x86_steps 1 linked ex linked [at_, first, last] 158
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl,
    fun i n0 n1 => by simp [put_apply, n0, n1], rfl, rfl, rfl⟩

/-- The second operand is removed. -/
theorem checkSecond {c : Nat} (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (vecAt : readLE m (sp + 160#64) 8 = vec)
    (writeVec : UserSpan p.writable vec 24) (ended : r 0 = head + 24#64) (start : r 1 = out)
    (at_ : head = out + word (24 * count)) (small : count ≤ 8000511)
    (source : UserSpan p.readable head 24) (apart : Apart (vec, 24) (head, 24))
    (begin_ : readLE m head 8 = a) (stop_ : readLE m (head + 16#64) 8 = a + word c) :
    CheckedArrives p ⟨evalEntry + 13785, r, f, m, fs⟩ (fun t => ∃ heap,
      Changes [(vec + 8#64, 8)] m heap ∧ readLE heap (vec + 8#64) 8 = head ∧
      if a = 0 then (t.pc = evalEntry + 13834 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧
        t.regs 5 = r 5 ∧ t.regs 12 = r 12 ∧ t.regs 3 = head) ∧ t.mem = heap
      else Calling sp fs (put (put r 14 vec) 3 head) heap (HeapService.delete).base
        (evalEntry + 13830) t ∧ t.regs 7 = a ∧ t.regs 6 = word c) := by
  have full := linked
  have ex := (linked.piece .check).2
  replace linked := (linked.piece .check).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 13785 = Piece.check.base + 158 by decide]
  have w8 : UserSpan p.writable (vec + 8#64) 8 := writeVec.field 8 8 (by decide)
  have s16 : UserSpan p.readable (head + 16#64) 8 := source.field 16 8 (by decide)
  have s0 : UserSpan p.readable head 8 := by simpa using source.field 0 8 (by decide)
  obtain ⟨some, long, -⟩ := end_differs at_ small
  have gap : DisjointRead (vec + 8#64) 8 (head + 16#64) 8 :=
    ((show DisjointRead vec 24 head 24 from apart.reads).storeField 8 8 (by decide)).field 16 8
      (by decide)
  x86_steps 3 linked ex room [top, frame, vecAt, ended, start, some, begin_, Bool.false_eq_true,
    ↓reduceIte]
  have built : Changes [(vec + 8#64, 8)] m (storeLE 8 m (vec + 8#64) head) := storeLE_changes
  have now := full.changes built (List.forall_mem_singleton.mpr w8)
  by_cases none : a = 0#64
  · subst none
    simp only [beq_self_eq_true, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, _, built, StackReads.eight _ _ _,
      ⟨by dsimp only; decide, rfl, top, frame, rfl, rfl⟩, rfl⟩
  · have some' : (a == 0#64) = false := by simpa using none
    simp only [some', Bool.false_eq_true, ↓reduceIte]
    x86_steps 1 linked ex room [top, ended, gap.read_store, stop_, Counts.span, Counts.distance]
    refine ⟨by dsimp only; decide, _, .refl, _, built, StackReads.eight _ _ _, ?_⟩
    rw [ite_eq_right (show ¬a = 0#64 from none)]
    exact ⟨⟨by dsimp only [HeapService.base]; decide, rfl, by rw [linkSlot_eq]; rfl,
      by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩, rfl, rfl⟩

/-- The end of the stack is read again after the release. -/
theorem checkRemoved (linked : Linked p m) (at_ : r 14 = vec) (read : UserSpan p.readable vec 24)
    (last : readLE m (vec + 8#64) 8 = head) :
    CheckedArrives p ⟨evalEntry + 13830, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 13834 ∧ t.fsBase = fs ∧ (∀ i, i ≠ 3 → t.regs i = r i) ∧
      t.regs 3 = head ∧ t.mem = m) := by
  have ex := (linked.piece .check).2
  replace linked := (linked.piece .check).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 13830 = Piece.check.base + 203 by decide]
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  x86_steps 1 linked ex linked [at_, last] 207
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl,
    fun i n0 => by simp [put_apply, n0], rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Interpreter
