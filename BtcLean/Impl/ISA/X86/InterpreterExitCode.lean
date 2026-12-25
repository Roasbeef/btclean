import BtcLean.Impl.ISA.X86.InterpreterClassify

/-!
  # The exit of EvalScript on x86-64

  All paths join at one exit. The function first releases the alternative
  stack, element by element and then the block with its headers. After that
  it releases the block of the last payload, checks the stack guard and
  restores the caller's registers.

  Checked claims:
  * `exitStart`, `exitRow`, `exitNext`, `exitOuter`: each element with a
    block is released with its capacity, and then the outer block.
  * `exitFree`: the block of the payload is the argument of the release call.
  * `exitFrame`: the return value is the register that holds the result, and
    the caller's registers get their old values.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs sp old guard back : Word} {r g : Nat → Word} {f : Flags}
  {room : Nat} {cur stop : Word}

/-- The size of a block from both of its ends. -/
private theorem size_word {a : Word} : a + word room + -a = word room := by
  rw [BitVec.add_comm a, BitVec.add_assoc, BitVec.add_right_neg,
    BitVec.add_zero]

/-- The same with the order of the code. -/
private theorem size_word' {a : Word} : a + (word room + -a) = word room := by
  rw [← BitVec.add_assoc]
  exact size_word

/-- The release of the alternative stack starts. -/
theorem exitStart (linked : Linked p m) (r13 : r 13 = stop) (r15 : r 15 = cur) :
    CheckedArrives p ⟨evalEntry + 1344, r, f, m, fs⟩ (fun t =>
      t.pc = (if stop = cur then evalEntry + 1388 else evalEntry + 1352) ∧ t.fsBase = fs ∧
      t.regs = r ∧ t.mem = m) := by
  have ex := (linked.piece .loop).2
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 1344 = Piece.loop.base + 854 by decide]
  by_cases same : stop = cur
  · have test : (stop == cur) = true := by simpa using same
    x86_steps 1 linked ex linked [r13, r15, test, ↓reduceIte] 898
    simp only [same, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, rfl⟩
  · have test : (stop == cur) = false := by simpa using same
    x86_steps 2 linked ex linked [r13, r15, test, Bool.false_eq_true, ↓reduceIte] 862
    simp only [same, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, rfl⟩

/-- One element of the alternative stack is released if it has a block. -/
theorem exitRow (linked : Linked p m) (room' : StackRoom p 65760 1856 0 sp) (top : r 4 = sp)
    (at_ : r 15 = cur) (read : UserSpan p.readable cur 24) (first : readLE m cur 8 = old)
    (last : readLE m (cur + 16#64) 8 = old + word room) :
    CheckedArrives p ⟨evalEntry + 1352, r, f, m, fs⟩ (fun t =>
      if old = 0 then t.pc = evalEntry + 1372 ∧ t.fsBase = fs ∧
        (∀ j, j ≠ 7 → t.regs j = r j) ∧ t.mem = m
      else Calling sp fs r m (HeapService.delete).base (evalEntry + 1372) t ∧ t.regs 7 = old ∧
        t.regs 6 = word room) := by
  have ex := (linked.piece .loop).2
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 1352 = Piece.loop.base + 862 by decide]
  have r0 : UserSpan p.readable cur 8 := by simpa using read.field 0 8 (by decide)
  have r16 := read.field 16 8 (by decide)
  by_cases null : old = 0#64
  · subst null
    x86_steps 1 linked ex room' [at_, first, beq_self_eq_true, ↓reduceIte] 882
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, fun j n7 => by
      simp [put_apply, n7], rfl⟩
  · have test : (old == 0#64) = false := by simpa using null
    x86_steps 2 linked ex room' [top, at_, first, last, test, Bool.false_eq_true, ↓reduceIte]
    simp only [null, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only [HeapService.base]; decide, rfl,
      by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩, rfl,
      size_word'⟩

/-- The next element, or the start of the outer block after the last one. -/
theorem exitNext (linked : Linked p m) (room' : StackRoom p 65760 1856 0 sp)
    (frame : r 5 = sp + 1840#64) (at_ : r 15 = cur) (r13 : r 13 = stop)
    (outer : readLE m (sp + 320#64) 8 = old) :
    CheckedArrives p ⟨evalEntry + 1372, r, f, m, fs⟩ (fun t =>
      t.pc = (if cur + 24#64 = stop then evalEntry + 1388 else evalEntry + 1352) ∧
      t.fsBase = fs ∧ t.regs 15 = (if cur + 24#64 = stop then old else cur + 24#64) ∧
      (∀ j, j ≠ 15 → t.regs j = r j) ∧ t.mem = m) := by
  have ex := (linked.piece .loop).2
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 1372 = Piece.loop.base + 882 by decide]
  by_cases same : cur + 24#64 = stop
  · have test : (cur + 24#64 == stop) = true := by simpa using same
    x86_steps 2 linked ex room' [frame, at_, r13, outer, test, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte] 898
    simp only [same, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, fun j n15 => by
      simp [put_apply, n15], rfl⟩
  · have test : (cur + 24#64 == stop) = false := by simpa using same
    x86_steps 1 linked ex room' [frame, at_, r13, test, Bool.not_false, ↓reduceIte] 862
    simp only [same, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, fun j n15 => by
      simp [put_apply, n15], rfl⟩

/-- The outer block of the alternative stack is released if there is one. -/
theorem exitOuter (linked : Linked p m) (room' : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (at_ : r 15 = old)
    (last : readLE m (sp + 336#64) 8 = old + word room) :
    CheckedArrives p ⟨evalEntry + 1388, r, f, m, fs⟩ (fun t =>
      if old = 0 then t.pc = evalEntry + 1411 ∧ t.fsBase = fs ∧ t.regs = r ∧ t.mem = m
      else Calling sp fs r m (HeapService.delete).base (evalEntry + 1411) t ∧ t.regs 7 = old ∧
        t.regs 6 = word room) := by
  have ex := (linked.piece .loop).2
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 1388 = Piece.loop.base + 898 by decide]
  by_cases null : old = 0#64
  · subst null
    x86_steps 1 linked ex room' [at_, beq_self_eq_true, ↓reduceIte] 921
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, rfl⟩
  · have test : (old == 0#64) = false := by simpa using null
    x86_steps 2 linked ex room' [top, frame, at_, last, test, Bool.false_eq_true, ↓reduceIte]
    simp only [null, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only [HeapService.base]; decide, rfl,
      by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩, rfl,
      size_word'⟩

/-- The block of the last payload is released, if there is one. -/
theorem exitFree (linked : Linked p m) (room' : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64)
    (first : readLE m (sp + 288#64) 8 = old) (stop : readLE m (sp + 304#64) 8 = old + word room) :
    CheckedArrives p ⟨evalEntry + 1411, r, f, m, fs⟩ (fun t =>
      if old = 0 then t.pc = evalEntry + 1438 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧
        t.regs 5 = sp + 1840#64 ∧ t.regs 14 = r 14 ∧ t.mem = m
      else Calling sp fs r m (HeapService.delete).base (evalEntry + 1438) t ∧ t.regs 7 = old ∧
        t.regs 6 = word room) := by
  have ex := (linked.piece .loop).2
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 1411 = Piece.loop.base + 921 by decide]
  by_cases null : old = 0
  · subst null
    x86_steps 1 linked ex room' [top, frame, first, stop, beq_self_eq_true, ↓reduceIte] 948
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl, rfl⟩
  · have some : (old == 0#64) = false := by simpa using null
    x86_steps 2 linked ex room' [top, frame, first, stop, null, some, ↓reduceIte,
      Bool.false_eq_true]
    refine ⟨by dsimp only [HeapService.base]; decide, _, .refl, ?_⟩
    refine Eq.mpr (ite_eq_right null) ?_
    exact ⟨⟨by dsimp only [HeapService.base]; decide, rfl, by rw [linkSlot_eq]; rfl,
        by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩, rfl,
      size_word'⟩

/-- The epilogue checks the guard and restores the caller's registers. -/
theorem exitFrame (linked : Linked p m) (room' : StackRoom p 65760 1856 0 sp)
    (frame : r 5 = sp + 1840#64)
    (tls : UserSpan p.readable (fs + 40#64) 8) (canary : readLE m (fs + 40#64) 8 = guard)
    (saved : readLE m (sp + 1784#64) 8 = guard) (s3 : readLE m (sp + 1800#64) 8 = g 3)
    (s12 : readLE m (sp + 1808#64) 8 = g 12) (s13 : readLE m (sp + 1816#64) 8 = g 13)
    (s14 : readLE m (sp + 1824#64) 8 = g 14) (s15 : readLE m (sp + 1832#64) 8 = g 15)
    (s5 : readLE m (sp + 1840#64) 8 = g 5) (link : readLE m (sp + 1848#64) 8 = back)
    (user : back.toNat < 2 ^ 47) :
    CheckedArrives p ⟨evalEntry + 1438, r, f, m, fs⟩ (fun t => t.pc = back ∧
      t.regs 4 = sp + 1856#64 ∧ (∀ j ∈ calleeSaved, t.regs j = g j) ∧ t.fsBase = fs ∧
      t.mem = m ∧ t.regs 0 = ((r 14).truncate 32).zeroExtend 64) := by
  have ex := (linked.piece .loop).2
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 1438 = Piece.loop.base + 948 by decide]
  x86_steps 1 linked ex room' [frame, saved, canary, BitVec.sub_self, beq_self_eq_true,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  x86_block linked
  simp only [frame, BitVec.ofNat_eq_ofNat, BitVec.reduceNeg, BitVec.reduceAdd, BitVec.zero_add,
    BitVec.add_assoc, s3, s12, s13, s14, s15, s5, link, calleeSaved_all]
  refine ⟨room'.load _ 8 (by decide), room'.load _ 8 (by decide), room'.load _ 8 (by decide),
    room'.load _ 8 (by decide), room'.load _ 8 (by decide), room'.load _ 8 (by decide),
    room'.load _ 8 (by decide), user, trivial, trivial, ?_⟩
  simp

end BtcLean.Impl.ISA.X86.Interpreter
