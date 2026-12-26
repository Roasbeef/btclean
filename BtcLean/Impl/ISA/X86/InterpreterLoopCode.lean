import BtcLean.Impl.ISA.X86.InterpreterClassify
import BtcLean.Impl.ISA.X86.InterpreterRows

/-!
  # The end of the loop on x86-64

  After every opcode the loop compares the number of elements on both stacks
  with 1000, counts the position of the opcode and compares the cursor with
  the end of the script. After the last opcode no conditional may be open.

  Checked claims:
  * The number of elements on the main stack is computed from its headers.
  * With too many elements the function fails with its own status.
  * Otherwise the position goes up by one, and the loop starts again before
    the end of the script.
  * At the end the status becomes zero and the result true if no conditional
    is open. Otherwise the function fails with its own status.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs sp err cur stop altHi altLo depth : Word}
  {r : Nat → Word} {f : Flags} {count more pos : Nat}

/-- The number of elements on both stacks. -/
private theorem both (at_ : altHi = altLo + word (24 * more)) (small : more ≤ 8000512) :
    (altHi + -altLo).sshiftRight 3 * 12297829382473034411#64 + word count =
      word (more + count) := by
  have := RV64.Eval.count altLo (n := more) (by omega)
  rw [at_, ← BitVec.sub_eq_add_neg]
  refine Eq.trans (congrArg (· + word count) this) ?_
  exact Counts.add more count

/-- The comparison with the limit. -/
private theorem limit {n : Nat} (small : n < 2 ^ 64) :
    (decide ((word n).toNat < (1000#64).toNat) || word n == 1000#64) = decide (n ≤ 1000) :=
  (congrArg (fun x => decide (x < _) || _) (Counts.value small)).trans
    (Counts.upTo (k := 1000) small (by decide))

/-- The size of a list of headers gives their number. -/
private theorem headers {out : Word} (small : count ≤ 8000512) :
    (out + (word (24 * count) + -out)).sshiftRight 3 * 12297829382473034411#64 = word count := by
  have := RV64.Eval.count out (n := count) (by omega)
  refine Eq.trans ?_ this
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

/-- The number of elements on the main stack is computed from both ends. -/
theorem sizeCount {vec out : Word} (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64)
    (vecAt : readLE m (sp + 160#64) 8 = vec) (read : UserSpan p.readable vec 24)
    (first : readLE m vec 8 = out)
    (last : readLE m (vec + 8#64) 8 = out + word (24 * count)) (small : count ≤ 8000512) :
    CheckedArrives p ⟨evalEntry + 652, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 684 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧ t.regs 5 = sp + 1840#64 ∧
      t.regs 12 = r 12 ∧ t.regs 13 = r 13 ∧ t.regs 15 = r 15 ∧ t.regs 2 = word count ∧
      t.mem = m) := by
  have ex := (linked.piece .loop).2
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 652 = Piece.loop.base + 162 by decide]
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r0 : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  x86_steps 1 linked ex room [top, frame, vecAt, first, last] 194
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl, rfl, rfl,
    headers small, rfl⟩

/-- Most handlers leave both pointers of the alternative stack to the
loop. -/
theorem sizeLoad {vec out : Word} (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64)
    (vecAt : readLE m (sp + 160#64) 8 = vec) (read : UserSpan p.readable vec 24)
    (first : readLE m vec 8 = out)
    (last : readLE m (vec + 8#64) 8 = out + word (24 * count)) (small : count ≤ 8000512)
    (alt : readLE m (sp + 320#64) 8 = altLo) (altEnd : readLE m (sp + 328#64) 8 = altHi) :
    CheckedArrives p ⟨evalEntry + 638, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 684 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧ t.regs 5 = sp + 1840#64 ∧
      t.regs 12 = r 12 ∧ t.regs 13 = altHi ∧ t.regs 15 = altLo ∧ t.regs 2 = word count ∧
      t.mem = m) := by
  have ex := (linked.piece .loop).2
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 638 = Piece.loop.base + 148 by decide]
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r0 : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  x86_steps 1 linked ex room [top, frame, vecAt, first, last, alt, altEnd] 194
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl, rfl, rfl,
    headers small, rfl⟩

/-- The stacks are not too large. The loop goes on or ends. -/
theorem sizeFits (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (r13 : r 13 = altHi) (r15 : r 15 = altLo)
    (counted : r 2 = word count) (alt : altHi = altLo + word (24 * more)) (small : more ≤ 8000512)
    (few : more + count ≤ 1000) (position : readLE m (sp + 108#64) 4 = word pos)
    (cursor : readLE m (sp + 184#64) 8 = cur) (end_ : readLE m (sp + 144#64) 8 = stop) :
    CheckedArrives p ⟨evalEntry + 684, r, f, m, fs⟩ (fun t =>
      t.pc = (if cur.toNat < stop.toNat then evalEntry + 490 else evalEntry + 750) ∧
      t.fsBase = fs ∧ t.regs 4 = sp ∧ t.regs 5 = sp + 1840#64 ∧ t.regs 12 = r 12 ∧
      t.regs 13 = altHi ∧ t.regs 15 = altLo ∧
      t.mem = storeLE 4 m (sp + 108#64) (word (pos + 1))) := by
  have ex := (linked.piece .loop).2
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 684 = Piece.loop.base + 194 by decide]
  x86_steps 2 linked ex room [top, frame, r13, r15, counted, both alt small,
    limit (n := more + count) (by omega), few, decide_true, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, position]
  have slot := room.store 108#64 4 (by decide)
  refine ⟨⟨room.load _ 4 (by decide), slot⟩, (store_next linked ex slot fun linked => ?_).2⟩
  have next : word pos + 1#64 = word (pos + 1) := Counts.add pos 1
  by_cases before : cur.toNat < stop.toNat
  · x86_steps 1 linked ex room [top, frame, cursor, end_, before, decide_true, ↓reduceIte, next]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl, r13, r15,
      rfl⟩
  · x86_steps 1 linked ex room [top, frame, cursor, end_, before, decide_false, ↓reduceIte, next,
      Bool.false_eq_true]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl, r13, r15,
      rfl⟩

/-- The stacks are too large. -/
theorem sizeOver (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (r13 : r 13 = altHi) (r15 : r 15 = altLo)
    (counted : r 2 = word count) (alt : altHi = altLo + word (24 * more)) (small : more ≤ 8000512)
    (under : count ≤ 8000512) (many : 1000 < more + count)
    (errAt : readLE m (sp + 152#64) 8 = err) (some : err ≠ 0) (write : UserSpan p.writable err 4) :
    CheckedArrives p ⟨evalEntry + 684, r, f, m, fs⟩
      (FailedAt fs sp (r 12) altHi altLo (storeLE 4 m err 7)) := by
  have ex := (linked.piece .loop).2
  have whole := linked
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 684 = Piece.loop.base + 194 by decide]
  have null : (err == 0#64) = false := by simpa using some
  x86_steps 1 linked ex room [top, frame, r13, r15, counted, both alt small,
    limit (n := more + count) (by omega), not_le.mpr many, decide_false, Bool.not_false,
    ↓reduceIte]
  refine enterPiece .tail 0 whole (by decide) fun code exT => ?_
  simp only [Piece.image] at code exT
  x86_steps 1 code exT room [top, frame, errAt, null, Bool.not_false, ↓reduceIte]
  refine enterPiece .loop 296 whole (by decide) fun code exL => ?_
  simp only [Piece.image] at code exL
  x86_steps 2 code exL room [top, frame, errAt, r13, r15]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl, r13, r15,
    rfl, rfl⟩

/-- After the last opcode with no open conditional the result is true. -/
theorem scriptDone (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64)
    (closed : readLE m (sp + 96#64) 4 = 0) (one : readLE m (sp + 66#64) 1 = 1)
    (errAt : readLE m (sp + 152#64) 8 = err) (first : readLE m (sp + 320#64) 8 = altLo)
    (last : readLE m (sp + 328#64) 8 = altHi) (some : err ≠ 0) (write : UserSpan p.writable err 4) :
    CheckedArrives p ⟨evalEntry + 750, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 1344 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧ t.regs 5 = sp + 1840#64 ∧
      t.regs 12 = r 12 ∧ t.regs 13 = altHi ∧ t.regs 15 = altLo ∧ t.regs 14 = 1 ∧
      t.mem = storeLE 4 m err 0) := by
  have ex := (linked.piece .loop).2
  have whole := linked
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 750 = Piece.loop.base + 260 by decide]
  have null : (err == 0#64) = false := by simpa using some
  x86_steps 1 linked ex room [top, frame, closed, Bool.false_eq_true, ↓reduceIte]
  rw [ite_eq_left (by decide)]
  refine enterPiece .tail 64 whole (by decide) fun code exT => ?_
  simp only [Piece.image] at code exT
  x86_steps 3 code exT room [top, frame, errAt, first, last, one, null,
    Bool.false_eq_true, ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl, rfl, rfl,
    rfl, rfl⟩

/-- After the last opcode with an open conditional the result is false. -/
theorem scriptOpen (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (r13 : r 13 = altHi) (r15 : r 15 = altLo)
    (open_ : readLE m (sp + 96#64) 4 = depth) (deep : depth.truncate 32 ≠ 0#32)
    (errAt : readLE m (sp + 152#64) 8 = err) (some : err ≠ 0) (write : UserSpan p.writable err 4) :
    CheckedArrives p ⟨evalEntry + 750, r, f, m, fs⟩
      (FailedAt fs sp (r 12) altHi altLo (storeLE 4 m err 19)) := by
  have ex := (linked.piece .loop).2
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 750 = Piece.loop.base + 260 by decide]
  have null : (err == 0#64) = false := by simpa using some
  have deep' : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64
      (BitVec.truncate 32 depth))) == 0#64) = false := by
    revert deep
    bv_decide
  x86_steps 4 linked ex room [top, frame, open_, deep', errAt, null, r13, r15, Bool.false_eq_true,
    ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl, r13, r15,
    rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Interpreter
