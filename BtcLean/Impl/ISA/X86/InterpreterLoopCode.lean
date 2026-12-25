import BtcLean.Impl.ISA.X86.InterpreterClassify
import BtcLean.Impl.ISA.X86.InterpreterRows

/-!
  # The end of the loop on x86-64

  After every opcode the loop compares the number of elements with 1000,
  counts the position of the opcode and compares the cursor with the end of
  the script.

  Checked claims:
  * Before the end of the script the loop starts again.
  * At the end the status becomes zero and the function goes to its exit
    with a true result.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs sp err cur stop altHi altLo : Word}
  {r : Nat → Word} {f : Flags} {count : Nat}

/-- The alternative stack adds nothing to the length. -/
private theorem altEmpty (x : Word) :
    (0#64 : Word).sshiftRight 3 * 12297829382473034411#64 + x = x := by
  rw [show (0#64 : Word).sshiftRight 3 * 12297829382473034411#64 = 0#64 by decide,
    BitVec.zero_add]

/-- The stack is not too large. -/
private theorem notMore (few : count ≤ 1000) :
    (decide ((word count).toNat < (1000#64).toNat) || word count == 1000#64) = true := by
  have value : (word count).toNat = count := Counts.value (by omega)
  rcases Nat.lt_or_eq_of_le few with lt | rfl
  · rw [value, decide_eq_true (show count < (1000#64).toNat from lt), Bool.true_or]
  · decide

/-- The loop goes on when the cursor is before the end. -/
theorem loopAgain (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (r13 : r 13 = altHi) (r15 : r 15 = altLo)
    (counted : r 2 = word count) (few : count ≤ 1000)
    (cursor : readLE m (sp + 184#64) 8 = cur) (end_ : readLE m (sp + 144#64) 8 = stop)
    (before : cur.toNat < stop.toNat) :
    CheckedArrives p ⟨evalEntry + 684, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 490 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧ t.regs 5 = sp + 1840#64 ∧
      t.regs 12 = r 12 ∧ Changes (StackBlock.spots sp [(108#64, 4)]) m t.mem) := by
  have ex := (linked.piece .loop).2
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 684 = Piece.loop.base + 194 by decide]
  x86_steps 2 linked ex room [top, frame, r13, r15, counted, cursor, end_, altEmpty, notMore few,
    before, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  refine ⟨⟨room.load _ 4 (by decide), room.store _ 4 (by decide)⟩,
    (store_next linked ex (room.store _ 4 (by decide)) fun linked => ?_).2⟩
  x86_steps 1 linked ex room [top, frame, cursor, end_, before, decide_true, ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl,
    by dsimp only; spot_changes⟩

/-- The loop ends with status zero and a true result. -/
theorem loopEnd (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (r13 : r 13 = altHi) (r15 : r 15 = altLo)
    (counted : r 2 = word count) (few : count ≤ 1000)
    (cursor : readLE m (sp + 184#64) 8 = cur) (end_ : readLE m (sp + 144#64) 8 = cur)
    (closed : readLE m (sp + 96#64) 4 = 0) (one : readLE m (sp + 66#64) 1 = 1)
    (errAt : readLE m (sp + 152#64) 8 = err) (first : readLE m (sp + 320#64) 8 = altLo)
    (last : readLE m (sp + 328#64) 8 = altHi) (some : err ≠ 0) (write : UserSpan p.writable err 4) :
    CheckedArrives p ⟨evalEntry + 684, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 1344 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧ t.regs 5 = sp + 1840#64 ∧
      t.regs 12 = r 12 ∧ t.regs 13 = altHi ∧ t.regs 15 = altLo ∧ t.regs 14 = 1 ∧
      ∃ heap, Changes (StackBlock.spots sp [(108#64, 4)]) m heap ∧
        t.mem = storeLE 4 heap err 0) := by
  have ex := (linked.piece .loop).2
  have whole := linked
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 684 = Piece.loop.base + 194 by decide]
  have null : (err == 0#64) = false := by simpa using some
  x86_steps 2 linked ex room [top, frame, r13, r15, counted, cursor, end_, altEmpty, notMore few,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  refine ⟨⟨room.load _ 4 (by decide), room.store _ 4 (by decide)⟩,
    (store_next linked ex (room.store _ 4 (by decide)) fun linked => ?_).2⟩
  x86_steps 2 linked ex room [top, frame, cursor, end_, closed, lt_irrefl, decide_false,
    Bool.false_eq_true, ↓reduceIte]
  rw [ite_eq_left (by decide), show Piece.loop.base + 7590#64 = evalEntry + 8080 by decide]
  generalize next : storeLE 4 m (sp + 108#64) (readLE m (sp + 108#64) 4 + 1#64) = heap
  have keep : Changes (StackBlock.spots sp [(108#64, 4)]) m heap := by
    rw [← next]
    spot_changes
  have same (o : Word) (i : Nat) (far : SlotsApart (108#64, 4) (o, i)) :
      readLE heap (sp + o) i = readLE m (sp + o) i :=
    keep.read (Clear.apart (List.forall_mem_singleton.mpr far.spots))
  have now := whole.changes keep (List.forall_mem_singleton.mpr (room.store 108#64 4 (by decide)))
  have errNow := (same 152#64 8 (by decide)).trans errAt
  have firstNow := (same 320#64 8 (by decide)).trans first
  have lastNow := (same 328#64 8 (by decide)).trans last
  have oneNow := (same 66#64 1 (by decide)).trans one
  refine enterPiece .tail 64 now (by decide) fun code exT => ?_
  simp only [Piece.image] at code exT
  x86_steps 3 code exT room [top, frame, errNow, firstNow, lastNow, oneNow, null,
    Bool.false_eq_true, ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl, rfl, rfl,
    rfl, heap, keep, rfl⟩

end BtcLean.Impl.ISA.X86.Interpreter
