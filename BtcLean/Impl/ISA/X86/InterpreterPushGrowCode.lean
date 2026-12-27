import BtcLean.Impl.ISA.X86.InterpreterGrowEnter
import BtcLean.Impl.ISA.X86.InterpreterPushCode

/-!
  # The call that grows the stack during a push on x86-64

  When the outer block is full, the handler passes the stack, its end and
  the payload vector to the growing insertion.

  Checked claims:
  * The machine steps before and after that call.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs sp vec stop out altHi altLo : Word} {r : Nat → Word}
  {f : Flags} {count : Nat}

/-- There is no room for one more header. -/
theorem pushFull (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64)
    (vecAt : readLE m (sp + 160#64) 8 = vec) (payload : readLE m (sp + 136#64) 8 = sp + 288#64)
    (read : UserSpan p.readable vec 24) (last : readLE m (vec + 8#64) 8 = stop)
    (cap : readLE m (vec + 16#64) 8 = stop) :
    CheckedArrives p ⟨evalEntry + 1754, r, f, m, fs⟩ (fun t =>
      Calling sp fs (put r 3 vec) m growEntry (evalEntry + 2111) t ∧ t.regs 7 = vec ∧
      t.regs 6 = stop ∧ t.regs 2 = sp + 288#64) := by
  have ex := (linked.piece .loop).2
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 1754 = Piece.loop.base + 1264 by decide]
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r16 : UserSpan p.readable (vec + 16#64) 8 := read.field 16 8 (by decide)
  x86_walk linked ex room [top, frame, vecAt, payload, last, cap, beq_self_eq_true, ↓reduceIte]
  refine ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl, by rw [linkSlot_eq]; rfl,
    by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩, rfl, rfl, rfl⟩

/-- After the return the number of elements goes to the size check. -/
theorem pushGrown (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64)
    (at_ : r 3 = vec) (read : UserSpan p.readable vec 24)
    (first : readLE m vec 8 = out)
    (last : readLE m (vec + 8#64) 8 = out + word (24 * count)) (small : count ≤ 8000512)
    (away : Apart (sp - BitVec.ofNat 64 65760, 67616) (vec, 24))
    (alt : readLE m (sp + 320#64) 8 = altLo) (altEnd : readLE m (sp + 328#64) 8 = altHi) :
    CheckedArrives p ⟨evalEntry + 2111, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 684 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧ t.regs 5 = sp + 1840#64 ∧
      t.regs 12 = r 12 ∧ t.regs 13 = altHi ∧ t.regs 15 = altLo ∧ t.regs 2 = word count ∧
      Changes (spots sp [(112#64, 4)]) m t.mem ∧
      readLE t.mem (sp + 112#64) 4 = 4294967295#64) := by
  have low : DisjointRead (sp - BitVec.ofNat 64 65760) 67616 vec 24 := away.reads
  have ex := (linked.piece .loop).2
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 2111 = Piece.loop.base + 1621 by decide]
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r0 : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  have s8 := low.field 8 8 (by decide)
  have s0 : DisjointRead (sp - BitVec.ofNat 64 65760) 67616 vec 8 := by
    simpa using low.field 0 8 (by decide)
  x86_steps 3 linked ex room [top, frame, at_, first, last, alt, altEnd, StackReads.foreign s0,
    StackReads.foreign s8] 194
  refine ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl, rfl,
    rfl, ?_, ?_, ?_⟩
  · have := RV64.Eval.count out (n := count) (by omega)
    refine Eq.trans ?_ this
    change (out + (word (24 * count) + -out)).sshiftRight 3 * _ = _
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  · exact StackReads.spot .refl _ (by decide)
  · x86_norm [at_]
    decide

end BtcLean.Impl.ISA.X86.Interpreter
