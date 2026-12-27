import BtcLean.Impl.ISA.X86.InterpreterGrowEnter
import BtcLean.Impl.ISA.X86.InterpreterPieces
import BtcLean.Impl.ISA.X86.InterpreterSite

/-!
  # The start of one step of EvalScript on x86-64

  The loop computes the end of the script from the script object and calls
  the token reader with the four addresses that it keeps in its frame.

  Checked claims:
  * The reader is called with the cursor, the end of the script, the
    opcode and the payload vector.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs sp script data stop : Word}
  {r : Nat → Word} {f : Flags} {n : Nat}

/-- From the head of the loop to the token reader. -/
theorem fetchToken (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (obj : r 12 = script)
    (read : UserSpan p.readable script 32) (object : Core.Storage m script data n)
    (small : n ≤ 4000000) (cursor : readLE m (sp + 120#64) 8 = sp + 184#64)
    (opcode : readLE m (sp + 128#64) 8 = sp + 180#64)
    (vector : readLE m (sp + 136#64) 8 = sp + 288#64) :
    CheckedArrives p ⟨evalEntry + 490, r, f, m, fs⟩ (fun t =>
      Calling sp fs r m coreAMD64GetOpBase (evalEntry + 533) t ∧ t.regs 7 = sp + 184#64 ∧
      t.regs 6 = data + word n ∧ t.regs 2 = sp + 180#64 ∧ t.regs 1 = sp + 288#64) := by
  have ex := (linked.piece .loop).2
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 490 = Piece.loop.base + 0 by decide]
  have a28 : UserSpan p.readable (script + 28#64) 4 := read.field 28 4 (by decide)
  have a0 : UserSpan p.readable script 8 := by simpa using read.field 0 8 (by decide)
  rcases object with ⟨size, small', rfl⟩ | ⟨size, ptr⟩
  · rw [show script + 28 = script + 28#64 from rfl] at size
    x86_walk linked ex room [top, frame, obj, size, cursor, opcode, vector, Counts.low28,
      Counts.value (n := n) (by omega), Counts.inline (n := n) (by omega), small', decide_true,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, Counts.low (n := n) (by omega)]
    refine ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl, by rw [linkSlot_eq]; rfl,
      by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩, rfl, ?_, rfl, rfl⟩
    exact BitVec.add_comm _ _
  · rw [show script + 28 = script + 28#64 from rfl] at size
    x86_walk linked ex room [top, frame, obj, size, ptr, cursor, opcode, vector,
      Counts.low28, Counts.value (n := n + 29) (by omega), Counts.biased, Counts.unbias,
      Counts.inline (n := n + 29) (by omega), Bool.not_false, ↓reduceIte,
      Counts.low (n := n + 29) (by omega), Counts.signed (n := n) (by omega)]
    refine ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl, by rw [linkSlot_eq]; rfl,
      by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩, rfl, ?_, rfl, rfl⟩
    change BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64
      (BitVec.truncate 32 (word n)))) + data = _
    rw [Counts.low (by omega), Counts.signed (by omega), BitVec.add_comm]

end BtcLean.Impl.ISA.X86.Interpreter
