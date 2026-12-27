import BtcLean.Impl.ISA.RV64.CoreCalling
import BtcLean.Impl.ISA.RV64.CoreCounts
import BtcLean.Impl.ISA.RV64.CoreEvalPieces
import BtcLean.Impl.ISA.RV64.CoreEvalSite

/-!
  # The start of one step of EvalScript on RV64

  The loop computes the end of the script from the script object and calls
  the token reader with the addresses that it keeps in its frame.

  Checked claims:
  * The reader is called with the cursor, the end of the script, the
    opcode and the payload vector.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put_apply)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {sp script data : Word} {r : Nat → Word} {n : Nat}

/-- From the head of the loop to the token reader. -/
theorem fetchToken (linked : Linked p m) (room : Room p 65776 1744 0 sp)
    (top : r 2 = sp) (obj : r 18 = script)
    (read : Span p.readable script 32) (even : script.toNat % 8 = 0)
    (object : Core.Storage m script data n)
    (small : n ≤ 4000000) (cursor : readLE m (sp + 40#64) 8 = sp + 208#64)
    (opcode : readLE m (sp + 32#64) 8 = sp + 204#64)
    (vector : readLE m (sp + 24#64) 8 = sp + 312#64) :
    CheckedArrives p ⟨evalEntry + 372, r, m⟩ (fun t =>
      Calling sp r m coreRV64GetOpBase (evalEntry + 400) t ∧ t.regs 10 = sp + 208#64 ∧
      t.regs 11 = data + word n ∧ t.regs 12 = sp + 204#64 ∧ t.regs 13 = sp + 312#64) := by
  have ex := (linked.piece .loop).2
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 372 = Piece.loop.base + 136 by decide]
  have a28 : DataAccess p.readable (script + 28#64) 4 :=
    field_access read even 28#64 4 (by decide) (by decide)
  have a0 : DataAccess p.readable script 8 := first_access read even 8 (by decide) (by decide)
  rcases object with ⟨size, small', rfl⟩ | ⟨size, ptr⟩
  · rw [show script + 28 = script + 28#64 from rfl] at size
    rv_walk linked ex room [top, obj, size, cursor, opcode, vector,
      X86.Counts.signed (n := n) (by omega), X86.Counts.value (n := n) (by omega),
      show ¬28 < n by omega, shifts (n := n) (by omega)]
    exact ⟨_, .refl, ⟨by dsimp only; decide, rfl,
      show Piece.loop.base + 164#64 = _ by decide, top,
      by simp [saved, put_apply]⟩, rfl, rfl, rfl, rfl⟩
  · rw [show script + 28 = script + 28#64 from rfl] at size
    rv_walk linked ex room [top, obj, size, ptr, cursor, opcode, vector,
      X86.Counts.signed (n := n + 29) (by omega), X86.Counts.value (n := n + 29) (by omega),
      show 28 < n + 29 by omega, X86.Counts.unbias, X86.Counts.signed (n := n) (by omega)]
    exact ⟨_, .refl, ⟨by dsimp only; decide, rfl,
      show Piece.loop.base + 164#64 = _ by decide, top,
      by simp [saved, put_apply]⟩, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.CoreEval
