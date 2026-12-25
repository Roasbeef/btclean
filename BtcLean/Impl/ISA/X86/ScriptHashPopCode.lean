import BtcLean.Impl.ISA.X86.ScriptHashExitCode

/-!
  # The top element leaves the stack on x86-64

  After the copy of the redeem script VerifyScript removes the top element
  and releases its block.

  Checked claims:
  * The end of the stack moves down by one header.
  * operator delete gets the block of the element if there is one.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Impl.ISA.X86.Interpreter (Linked)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs sp last ptr : Word} {cap : Nat}
  {r : Nat → Word} {f : Flags}

/-- The new end is stored and the block goes to operator delete. -/
theorem popTop (linked : Linked p m) (room : StackRoom p 68560 768 0 sp) (top : r 4 = sp)
    (frame : r 5 = sp + 752#64) (r6 : r 6 = last + 24#64) (read : UserSpan p.readable last 24)
    (first : readLE m last 8 = ptr) (stop : readLE m (last + 16#64) 8 = ptr + word cap)
    (away : DisjointRead (sp + 120#64) 8 last 24) (null : cap = 0 ↔ ptr = 0) :
    CheckedArrives p ⟨verifyEntry + 2492, r, f, m, fs⟩ (fun t =>
      if cap = 0 then t.pc = verifyEntry + 2524 ∧ t.fsBase = fs ∧ Kept r t ∧
        t.regs 12 = r 12 ∧ t.regs 14 = r 14 ∧ t.mem = storeLE 8 m (sp + 120#64) last
      else Calling sp fs r (storeLE 8 m (sp + 120#64) last) (HeapService.delete).base
        (verifyEntry + 2524) t ∧ t.regs 7 = ptr ∧ t.regs 6 = word cap) := by
  have ex := (linkedPiece linked .redeem).2
  replace linked := (linkedPiece linked .redeem).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 2492 = Piece.redeem.base + 388 by decide]
  have low : last + 24#64 + 18446744073709551592#64 = last := by
    rw [BitVec.add_assoc]
    exact BitVec.add_zero _
  x86_block linked
  x86_norm [frame, r6, low, first]
  refine ⟨by simpa using read.field 0 8 (by decide),
    store_next linked ex (room.store _ _ (by decide)) fun linked => ?_⟩
  have stop' : readLE (storeLE 8 m (sp + 120#64) last) (last + 16#64) 8 = ptr + word cap :=
    ((away.field 16 8 (by decide)).read_store _ _).trans stop
  by_cases none : cap = 0
  · have test : (ptr == 0#64) = true := by simpa using null.mp none
    simp only [none, ↓reduceIte]
    x86_steps 1 linked ex room [test, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl,
      rfl⟩
  · have test : (ptr == 0#64) = false := by simpa using fun eq => none (null.mpr eq)
    simp only [none, ↓reduceIte]
    x86_steps 1 linked ex room [test, Bool.false_eq_true, ↓reduceIte]
    x86_block linked
    x86_norm [top, r6, stop', Counts.distance]
    refine ⟨read.field 16 8 (by decide),
      store_next linked ex (room.store _ _ (by decide)) fun linked => ?_⟩
    exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only [HeapService.base]; decide, rfl,
      by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩,
      rfl, rfl⟩

end BtcLean.Impl.ISA.X86.ScriptHash
