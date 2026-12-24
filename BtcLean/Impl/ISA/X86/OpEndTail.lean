import BtcLean.Impl.ISA.LegacyImages
import BtcLean.Impl.ISA.Spend.NextCursor
import BtcLean.Impl.ISA.X86.GoBlocks
import BtcLean.Impl.ISA.X86.GoCopies

/-!
  # The returns of scriptOpEnd on x86-64

  scriptOpEnd reads one opcode and its length field. At the end it compares
  the length of the payload with the bytes that remain.

  Checked claims:
  * The routine returns the end of the payload, or minus one if the payload
    does not fit in the script.
-/

namespace BtcLean.Impl.ISA.X86.OpEnd

open BtcLean.Impl.Btcd.RiscV (Word Memory readByte readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

/-- The linked address of the routine. -/
abbrev here : Word := btcdAMD64ScriptOpEndBase

/-- The frame of the routine holds only the saved frame pointer. -/
abbrev layout : Layout := ⟨8, 8⟩

/-- The routine returned the boundary `value`, or minus one without one. -/
def Reads (p : Permissions) (H : GoHeap) (sp g : Word) (depth : Nat) (I : Word → Prop)
    (start first : Memory) (link : Word) (value : Option Nat) (t : State) : Prop :=
  Runs link (sp + word 16) g t ∧ t.regs 0 = Spend.cursorWord value ∧
    Kept p H layout sp g depth I start first [(8, 8, link)] 0 t.mem

variable {p : Permissions} {H : GoHeap} {sp g link : Word} {depth size from' n : Nat}
  {I : Word → Prop} {start first : Memory} {s : State}

/-- The five returns of minus one. -/
theorem fails (h : Kept p H layout sp g depth I start first [(8, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64ScriptOpEnd)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) {k : Nat} (run : Runs (here + word k) sp g s)
    (place : k = 108 ∨ k = 180 ∨ k = 254 ∨ k = 269 ∨ k = 283) :
    CheckedArrives p s (Reads p H sp g depth I start first link none) := by
  have ex := code.1
  have text := code.now h.frame
  have link' : readLE s.mem (sp + 8) 8 = link := h.holds (8, 8, link) (by field_mem)
  dsimp only at text ex
  refine from_pc run.pc ?_
  rcases place with rfl | rfl | rfl | rfl | rfl
  all_goals
    go_step text run [link']
    exact ⟨by simpa [word] using h.get user 0 8 (by decide), h.get user 8 8 (by decide), canonical,
      ⟨rfl, rfl, run.thread, run.low, run.high⟩, rfl, h⟩

/-- The comparison of the payload length with the remaining bytes. -/
theorem tail (h : Kept p H layout sp g depth I start first [(8, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64ScriptOpEnd)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 246) sp g s)
    (total : s.regs 1 = word size) (cursor : s.regs 3 = word from') (width : s.regs 2 = word n)
    (fit : from' ≤ size) (small : size < 2 ^ 31) (bound : n < 2 ^ 32) :
    CheckedArrives p s (Reads p H sp g depth I start first link
      (if from' + n ≤ size then some (from' + n) else none)) := by
  have ex := code.1
  have text := code.now h.frame
  have link' : readLE s.mem (sp + 8) 8 = link := h.holds (8, 8, link) (by field_mem)
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [total, cursor, width]
  rw [word_sub fit, word_signed (by omega), word_signed (by omega)]
  by_cases room : from' + n ≤ size
  · rw [ite_eq_left (by simp; omega), ite_eq_left room]
    go_step text run [link', cursor, width]
    exact ⟨by simpa [word] using h.get user 0 8 (by decide), h.get user 8 8 (by decide), canonical,
      ⟨rfl, rfl, run.thread, run.low, run.high⟩, by
        simp [put_apply, Spend.cursorWord, word, BitVec.ofNat_add], h⟩
  rw [ite_eq_right (by simp; omega), ite_eq_right room]
  refine fails (k := 254) (s := ⟨_, _, _, s.mem, s.fsBase⟩) h code user canonical ?_ (by decide)
  exact ⟨rfl, run.stack, run.thread, run.low, run.high⟩

end BtcLean.Impl.ISA.X86.OpEnd
