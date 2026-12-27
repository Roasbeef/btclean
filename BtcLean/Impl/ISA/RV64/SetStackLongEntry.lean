import BtcLean.Impl.ISA.RV64.MethodAppend
import BtcLean.Impl.ISA.SavedStackImages

/-!
  # The first and the last part of setStack on RV64

  setStack gets the stack object, an array of slice headers and their number. It
  empties the stack with DropN, and then a loop appends the headers. This module
  does not limit their number.

  Checked claims:
  * The routine saves its arguments and asks DropN to empty the stack.
  * After the call the loop starts at the first header.
  * After the last header the routine returns.
-/

namespace BtcLean.Impl.ISA.RV64.Method.Refill

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.StackWords
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The linked address of the routine. -/
abbrev here : Word := btcdRV64SetStackBase

/-- The frame of the routine and its argument slots. -/
abbrev layout : Layout := ⟨112, 24⟩

/-- The words of the frame: the number of headers, their array, the stack and the return
address. -/
abbrev saved (st src link : Word) (n : Nat) : Segwit.Fields :=
  [(136, 8, word n), (128, 8, src), (120, 8, st), (0, 8, link)]

/-- The registers at the head of the loop before the header `i`. -/
def Held (st src : Word) (n i : Nat) (r : Nat → Word) : Prop :=
  r 5 = word n ∧ r 6 = st ∧ r 7 = src ∧ r 8 = word i

variable {p : Permissions} {H : GoHeap} {sp g link st src : Word} {depth cost n : Nat}
  {I : Word → Prop} {start first : Memory} {s : State} {rs : List (Word × Nat)}

/-- The routine asks for an empty stack. -/
theorem enter (b : Stage p H layout rs sp g depth I start first [] cost s.mem)
    (code : Linked p I start (here, btcdRV64SetStack)) (run : Runs here (sp + word 112) g s)
    (back : s.regs 1 = link) (r10 : s.regs 10 = st) (r11 : s.regs 11 = src)
    (r12 : s.regs 12 = word n) (count : Source p H ⟨sp, depth, layout.top⟩ s.mem (st + 8) 8)
    (lined : st.toNat % 8 = 0) :
    CheckedArrives p s fun u => ∃ m,
      Stage p H layout rs sp g depth I start first (saved st src link n) cost m ∧
      Kept p H layout sp g depth I start s.mem (saved st src link n) 0 m ∧
      Enters btcdRV64DropNBase (here + 52) sp g m u ∧ u.regs 10 = st ∧
      u.regs 11 = readLE s.mem (st + 8) 8 := by
  have ex := code.1
  have h := b.kept
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_open code h text run 112 112 back
  rv_step text run [r10, r11, r12]
  rv_put code h text 120 st rfl
  rv_step text run [r10, r11, r12]
  rv_put code h text 128 src rfl
  rv_step text run [r10, r11, r12]
  rv_put code h text 136 (word n) rfl
  have same := h.effect.read count.2.1 (h.clear count)
  rv_step text run [r10, r11, r12, same]
  exact ⟨⟨lined_add lined (by decide), count.1⟩, _, .refl, _, b.turn h, h,
    ⟨⟨by dsimp only; decide, rfl, run.thread⟩, rfl, rfl⟩, r10, rfl⟩

/-- After the call the loop starts at the first header. -/
theorem begin (b : Stage p H layout rs sp g depth I start first (saved st src link n) cost s.mem)
    (code : Linked p I start (here, btcdRV64SetStack)) (run : Runs (here + 52) sp g s) :
    CheckedArrives p s fun u => Runs (here + 70) sp g u ∧ Held st src n 0 u.regs ∧
      u.mem = s.mem := by
  have ex := code.1
  have h := b.kept
  have text := code.now h.frame
  dsimp only at text ex
  have w136 := rv_known% h 136 8 (word n)
  have w128 := rv_known% h 128 8 src
  have w120 := rv_known% h 120 8 st
  refine from_pc run.pc ?_
  rv_step text 70 run [w136, w128, w120]
  exact ⟨h.load 136 (by decide) rfl, h.load 120 (by decide) rfl, h.load 128 (by decide) rfl, _,
    .refl, ⟨rfl, run.stack, run.thread⟩, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩

/-- After the last header the routine returns. -/
theorem done (b : Stage p H layout rs sp g depth I start first (saved st src link n) cost s.mem)
    (code : Linked p I start (here, btcdRV64SetStack)) (even : link &&& ~~~1 = link)
    (run : Runs (here + 70) sp g s) (held : Held st src n n s.regs) :
    CheckedArrives p s fun u => Runs link (sp + word 112) g u ∧ u.mem = s.mem := by
  have ex := code.1
  have h := b.kept
  have text := code.now h.frame
  dsimp only at text ex
  have ⟨back, read⟩ := h.saved (link := link) (by field_mem)
  refine from_pc run.pc ?_
  rv_step text run [held.1, held.2.2.2]
  rw [ite_eq_left (by simp)]
  rv_step text run [back, even]
  exact ⟨read, ⟨rfl, rfl, run.thread⟩, trivial⟩

end BtcLean.Impl.ISA.RV64.Method.Refill
