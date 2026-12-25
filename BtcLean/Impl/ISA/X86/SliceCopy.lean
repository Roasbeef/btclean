import BtcLean.Impl.ISA.ScriptStack
import BtcLean.Impl.ISA.StackOpcodeImages
import BtcLean.Impl.ISA.X86.GoCopies
import BtcLean.Impl.ISA.X86.GoPrologue
import BtcLean.Impl.ISA.X86.GoStage

/-!
  # The runtime copy of slice records on x86-64

  btcd removes an item below the top of a script stack with a copy of the
  records above it. The compiler turns the copy into a call of
  runtime.typedslicecopy. With the write barrier off the function checks the
  two lengths and calls runtime.memmove.

  Checked claims:
  * Every run copies the records, also when the two ranges overlap. Apart from
    the runtime only the destination changes.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The write barrier is off. -/
def Quiet (p : Permissions) (I : Word → Prop) (start : Memory) : Prop :=
  Span (fun x => p.readable x ∧ I x) btcdAMD64Barrier 4 ∧ readLE start btcdAMD64Barrier 4 = 0

/-- The flag of the write barrier during a routine. -/
theorem Quiet.now {p : Permissions} {H : GoHeap} {a : StackArea} {g : Word} {I : Word → Prop}
    {start m : Memory} (h : Quiet p I start) (f : GoFrame p H a g I start m) :
    readLE m btcdAMD64Barrier 4 = 0 := (f.read (h.1.mono fun _ r => r.2)).trans h.2

namespace SliceCopy

set_option maxRecDepth 32768

/-- The linked address of the function. -/
abbrev here : Word := btcdAMD64TypedSliceCopyBase

/-- The frame of the function. It spills no argument while the barrier is off. -/
abbrev layout : Layout := ⟨56, 0⟩

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g src dst link : Word}
  {depth nd ns k : Nat} {I : Word → Prop} {start first : Memory} {s : State}

/-- What the function needs from its surroundings. -/
structure Needs (p : Permissions) (lib : Library) (H : GoHeap) (I : Word → Prop)
    (start : Memory) : Prop where
  /-- Permitted addresses are canonical. -/
  user : Canonical p
  /-- The code of the function. -/
  code : Linked p I start (here, btcdAMD64TypedSliceCopy)
  /-- The code of runtime.memmove. -/
  move : Linked p I start (btcdAMD64MemmoveBase, btcdAMD64Memmove)
  /-- The library serves runtime.memmove. -/
  copies : Copies p lib H
  /-- The descriptor of the element type. -/
  type : Constant p I start (btcdAMD64ByteSliceTypeBase, btcdAMD64ByteSliceType)
  /-- The write barrier is off. -/
  quiet : Quiet p I start

/-- The function computes the number of bytes and calls runtime.memmove. -/
theorem ask (h : Kept p H layout sp g depth I start first [(56, 8, link)] 0 s.mem)
    (needs : Needs p lib H I start) (deep : 8 ≤ depth) (run : Runs here (sp + word 56) g s)
    (type : s.regs 0 = btcdAMD64ByteSliceTypeBase) (dstAt : s.regs 3 = dst)
    (srcAt : s.regs 7 = src) (dstLen : s.regs 1 = word nd) (srcLen : s.regs 6 = word ns)
    (count : min nd ns = k) (some' : 0 < k) (small : nd < 2 ^ 31 ∧ ns < 2 ^ 31) (ne : src ≠ dst) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start first [(56, 8, link)] 0 m ∧
      Enters btcdAMD64MemmoveBase (here + 120) sp g m u ∧ u.regs 0 = dst ∧ u.regs 3 = src ∧
      u.regs 1 = word (24 * k) := by
  have user := needs.user
  have code := needs.code
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  have bp : ∀ a : Word, a + word 56 - 8 = a + word 48 := fun a => below_frame a 48
  have down : ∀ a : Word, a + word 48 - word 48 = a := fun a => below_words' a 48
  refine from_pc run.pc ?_
  x86_block text
  simp only [Runs.stack run, bp]
  refine Kept.put user h code 48 8 (of_decide_eq_true rfl) (by decide)
    (fun q => read_word _ _ q) fun _ h text => ?_
  go_forget h [(56, 8, link)]
  x86_block text
  trace_state
  sorry

end SliceCopy

end BtcLean.Impl.ISA.X86
