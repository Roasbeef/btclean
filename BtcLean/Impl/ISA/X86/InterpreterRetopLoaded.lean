import BtcLean.Impl.ISA.X86.InterpreterRetop
import BtcLean.Impl.ISA.X86.InterpreterShift

/-!
  # New headers next to the end of the stack on x86-64

  Checked claims:
  * `Loaded.retop`: the code can write the headers next to the end of the
    stack again while the frame holds vectors. The new headers can name a
    block that had no owner.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {fs old out head : Word} {E : EvalCall}
  {mine more more' os : List (Word × Nat)} {k n room cap j : Nat} {last : List UInt8}
  {front mid new : List StackRow} {vs : List Spare}

/-- The headers next to the end of the stack have been written again. -/
theorem Loaded.retop (fixed : EvalFixed p H lib S base start fs E)
    (h : Loaded H S base start E mine k m n old room last out cap (front ++ mid) vs more)
    (some : cap ≠ 0) (le : front.length + j ≤ cap)
    (at_ : head = out + word (24 * front.length))
    (keep : Changes ((head, 24 * j) :: (E.vec + 8#64, 8) :: spots E.sp os) m heap)
    (gap : ∀ o ∈ os, ∀ z ∈ stageSlots, SlotsApart o z)
    (gap2 : ∀ o ∈ os, ∀ z ∈ spareSlots, SlotsApart o z)
    (fit : ∀ o ∈ os, (o.1 + 65760#64).toNat + o.2 ≤ 67616)
    (headers : ∀ i (lt : i < new.length), HeaderOf heap (head + word (24 * i)) new[i])
    (holds : ∀ row ∈ new, RowHeld m row)
    (end_ : readLE heap (E.vec + 8#64) 8 = out + word (24 * (front.length + new.length)))
    (fits : new.length ≤ j) (short : ∀ row ∈ new, row.bytes.length ≤ 520)
    (same : (rowBlocks new ++ more').Perm (rowBlocks mid ++ more)) :
    Loaded H S base start E mine k heap n old room last out cap (front ++ new) vs more' := by
  have stage := h.stage.retop (more := more' ++ vs.flatMap Spare.blocks) fixed some le at_ keep gap
    fit headers holds end_ fits short (by
      rw [← List.append_assoc, ← List.append_assoc]
      exact same.append_right _)
  have small := h.stage.stack.small
  have part : Part (head, 24 * j) (out, 24 * cap) := by
    subst at_
    refine Part.at_ (s := (out, 24 * cap)) (word (24 * front.length)) (24 * j) ?_
    rw [Counts.value (by omega)]
    dsimp only
    omega
  refine h.rehead fixed some (keep.parts (List.forall_mem_cons.mpr
    ⟨⟨_, List.mem_cons_self, part⟩, fun r mem => ⟨r, List.mem_cons_of_mem _ mem, .refl⟩⟩)) gap
    gap2 fit (fun i lt => stage.headers lt) (fun row mem => ?_) stage.stack.last stage.stack.fits
    stage.short ?_
  · rcases List.mem_append.mp mem with own | own
    · exact h.stage.holds row (List.mem_append_left _ own)
    · exact holds row own
  · simp only [rowBlocks, List.flatMap_append, List.append_assoc] at same ⊢
    exact same.append_left _

end BtcLean.Impl.ISA.X86.Interpreter
