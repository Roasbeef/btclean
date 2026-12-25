import BtcLean.Impl.ISA.X86.InterpreterCopySteps
import BtcLean.Impl.ISA.X86.InterpreterFreeSite

/-!
  # The end of OP_IFDUP on x86-64

  Checked claims:
  * After the push the code reads the pointers of the copy again.
  * It releases the block of the copy if there is one.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig

set_option maxRecDepth 65536

private def freeRaw := isa_region coreAMD64EvalScript 5010 39
private def freeCode := freeRaw.val
private def freePart : Slice := ⟨5010, freeCode, _, by decide +kernel, freeRaw.property⟩

variable {p : Permissions} {m : Memory} {fs sp t : Word} {r : Nat → Word} {f : Flags} {n : Nat}

/-- What the release expects: the start of the block and its size. -/
def IfDupBlock (t : Word) (n : Nat) (r : Nat → Word) : Prop := r 7 = t ∧ r 14 = word n

/-- The code reads both from the header in the frame. -/
theorem ifDupReload (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp) (top : r 4 = sp)
    (frame : r 5 = sp + 1840#64) (first : readLE m (sp + 672#64) 8 = t)
    (stop : readLE m (sp + 672#64 + 16#64) 8 = t + word n) :
    CheckedArrives p ⟨evalEntry + 5010, r, f, m, fs⟩ (fun u =>
      Reached fs sp u.regs 5027 m u ∧ u.regs 5 = r 5 ∧ u.regs 12 = r 12 ∧
      IfDupBlock t n u.regs) := by
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at stop
  refine enterSlice freePart freeCode 0 linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [frame, first, stop, Counts.distance] 17
  exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl, by simp [put_apply, top],
    fun _ _ => rfl, rfl⟩, by simp [put_apply, frame], by simp [put_apply],
    by simp [IfDupBlock, put_apply]⟩

/-- The code releases the block of the copy unless it is empty. -/
theorem ifDupFreeStart : FreeStart 672#64 (fun _ => 5027) 5044 638 IfDupBlock := by
  intro p m fs sp t r f n linked room top frame held _ _ null
  obtain ⟨at_, size⟩ := held
  beta_reduce
  refine enterSlice freePart freeCode 17 linked rfl (by decide) fun code ex => ?_
  by_cases zero : n = 0
  · have none := null.mp zero
    subst none
    x86_steps 1 code ex room [at_, zero, beq_self_eq_true, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, r, rfl, rfl, by dsimp only; decide, rfl, top,
      by same_regs [frame], rfl⟩
  · have wide : (t == 0#64) = false := by simpa using fun none => zero (null.mpr none)
    x86_steps 2 code ex room [top, at_, size, zero, wide, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, r, rfl, rfl,
      ⟨by dsimp only [HeapService.base]; decide, rfl, by rw [linkSlot_eq]; rfl,
        by rw [linkSlot_eq]; rfl, by same_regs [frame]⟩, by simp [put_apply, at_],
      by simp [put_apply]⟩

/-- The code after the release. -/
theorem ifDupFreed : FreeBack 5044 638 := by free_back freePart freeCode 34

/-- The release of the copy. -/
theorem ifDupFree : FreeSite 672#64 (fun _ => 5027) 638 IfDupBlock :=
  FreeSite.of ifDupFreeStart ifDupFreed (by decide)

end BtcLean.Impl.ISA.X86.Interpreter
