import BtcLean.Impl.ISA.X86.GoNew
import BtcLean.Impl.ISA.X86.LoopArrival

/-!
  # The heap and the stack for Execute after one more object on x86-64

  Checked claims:
  * If the rest of NewEngine changes only a part of the engine and takes a new
    object from the heap, then the heap and the stack are still ready for
    Execute. The new object can be one more input.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {C : GoAssert} {H : GoHeap} {a : StackArea}
  {g vm pair main alt o b : Word} {I : Word → Prop} {m heap : Memory}
  {rs : List (Word × Nat)} {n k cost : Nat}

/-- An older object keeps its owner, and it does not meet the new object. -/
theorem owned_beside (h : GoOwned p H a I o n m) (new : New p H b k m heap)
    (grown : H.Grown cost m heap) : GoOwned p H a (fun x => I x ∨ Hits (b, k) x) o n heap :=
  { h.after grown with
    apart := fun x mem => mem.elim (h.apart x) fun hit => by
      obtain ⟨i, lt, rfl⟩ := hit.offset
      exact (h.miss new.free).flip i lt }

/-- The heap and the stack stay ready for Execute, with the new object as an input. -/
theorem Arrival.grow (h : Arrival p H a g I vm pair main alt m)
    (e : GoEffect p C H a.sp rs cost m heap) (spare : ∀ x, I x → Outside rs x)
    (new : New p H b k m heap) :
    Arrival p H a g (fun x => I x ∨ Hits (b, k) x) vm pair main alt heap := by
  have own := new.owned h.frame
  have at_ {x : Word} (hit : Hits (b, k) x) : ∃ i, i < k ∧ x = b + word i := by
    obtain ⟨i, lt, eq⟩ := hit.offset
    exact ⟨i, lt, eq.symm⟩
  refine ⟨(h.frame.after e spare).rebase.protect (fun x hit => ?_) fun x hit => ?_,
    owned_beside h.engine new e.grown, owned_beside h.list new e.grown,
    owned_beside h.items new e.grown, owned_beside h.others new e.grown⟩ <;>
    obtain ⟨i, lt, rfl⟩ := at_ hit
  · exact own.off.2 i lt
  · exact own.safe.2 i lt

end BtcLean.Impl.ISA.X86.Loop
