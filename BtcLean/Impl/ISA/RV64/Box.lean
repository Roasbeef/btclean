import BtcLean.Impl.ISA.RV64.Concat
import BtcLean.Impl.ISA.ErrorValue

/-!
  # RV64 conversion of a malformed-push error to an interface

  After concatenation, the caller constructs the local value. Its type
  must agree with the pointer in the linked interface table.

  Checked claims:
  * All three continuations reach runtime.convT via the linked trampoline
    with the error type, value, return address and caller context.
-/

namespace BtcLean.Impl.ISA.RV64.Next

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 8192

/-- The return PC after the runtime copies the error. -/
def afterBox : PushFailure → Word
  | .direct => btcdRV64NextBase + 418
  | .header => btcdRV64NextBase + 1056
  | .payload => btcdRV64NextBase + 738

/-- Every continuation after concatstring4 passes the type from the linked
itab and a pointer to code 27 and the two returned words to runtime.convT. -/
theorem enter_box (r : Nat → Word) (m : Memory) (why : PushFailure)
    (mapped : Text.Mapped btcdRV64NextBase btcdRV64Next m)
    (text : DisjointRead (r 2) 104 btcdRV64NextBase btcdRV64Next.size)
    (jump : Text.Mapped btcdRV64ConvTTrampolineBase btcdRV64ConvTTrampoline m)
    (safe : DisjointRead (r 2) 104 btcdRV64ConvTTrampolineBase
      btcdRV64ConvTTrampoline.size) :
    Arrives ⟨afterConcat why, r, m⟩ (fun t => t.pc = btcdRV64ConvTBase ∧
      t.mem = errorValue m (r 2) (r 10) (r 11) ∧
      t.regs 1 = afterBox why ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 10 = errorType btcdRV64ErrorITab ∧ t.regs 11 = r 2 + 80 ∧
      ErrorValueAt t.mem (t.regs 11) (r 10) (r 11)) := by
  suffices first : Arrives ⟨afterConcat why, r, m⟩ (fun t =>
      t.pc = btcdRV64ConvTTrampolineBase ∧ t.mem = errorValue m (r 2) (r 10) (r 11) ∧
      t.regs 1 = afterBox why ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 10 = errorType btcdRV64ErrorITab ∧ t.regs 11 = r 2 + 80) by
    obtain ⟨⟨pc, args, heap⟩, path, dest, mem, regs⟩ := first
    dsimp only at dest mem regs
    subst pc heap
    have valid := (error_framed m (r 2) (r 10) (r 11)).mapped
      (safe.storeField 80 24 (by decide)) jump
    obtain ⟨t, tail, entry, memory, keep⟩ := Trampoline.convT valid args
    refine ⟨t, path.trans tail, entry, memory, ?_⟩
    simp (disch := decide) only [keep, memory, regs.2.2.2.2]
    exact ⟨regs.1, regs.2.1, regs.2.2.1, regs.2.2.2.1, trivial, error_fields ..⟩
  have code := mapped_store (off := 80) (n := 8) (v := 27) text (by decide) mapped
  have ptr := mapped_store (off := 88) (n := 8) (v := r 10) text (by decide) code
  have len := mapped_store (off := 96) (n := 8) (v := r 11) text (by decide) ptr
  cases why <;> dsimp only [afterConcat] <;> rv_block mapped <;> rv_block code <;>
    rv_block ptr <;> rv_block len <;> exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Next
