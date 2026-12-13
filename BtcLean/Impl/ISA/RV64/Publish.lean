import BtcLean.Impl.ISA.RV64.Box

/-!
  # Returning a malformed-push error on RV64

  Checked claims:
  * From all three runtime.convT returns, the linked code installs the
    error and returns false with the caller frame intact when the Go
    write barrier is disabled.
-/

namespace BtcLean.Impl.ISA.RV64.Next

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 8192

/-- After runtime.convT, the disabled-barrier path installs the returned
object, makes the error interface non-nil and returns false to the caller. -/
theorem returns_error (r : Nat → Word) (m : Memory) (why : PushFailure) (tok ra sp : Word)
    (mapped : Text.Mapped btcdRV64NextBase btcdRV64Next m)
    (text : DisjointRead tok 88 btcdRV64NextBase btcdRV64Next.size)
    (slot : DisjointRead tok 88 (frame sp) 8)
    (stack : r 2 = frame sp) (saved : readLE m (frame sp) 8 = ra)
    (aligned : ra &&& ~~~1 = ra) (receiver : readLE m (frame sp + 112) 8 = tok)
    (flag : DisjointRead tok 88 btcdRV64Barrier 4)
    (disabled : readLE m btcdRV64Barrier 4 = 0) :
    Finishes ⟨afterBox why, r, m⟩ (fun t => t.pc = ra ∧ t.regs 1 = ra ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = 0 ∧
      t.mem = setError m tok btcdRV64ErrorITabBase (r 10) ∧
      HasError t.mem tok btcdRV64ErrorITabBase (r 10)) := by
  have restored : frame sp + 104 = sp := by
    unfold frame
    rw [BitVec.add_assoc]
    exact BitVec.add_zero sp
  have first := mapped_store (off := 72) (n := 8) (v := btcdRV64ErrorITabBase)
    text (by decide) mapped
  have last := mapped_store (off := 80) (n := 8) (v := r 10) text (by decide) first
  have read : DisjointRead (tok + 72) 8 btcdRV64Barrier 4 := flag.storeField 72 8 (by decide)
  have ret := (setError_framed m tok btcdRV64ErrorITabBase (r 10) _ _ slot).trans saved
  cases why <;> dsimp only [afterBox] <;> rv_block mapped <;>
    rw [stack, receiver] <;> rv_block first <;>
    erw [read.read_store, disabled, ite_eq_left (by decide)] <;> rv_block first <;>
    rv_block last <;> rw [stack, restored] <;> erw [ret, aligned] <;>
    exact ⟨rfl, rfl, rfl, trivial, trivial, rfl,
      has_error m tok btcdRV64ErrorITabBase (r 10) (by decide)⟩

end BtcLean.Impl.ISA.RV64.Next
