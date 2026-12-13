import BtcLean.Impl.ISA.RV64.Box
import BtcLean.Impl.ISA.RV64.LogPair

/-!
  # The two stores of a Go error interface on RV64

  Checked claims:
  * All three conversion returns install the itab before checking
    the live barrier flag.
  * The common continuation installs the boxed pointer and returns
    false to the saved caller.
  * With the barrier disabled, the two steps give the exact final heap.
-/

namespace BtcLean.Impl.ISA.RV64.Next

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 8192

/-- The itab precedes the branch. The receiver and the boxed pointer
are available on either side of the test. -/
theorem testError (r : Nat → Word) (m : Memory) (why : PushFailure)
    (tok sp : Word) (mapped : Text.Mapped btcdRV64NextBase btcdRV64Next m)
    (text : DisjointRead tok 88 btcdRV64NextBase btcdRV64Next.size)
    (stack : r 2 = frame sp) (receiver : readLE m (frame sp + 112) 8 = tok)
    (flag : DisjointRead tok 88 btcdRV64Barrier 4) :
    Arrives ⟨afterBox why, r, m⟩ (fun t =>
      t.pc = (if readLE m btcdRV64Barrier 4 = 0 then Pair.joinPC (.failure why)
        else Pair.branch (.failure why)) ∧
      t.mem = store64 m (tok + 72) btcdRV64ErrorITabBase ∧ t.regs 2 = frame sp ∧
      t.regs 27 = r 27 ∧ t.regs 6 = tok ∧ t.regs 10 = r 10) := by
  have first := mapped_store (off := 72) (n := 8) (v := btcdRV64ErrorITabBase)
    text (by decide) mapped
  have read : DisjointRead (tok + 72) 8 btcdRV64Barrier 4 := flag.storeField 72 8 (by decide)
  have intact := read.read_store m btcdRV64ErrorITabBase
  cases why <;> dsimp only [afterBox, Pair.joinPC, Pair.branch] <;>
    rv_block mapped <;> rw [stack, receiver] <;> rv_block first <;>
    refine ⟨_, .refl, ?_, rfl, stack, rfl, rfl, rfl⟩ <;>
    dsimp only [State.pc] <;>
    rw [← intact] <;>
    simp only [beq_iff_eq] <;>
    rfl

/-- At the join after the optional barrier, the linked code stores the
boxed pointer and returns false with the caller's frame restored. -/
theorem finishError (r : Nat → Word) (m : Memory) (why : PushFailure)
    (tok ra sp : Word) (mapped : Text.Mapped btcdRV64NextBase btcdRV64Next m)
    (text : DisjointRead tok 88 btcdRV64NextBase btcdRV64Next.size)
    (slot : DisjointRead tok 88 (frame sp) 8)
    (stack : r 2 = frame sp) (saved : readLE m (frame sp) 8 = ra)
    (aligned : ra &&& ~~~1 = ra) (receiver : r 6 = tok) :
    Finishes ⟨Pair.joinPC (.failure why), r, m⟩ (fun t => t.pc = ra ∧ t.regs 1 = ra ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = 0 ∧
      t.mem = store64 m (tok + 80) (r 10)) := by
  have restored : frame sp + 104 = sp := by
    unfold frame
    rw [BitVec.add_assoc]
    exact BitVec.add_zero sp
  have last := mapped_store (off := 80) (n := 8) (v := r 10) text (by decide) mapped
  have ret := ((slot.storeField 80 8 (by decide)).read_store m (r 10)).trans saved
  cases why <;> dsimp only [Pair.joinPC] <;> rv_block mapped <;>
    rw [receiver] <;> rv_block last <;> rw [stack, restored] <;>
    erw [ret, aligned] <;> exact ⟨rfl, rfl, rfl, trivial⟩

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
  have first := mapped_store (off := 72) (n := 8) (v := btcdRV64ErrorITabBase)
    text (by decide) mapped
  obtain ⟨⟨pc, cur, heap⟩, path, branch, mem, rsp, g, tok', obj⟩ :=
    testError r m why tok sp mapped text stack receiver flag
  dsimp only at branch mem rsp g tok' obj
  rw [ite_eq_left disabled] at branch
  subst pc heap
  obtain ⟨b, t, rest, ret, last, back, link, sp', thread, no, out⟩ :=
    finishError cur _ why tok ra sp first text slot rsp
      (((slot.storeField 72 8 (by decide)).read_store _ _).trans saved)
      aligned tok'
  rw [obj] at out
  exact ⟨b, t, path.trans rest, ret, last, back, link, sp', thread.trans g, no, out,
    out.symm ▸ has_error m tok btcdRV64ErrorITabBase (r 10) (by decide)⟩

end BtcLean.Impl.ISA.RV64.Next
