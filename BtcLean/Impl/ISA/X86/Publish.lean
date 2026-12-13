import BtcLean.Impl.ISA.X86.Box
import BtcLean.Impl.ISA.X86.LogPair

/-!
  # The two stores of a Go error interface on x86-64

  Checked claims:
  * All three conversion returns install the itab before checking
    the live barrier flag.
  * The common continuation installs the boxed pointer and returns
    false to the saved caller.
  * With the barrier disabled, the two steps give the exact final heap.
-/

namespace BtcLean.Impl.ISA.X86.Next

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead store64)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 8192

private theorem zeroAdd (w : Word) : 0 + w = w := BitVec.zero_add w

/-- The itab precedes the branch. The receiver and the boxed pointer
are available on either side of the test. -/
theorem testError (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word) (why : PushFailure)
    (tok sp : Word) (mapped : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (text : DisjointRead tok 88 btcdAMD64NextBase btcdAMD64Next.size)
    (stack : r 4 = frame sp) (receiver : readLE m (frame sp + 120) 8 = tok)
    (flag : DisjointRead tok 88 btcdAMD64Barrier 4) :
    Arrives ⟨afterBox why, r, f, m, fs⟩ (fun t =>
      t.pc = (if readLE m btcdAMD64Barrier 4 = 0 then Pair.joinPC (.failure why)
        else Pair.branch (.failure why)) ∧
      t.mem = store64 m (tok + 72) btcdAMD64ErrorITabBase ∧ t.regs 4 = frame sp ∧
      t.regs 14 = r 14 ∧ t.regs 12 = tok ∧ t.regs 0 = r 0 ∧
      t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47) := by
  have first := mapped_store (off := 72) (n := 8) (v := btcdAMD64ErrorITabBase)
    text (by decide) mapped
  have read : DisjointRead (tok + 72) 8 btcdAMD64Barrier 4 := flag.storeField 72 8 (by decide)
  have intact := read.read_store m btcdAMD64ErrorITabBase
  cases why <;> dsimp only [afterBox, Pair.joinPC, Pair.branch] <;>
    x86_block mapped <;> simp only [zeroAdd, stack, receiver] <;> x86_block first <;>
    refine ⟨_, .refl, ?_, rfl, stack, rfl, rfl, rfl, rfl, rfl, rfl⟩ <;>
    dsimp only [State.pc] <;>
    rw [← intact, readFour,
      show ((0 : Word).truncate 32).zeroExtend 64 = 0 from rfl] <;>
    simp only [beq_iff_eq] <;>
    rfl

/-- At the join after the optional barrier, the linked code stores the
boxed pointer and returns false with the caller's frame restored. -/
theorem finishError (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word) (why : PushFailure)
    (tok ra sp bp : Word) (mapped : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (text : DisjointRead tok 88 btcdAMD64NextBase btcdAMD64Next.size)
    (slot : DisjointRead tok 88 (sp - 8) 8) (ret : DisjointRead tok 88 sp 8)
    (stack : r 4 = frame sp) (saved : readLE m (sp - 8) 8 = bp)
    (caller : readLE m sp 8 = ra) (receiver : r 12 = tok) :
    Finishes ⟨Pair.joinPC (.failure why), r, f, m, fs⟩ (fun t => t.pc = ra ∧ t.regs 4 = sp + 8 ∧
      t.regs 5 = bp ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧
      t.regs 47 = r 47 ∧ t.regs 0 = 0 ∧
      t.mem = store64 m (tok + 80) (r 0)) := by
  have last := mapped_store (off := 80) (n := 8) (v := r 0) text (by decide) mapped
  have back := ((slot.storeField 80 8 (by decide)).read_store m (r 0)).trans saved
  have pc := ((ret.storeField 80 8 (by decide)).read_store m (r 0)).trans caller
  cases why <;> dsimp only [Pair.joinPC] <;> x86_block mapped <;>
    simp only [zeroAdd, receiver] <;> x86_block last <;>
    simp only [stack, frame, ← BitVec.add_assoc, BitVec.sub_add_cancel] <;>
    exact ⟨pc, trivial, back⟩

/-- After runtime.convT, the disabled-barrier path installs the returned
object, makes the error interface non-nil and returns false to the caller. -/
theorem returns_error (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word)
    (why : PushFailure) (tok ra sp bp : Word)
    (mapped : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (text : DisjointRead tok 88 btcdAMD64NextBase btcdAMD64Next.size)
    (slot : DisjointRead tok 88 (sp - 8) 8) (ret : DisjointRead tok 88 sp 8)
    (stack : r 4 = frame sp) (saved : readLE m (sp - 8) 8 = bp)
    (caller : readLE m sp 8 = ra) (receiver : readLE m (frame sp + 120) 8 = tok)
    (flag : DisjointRead tok 88 btcdAMD64Barrier 4)
    (disabled : readLE m btcdAMD64Barrier 4 = 0) :
    Finishes ⟨afterBox why, r, f, m, fs⟩ (fun t => t.pc = ra ∧ t.regs 4 = sp + 8 ∧
      t.regs 5 = bp ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧
      t.regs 47 = r 47 ∧ t.regs 0 = 0 ∧
      t.mem = setError m tok btcdAMD64ErrorITabBase (r 0) ∧
      HasError t.mem tok btcdAMD64ErrorITabBase (r 0)) := by
  have first := mapped_store (off := 72) (n := 8) (v := btcdAMD64ErrorITabBase)
    text (by decide) mapped
  obtain ⟨⟨pc, cur, flags, heap, base⟩, path, branch, mem, rsp, g, tok', obj, seg, lo, hi⟩ :=
    testError r f m fs why tok sp mapped text stack receiver flag
  dsimp only at branch mem rsp g tok' obj seg lo hi
  rw [ite_eq_left disabled] at branch
  subst pc heap base
  obtain ⟨b, t, rest, ret, last, back, sp', rbp, thread, tls, low, high, no, out⟩ :=
    finishError cur flags _ fs why tok ra sp bp first text slot ret rsp
      (((slot.storeField 72 8 (by decide)).read_store _ _).trans saved)
      (((ret.storeField 72 8 (by decide)).read_store _ _).trans caller) tok'
  rw [obj] at out
  exact ⟨b, t, path.trans rest, ret, last, back, sp', rbp, thread.trans g, tls,
    low.trans lo, high.trans hi, no, out,
    out.symm ▸ has_error m tok btcdAMD64ErrorITabBase (r 0) (by decide)⟩

end BtcLean.Impl.ISA.X86.Next
