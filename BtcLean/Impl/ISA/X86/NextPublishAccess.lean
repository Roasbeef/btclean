import BtcLean.Impl.ISA.X86.NextMalformedAccess
import BtcLean.Impl.ISA.X86.Publish

/-!
  # Checked publication of an x86-64 Go error interface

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

open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 16384

variable {p : Permissions}

private theorem zeroAdd (w : Word) : 0 + w = w := BitVec.zero_add w

/-- The itab precedes the branch. The receiver and the boxed pointer
are available on either side of the test. -/
private theorem checkedTestError (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word)
    (why : PushFailure)
    (tok sp : Word) (mapped : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (ex : UserSpan p.executable btcdAMD64NextBase btcdAMD64Next.size)
    (write : UserSpan p.writable tok 88)
    (text : DisjointRead tok 88 btcdAMD64NextBase btcdAMD64Next.size)
    (reload : UserSpan p.readable (frame sp + 120) 8)
    (barrier : UserSpan p.readable btcdAMD64Barrier 4)
    (stack : r 4 = frame sp) (receiver : readLE m (frame sp + 120) 8 = tok)
    (flag : DisjointRead tok 88 btcdAMD64Barrier 4) :
    CheckedArrives p ⟨afterBox why, r, f, m, fs⟩ (fun t =>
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
    x86_block mapped <;> simp only [zeroAdd, stack, receiver] <;>
    refine ⟨reload, Spend.xSlot write (by decide), ?_⟩ <;>
    x86_block first <;>
    refine ⟨barrier, by dsimp only; split <;> decide, _, .refl, ?_, rfl, stack, rfl, rfl,
      rfl, rfl, rfl, rfl⟩ <;>
    dsimp only [State.pc] <;>
    rw [← intact, readFour,
      show ((0 : Word).truncate 32).zeroExtend 64 = 0 from rfl] <;>
    simp only [beq_iff_eq] <;>
    rfl

/-- At the join after the optional barrier, the linked code stores the
boxed pointer and returns false with the caller's frame restored. -/
private theorem checkedFinishError (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word)
    (why : PushFailure)
    (tok ra sp bp : Word) (mapped : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (ex : UserSpan p.executable btcdAMD64NextBase btcdAMD64Next.size)
    (write : UserSpan p.writable tok 88)
    (text : DisjointRead tok 88 btcdAMD64NextBase btcdAMD64Next.size)
    (bpRead : UserSpan p.readable (sp - 8) 8) (link : UserSpan p.readable sp 8)
    (canonical : ra.toNat < 2 ^ 47)
    (slot : DisjointRead tok 88 (sp - 8) 8) (ret : DisjointRead tok 88 sp 8)
    (stack : r 4 = frame sp) (saved : readLE m (sp - 8) 8 = bp)
    (caller : readLE m sp 8 = ra) (receiver : r 12 = tok) :
    RunToRet (some p) ⟨Pair.joinPC (.failure why), r, f, m, fs⟩ (fun t =>
      t.pc = ra ∧ t.regs 4 = sp + 8 ∧
      t.regs 5 = bp ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧
      t.regs 47 = r 47 ∧ t.regs 0 = 0 ∧
      t.mem = store64 m (tok + 80) (r 0)) := by
  have exec : Need (some p) (fun p => UserSpan p.executable btcdAMD64NextBase btcdAMD64Next.size) :=
    Need.some.mpr ex
  have last := mapped_store (off := 80) (n := 8) (v := r 0) text (by decide) mapped
  have back := ((slot.storeField 80 8 (by decide)).read_store m (r 0)).trans saved
  have pc := ((ret.storeField 80 8 (by decide)).read_store m (r 0)).trans caller
  have target := canonical
  rw [← pc] at target
  cases why <;> dsimp only [Pair.joinPC] <;> x86_block mapped <;>
    simp only [zeroAdd, receiver] <;> refine ⟨Spend.xSlot write (by decide), ?_⟩ <;>
    x86_block last <;>
    simp only [stack, frame, ← BitVec.add_assoc, BitVec.sub_add_cancel] <;>
    exact ⟨bpRead, link, target, pc, trivial, back⟩

/-- After runtime.convT, the disabled-barrier path installs the returned
object, makes the error interface non-nil and returns false to the caller. -/
theorem checked_publish_error (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word)
    (why : PushFailure) (tok ra sp bp : Word)
    (mapped : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (ex : UserSpan p.executable btcdAMD64NextBase btcdAMD64Next.size)
    (write : UserSpan p.writable tok 88)
    (text : DisjointRead tok 88 btcdAMD64NextBase btcdAMD64Next.size)
    (bpRead : UserSpan p.readable (sp - 8) 8) (link : UserSpan p.readable sp 8)
    (canonical : ra.toNat < 2 ^ 47)
    (slot : DisjointRead tok 88 (sp - 8) 8) (ret : DisjointRead tok 88 sp 8)
    (stack : r 4 = frame sp) (saved : readLE m (sp - 8) 8 = bp)
    (caller : readLE m sp 8 = ra) (receiver : readLE m (frame sp + 120) 8 = tok)
    (flag : DisjointRead tok 88 btcdAMD64Barrier 4)
    (reload : UserSpan p.readable (frame sp + 120) 8)
    (barrier : UserSpan p.readable btcdAMD64Barrier 4)
    (disabled : readLE m btcdAMD64Barrier 4 = 0) :
    Returns p ⟨afterBox why, r, f, m, fs⟩ (fun t => t.pc = ra ∧ t.regs 4 = sp + 8 ∧
      t.regs 5 = bp ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧
      t.regs 47 = r 47 ∧ t.regs 0 = 0 ∧
      t.mem = setError m tok btcdAMD64ErrorITabBase (r 0) ∧
      HasError t.mem tok btcdAMD64ErrorITabBase (r 0)) := by
  have first := mapped_store (off := 72) (n := 8) (v := btcdAMD64ErrorITabBase)
    text (by decide) mapped
  obtain ⟨_, ⟨pc, cur, flags, heap, base⟩, path, branch, mem, rsp, g, tok', obj, seg, lo, hi⟩ :=
    checkedTestError r f m fs why tok sp mapped ex write text reload barrier stack receiver flag
  dsimp only at branch mem rsp g tok' obj seg lo hi
  rw [ite_eq_left disabled] at branch
  subst pc heap base
  obtain ⟨b, t, rest, ret, last, back, sp', rbp, thread, tls, low, high, no, out⟩ :=
    checkedFinishError cur flags _ fs why tok ra sp bp first ex write text bpRead link
      canonical slot ret rsp
      (((slot.storeField 72 8 (by decide)).read_store _ _).trans saved)
      (((ret.storeField 72 8 (by decide)).read_store _ _).trans caller) tok'
  rw [obj] at out
  exact ⟨b, t, path.trans rest, ret, last, back, sp', rbp, thread.trans g, tls,
    low.trans lo, high.trans hi, no, out,
    out.symm ▸ has_error m tok btcdAMD64ErrorITabBase (r 0) (by decide)⟩

end BtcLean.Impl.ISA.X86.Next
