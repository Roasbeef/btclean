import BtcLean.Impl.ISA.RV64.NextBoxAccess

/-!
  # Checked RV64 error publication

  Once convT returns, Next reloads its receiver from the spill
  slot. With the write barrier off it installs both error words
  and returns false without another runtime call.

  Checked claims:
  * Every conversion continuation stores the linked itab and boxed
    pointer and returns zero with the caller's frame restored.
-/

namespace BtcLean.Impl.ISA.RV64.Next

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 16384

variable {p : Permissions}

/-- With the barrier off, the itab store and flag test leave the receiver
and boxed pointer ready for the final store. -/
private theorem checkedTestError (r : Nat → Word) (m : Memory) (why : PushFailure)
    (tok sp : Word) (mapped : Text.Mapped btcdRV64NextBase btcdRV64Next m)
    (ex : TextAccess p btcdRV64NextBase btcdRV64Next.size)
    (spill : DataAccess p.readable (frame sp + 112) 8)
    (write : Span p.writable tok 88) (addr : tok.toNat % 8 = 0)
    (barrier : DataAccess p.readable btcdRV64Barrier 4)
    (text : DisjointRead tok 88 btcdRV64NextBase btcdRV64Next.size)
    (stack : r 2 = frame sp) (receiver : readLE m (frame sp + 112) 8 = tok)
    (flag : DisjointRead tok 88 btcdRV64Barrier 4)
    (disabled : readLE m btcdRV64Barrier 4 = 0) :
    CheckedArrives p ⟨afterBox why, r, m⟩ (fun t =>
      t.pc = Pair.joinPC (.failure why) ∧
      t.mem = store64 m (tok + 72) btcdRV64ErrorITabBase ∧ t.regs 2 = frame sp ∧
      t.regs 27 = r 27 ∧ t.regs 6 = tok ∧ t.regs 10 = r 10) := by
  have first := mapped_store (off := 72) (n := 8) (v := btcdRV64ErrorITabBase)
    text (by decide) mapped
  have read : DisjointRead (tok + 72) 8 btcdRV64Barrier 4 := flag.storeField 72 8 (by decide)
  have intact := (read.read_store m btcdRV64ErrorITabBase).trans disabled
  -- Keep the fetch proof last so assumption never unfolds the linked itab.
  have exec := ex
  cases why <;> dsimp only [afterBox, Pair.joinPC] <;>
    rv_block mapped <;> rw [stack, receiver] <;>
    refine ⟨spill, Spend.rvSlot write addr (by decide) (by decide) (by decide), ?_⟩ <;>
    rv_block first <;>
    refine ⟨barrier, _, .refl, ?_, rfl, stack, rfl, rfl, rfl⟩ <;>
    dsimp only [State.pc] <;>
    erw [intact, ite_eq_left (by decide)] <;>
    rfl

/-- At the join after the optional barrier, the linked code stores the
boxed pointer and returns false with the caller's frame restored. -/
private theorem checkedFinishError (r : Nat → Word) (m : Memory) (why : PushFailure)
    (tok ra sp : Word) (mapped : Text.Mapped btcdRV64NextBase btcdRV64Next m)
    (ex : TextAccess p btcdRV64NextBase btcdRV64Next.size)
    (link : DataAccess p.readable (frame sp) 8)
    (write : Span p.writable tok 88) (addr : tok.toNat % 8 = 0)
    (text : DisjointRead tok 88 btcdRV64NextBase btcdRV64Next.size)
    (slot : DisjointRead tok 88 (frame sp) 8)
    (stack : r 2 = frame sp) (saved : readLE m (frame sp) 8 = ra)
    (aligned : ra &&& ~~~1 = ra) (receiver : r 6 = tok) :
    RunToRet (some p) ⟨Pair.joinPC (.failure why), r, m⟩ (fun t => t.pc = ra ∧ t.regs 1 = ra ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = 0 ∧
      t.mem = store64 m (tok + 80) (r 10)) := by
  have exec : Need (some p) (fun p => TextAccess p btcdRV64NextBase btcdRV64Next.size) :=
    Need.some.mpr ex
  have restored : frame sp + 104 = sp := by
    unfold frame
    rw [BitVec.add_assoc]
    exact BitVec.add_zero sp
  have last := mapped_store (off := 80) (n := 8) (v := r 10) text (by decide) mapped
  have ret := ((slot.storeField 80 8 (by decide)).read_store m (r 10)).trans saved
  cases why <;> dsimp only [Pair.joinPC] <;> rv_block mapped <;>
    rw [receiver] <;>
    refine ⟨Spend.rvSlot write addr (by decide) (by decide) (by decide), ?_⟩ <;>
    rv_block last <;> rw [stack, restored] <;>
    erw [ret, aligned] <;> exact ⟨link, rfl, rfl, rfl, trivial⟩

/-- After runtime.convT, the disabled-barrier path installs the returned
object, makes the error interface non-nil and returns false to the caller. -/
theorem checked_publish_error (r : Nat → Word) (m : Memory) (why : PushFailure) (tok ra sp : Word)
    (mapped : Text.Mapped btcdRV64NextBase btcdRV64Next m)
    (ex : TextAccess p btcdRV64NextBase btcdRV64Next.size)
    (reload : DataAccess p.readable (frame sp) 8)
    (spill : DataAccess p.readable (frame sp + 112) 8)
    (write : Span p.writable tok 88) (addr : tok.toNat % 8 = 0)
    (barrier : DataAccess p.readable btcdRV64Barrier 4)
    (text : DisjointRead tok 88 btcdRV64NextBase btcdRV64Next.size)
    (slot : DisjointRead tok 88 (frame sp) 8)
    (stack : r 2 = frame sp) (saved : readLE m (frame sp) 8 = ra)
    (aligned : ra &&& ~~~1 = ra) (receiver : readLE m (frame sp + 112) 8 = tok)
    (flag : DisjointRead tok 88 btcdRV64Barrier 4)
    (disabled : readLE m btcdRV64Barrier 4 = 0) :
    Returns p ⟨afterBox why, r, m⟩ (fun t => t.pc = ra ∧ t.regs 1 = ra ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = 0 ∧
      t.mem = setError m tok btcdRV64ErrorITabBase (r 10) ∧
      HasError t.mem tok btcdRV64ErrorITabBase (r 10)) := by
  have first := mapped_store (off := 72) (n := 8) (v := btcdRV64ErrorITabBase)
    text (by decide) mapped
  obtain ⟨⟨pc, cur, heap⟩, path, branch, mem, rsp, g, tok', obj⟩ :=
    checkedTestError r m why tok sp mapped ex spill write addr barrier text stack receiver
      flag disabled
  dsimp only at branch mem rsp g tok' obj
  subst pc heap
  obtain ⟨b, t, rest, ret, last, back, link, sp', thread, no, out⟩ :=
    checkedFinishError cur _ why tok ra sp first ex reload write addr text slot rsp
      (((slot.storeField 72 8 (by decide)).read_store _ _).trans saved)
      aligned tok'
  rw [obj] at out
  exact ⟨b, t, path.trans rest, ret, last, back, link, sp', thread.trans g, no, out,
    out.symm ▸ has_error m tok btcdRV64ErrorITabBase (r 10) (by decide)⟩

end BtcLean.Impl.ISA.RV64.Next
