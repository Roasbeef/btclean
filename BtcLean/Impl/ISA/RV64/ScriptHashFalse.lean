import BtcLean.Impl.ISA.RV64.ExecuteFalse
import BtcLean.Impl.ISA.RV64.ScriptHashDropped

/-!
  # A false result of a spend on RV64, with the Go heap

  The final check makes an error for a false top item, and the runtime copies
  it to the heap.

  Checked claims:
  * Every run returns a non-nil error to the loop.
  * Only free memory and the stack below the frame of the loop change.
-/

namespace BtcLean.Impl.ISA.RV64.ScriptHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.SavedStack

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {a : StackArea} {post : State → Prop}
  {I : Word → Prop} {m : Memory} {r : Nat → Word} {g back : Word}

/-- After a false item, every run of the check returns an error to its caller.
The area ends below the frame of that caller. -/
theorem falseRun (boxes : Boxes p lib H) (f : GoFrame p H a g I m m) (deep : 48 ≤ a.depth)
    (check : Linked p I m (btcdRV64CheckErrorConditionBase, btcdRV64CheckErrorCondition))
    (jump : Linked p I m (btcdRV64ConvTTrampolineBase, btcdRV64ConvTTrampoline))
    (convert : Linked p I m (btcdRV64ConvTBase, btcdRV64ConvT))
    (type : Span p.readable btcdRV64ScriptErrorTypeBase btcdRV64ScriptErrorType.size ∧
      Span I btcdRV64ScriptErrorTypeBase btcdRV64ScriptErrorType.size ∧
      Mapped btcdRV64ScriptErrorTypeBase btcdRV64ScriptErrorType m)
    (top : r 2 = a.sp - word 48) (thread : r 27 = g) (no : r 10 = 0) (nil : r 11 = 0)
    (saved : readLE m (a.sp - word 48) 8 = back) (even : back &&& ~~~1 = back)
    (room : H.charge 24 ≤ H.room m)
    (next : ∀ t, t.pc = back → t.regs 2 = a.sp → t.regs 27 = g →
      t.regs 10 = btcdRV64ErrorITabBase → StackArea.Step H a (H.charge 24) m t.mem →
      Served p lib post t) :
    Served p lib post ⟨btcdRV64CheckErrorConditionBase + 282, r, m⟩ := by
  have held := f.held
  have down : a.sp - word 48 + word 48 = a.sp := BitVec.sub_add_cancel _ _
  have write := held.low held.write deep (n := 48) (by omega)
  have read := held.low held.read deep (n := 48) (by omega)
  have align : (a.sp - word 48).toNat % 8 = 0 := by
    have := f.aligned
    have := held.deep
    have low := a.sp.isLt
    rw [word, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have apart {b : Word} {k : Nat} (span : Span I b k) : DisjointRead (a.sp - word 48) 48 b k :=
    fun i hi => held.off_low (f.off _ (span.2 i hi)) deep (by omega)
  refine Served.block (requestFalse check.2.2 check.1 (apart check.2.1) jump.2.2 jump.1
    (apart jump.2.1) write align top no nil) fun s req => ?_
  obtain ⟨pc, dest, sp1, g1, ty, arg, mem⟩ := req
  have step0 := stepFramed held (mem ▸ falseStores_framed m (a.sp - word 48)) deep (by omega)
  have f0 := GoFrame.stepped f step0
  have ask : BoxCall p s := {
    pc := pc
    loaded := f0.mapped convert.2.1 convert.2.2
    even := by rw [dest]; decide
    type := ⟨ty.trans (by decide +kernel), f0.mapped type.2.1 type.2.2⟩
    read := type.1
    value := by
      rw [arg]
      refine ⟨?_, by simpa using read.field 24 24 (by decide)⟩
      rw [BitVec.toNat_add]
      simp only [BitVec.reduceToNat]
      omega }
  have high : H.floor ≤ (s.regs 2).toNat := by
    have := held.deep
    have := a.sp.isLt
    rw [sp1, word, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  refine boxes.enter ask high (by have := step0.grown.room; omega) fun t tpc reply => ?_
  have fence (x : Word) (off : a.Off x) : 16 ≤ (x - (a.sp - word 48 + 8)).toNat := by
    have low := held.off_low (k := 48) (n := 48) off deep (by omega)
    have : x - (a.sp - word 48 + 8) = x - (a.sp - word 48) - word 8 := by
      rw [BitVec.sub_sub]
      rfl
    rw [this]
    generalize x - (a.sp - word 48) = y at low ⊢
    rw [word, BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := y.isLt
    omega
  have step1 : StackArea.Step H a (H.charge 24) s.mem t.mem := ⟨reply.grown, fun x safe off =>
    reply.kept x (by rw [sp1]; exact held.safe safe deep) (by rw [sp1]; exact fence x off)⟩
  have f1 := GoFrame.stepped f0 step1
  have frame := (f0.callee (k := 48) (d := 0) (top := 48) (by omega) (by omega) rfl).used.area
  have link1 : readLE t.mem (a.sp - word 48) 8 = readLE s.mem (a.sp - word 48) 8 := by
    refine Taproot.read_kept (P := fun x => ∃ i, i < 8 ∧ x = a.sp - word 48 + word i) ?_
      ⟨by have := read.1; omega, fun i hi => ⟨i, hi, rfl⟩⟩
    rintro x ⟨i, hi, rfl⟩
    refine reply.kept _ (by rw [sp1]; exact frame.2 i (by dsimp only [StackArea.callee]; omega)) ?_
    rw [sp1]
    generalize a.sp - word 48 = y
    simp only [word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.reduceToNat]
    omega
  have link0 : readLE s.mem (a.sp - word 48) 8 = back := by
    rw [mem]
    exact (falseStores_fields m _).1.trans saved
  have caller : DataAccess p.readable (a.sp - word 48) 8 :=
    ⟨align, by simpa [word] using read.field 0 8 (by decide)⟩
  have ret := leaveFalse (r := t.regs) (f1.mapped check.2.1 check.2.2) check.1
    (reply.stack.trans sp1) (link1.trans link0) even caller
  rw [← show t.pc = _ from tpc.trans dest] at ret
  obtain ⟨_, u, path, _, last, upc, usp, ug, umem, tab, -⟩ := ret
  refine .code (path.tail last) (next u upc (usp.trans down)
    (ug.trans (reply.thread.trans g1 |>.trans thread)) tab ?_)
  rw [umem]
  simpa using step0.trans step1

end BtcLean.Impl.ISA.RV64.ScriptHash
