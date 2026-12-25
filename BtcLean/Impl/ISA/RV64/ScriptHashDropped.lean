import BtcLean.Impl.ISA.RV64.GoBox
import BtcLean.Impl.ISA.RV64.ExecuteDropped
import BtcLean.Impl.ISA.RV64.SavedStackGet

/-!
  # The end of a script on RV64, with the Go heap

  Step always calls DropN on the empty alternate stack. DropN makes an error,
  and the runtime copies it to the heap. Step ignores the error.

  Checked claims:
  * Every run returns to Step.
  * Only free memory and the stack below Step's frame change.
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
  {I : Word → Prop} {m : Memory} {r : Nat → Word} {g : Word}

/-- Every run of DropN on the empty stack returns to Step. -/
theorem dropRun (boxes : Boxes p lib H) (f : GoFrame p H a g I m m) (deep : 56 ≤ a.depth)
    (method : Linked p I m (btcdRV64DropNBase, btcdRV64DropN))
    (jump : Linked p I m (btcdRV64ConvTTrampolineBase, btcdRV64ConvTTrampoline))
    (convert : Linked p I m (btcdRV64ConvTBase, btcdRV64ConvT))
    (type : Span p.readable btcdRV64ScriptErrorTypeBase btcdRV64ScriptErrorType.size ∧
      Span I btcdRV64ScriptErrorTypeBase btcdRV64ScriptErrorType.size ∧
      Mapped btcdRV64ScriptErrorTypeBase btcdRV64ScriptErrorType m)
    (link : r 1 = btcdRV64EngineStepBase + 292) (top : r 2 = a.sp) (thread : r 27 = g)
    (empty : r 11 = 0) (room : H.charge 24 ≤ H.room m)
    (next : ∀ t, t.pc = btcdRV64EngineStepBase + 292 → t.regs 2 = a.sp → t.regs 27 = g →
      StackArea.Step H a (H.charge 24) m t.mem → Served p lib post t) :
    Served p lib post ⟨btcdRV64DropNBase, r, m⟩ := by
  have held := f.held
  have down : a.sp - word 56 + word 56 = a.sp := BitVec.sub_add_cancel _ _
  have write := held.low held.write deep (n := 56) (by omega)
  have read := held.low held.read deep (n := 56) (by omega)
  have align : (a.sp - word 56).toNat % 8 = 0 := by
    have := f.aligned
    have := held.deep
    have low := a.sp.isLt
    rw [word, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have apart {b : Word} {k : Nat} (span : Span I b k) : DisjointRead (a.sp - word 56) 56 b k :=
    fun i hi => held.off_low (f.off _ (span.2 i hi)) deep (by omega)
  refine Served.block (requestDrop method.2.2 method.1 (apart method.2.1) jump.2.2 jump.1
    (apart jump.2.1) write align (top.trans down.symm)
    (by rw [thread]; exact ⟨f.guard.1, f.guard.2.1⟩)
    (by rw [thread, show a.sp - word 56 + 56 = a.sp from down]; have := f.bound; omega) empty)
    fun s req => ?_
  obtain ⟨pc, dest, sp1, g1, ty, arg, writes, saved, -⟩ := req
  have step0 := stepFramed held writes deep (by omega)
  have f0 := GoFrame.stepped f step0
  have ask : BoxCall p s := {
    pc := pc
    loaded := f0.mapped convert.2.1 convert.2.2
    even := by rw [dest]; decide
    type := ⟨ty.trans (by decide +kernel), f0.mapped type.2.1 type.2.2⟩
    read := type.1
    value := by
      rw [arg]
      refine ⟨?_, by simpa using read.field 32 24 (by decide)⟩
      rw [BitVec.toNat_add]
      simp only [BitVec.reduceToNat]
      omega }
  have high : H.floor ≤ (s.regs 2).toNat := by
    have := held.deep
    have := a.sp.isLt
    rw [sp1, word, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  refine boxes.enter ask high (by have := step0.grown.room; omega) fun t tpc reply => ?_
  have fence (x : Word) (off : a.Off x) : 16 ≤ (x - (a.sp - word 56 + 8)).toNat := by
    have low := held.off_low (k := 56) (n := 56) off deep (by omega)
    have : x - (a.sp - word 56 + 8) = x - (a.sp - word 56) - word 8 := by
      rw [BitVec.sub_sub]
      rfl
    rw [this]
    generalize x - (a.sp - word 56) = y at low ⊢
    rw [word, BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := y.isLt
    omega
  have step1 : StackArea.Step H a (H.charge 24) s.mem t.mem := ⟨reply.grown, fun x safe off =>
    reply.kept x (by rw [sp1]; exact held.safe safe deep) (by rw [sp1]; exact fence x off)⟩
  have f1 := GoFrame.stepped f0 step1
  have frame := (f0.callee (k := 56) (d := 0) (top := 56) (by omega) (by omega) rfl).used.area
  have link1 : readLE t.mem (a.sp - word 56) 8 = readLE s.mem (a.sp - word 56) 8 := by
    refine Taproot.read_kept (P := fun x => ∃ i, i < 8 ∧ x = a.sp - word 56 + word i) ?_
      ⟨by have := read.1; omega, fun i hi => ⟨i, hi, rfl⟩⟩
    rintro x ⟨i, hi, rfl⟩
    refine reply.kept _ (by rw [sp1]; exact frame.2 i (by dsimp only [StackArea.callee]; omega)) ?_
    rw [sp1]
    generalize a.sp - word 56 = y
    simp only [word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.reduceToNat]
    omega
  have caller : DataAccess p.readable (a.sp - word 56) 8 :=
    ⟨align, by simpa [word] using read.field 0 8 (by decide)⟩
  have ret := leaveDrop (r := t.regs) (f1.mapped method.2.1 method.2.2) method.1
    (reply.stack.trans sp1) (link1.trans saved) (by rw [link]; decide) caller
  rw [← show t.pc = _ from tpc.trans dest] at ret
  obtain ⟨_, u, path, _, last, upc, usp, ug, umem, -⟩ := ret
  refine .code (path.tail last) (next u (upc.trans link) (usp.trans down)
    (ug.trans (reply.thread.trans g1 |>.trans thread)) ?_)
  rw [umem]
  simpa using step0.trans step1

end BtcLean.Impl.ISA.RV64.ScriptHash
