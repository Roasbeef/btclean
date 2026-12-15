import BtcLean.Impl.ISA.RV64.EngineWitnessCloneTypes
import BtcLean.Impl.ISA.RV64.ExecuteCloneOutput

/-!
  # The second table request from the measured transaction

  Checked claims:
  * The continuation stores the first table pointer, reloads the same
    transaction and reaches the output request through its trampoline.
  * It uses the original output count twice, including when zero.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

/-- From the first allocator return, two saves and the actual load
of the output count lead to the second linked request. -/
structure CloneTables (body : TxBody) (b u : State) : Prop where
  /-- Only pre-existing permissions are needed in this interval. -/
  trace : CheckedTrace permissions b u
  /-- The next mapped entry consumes an output-pointer descriptor. -/
  request : CloneRequest (p := permissions) cloneSP 114 0x4c12a0 body.outputs.val.length u
  /-- The first result and exact second count are stored in the frame. -/
  mem : u.mem = storeLE 8 (storeLE 8 b.mem (cloneSP + 224) TxCopy.inputTable)
    (cloneSP + 56) (word body.outputs.val.length)

/-- All three pointer-table arguments and the original helper link
lie outside the stack bytes allowed to the allocator. -/
theorem CloneReply.saved (entry : CloneAt body i method ptr code t c)
    (first : CloneReserve body.inputs.val.length c a)
    (answer : CloneReply .inPtrs body.inputs.val.length entry.space.inputPointers scratch a b) :
    readLE b.mem (cloneSP + 64) 8 = word body.inputs.val.length ∧
    readLE b.mem (cloneSP + 240) 8 = window 0 + 8 ∧
    readLE b.mem cloneSP 8 = btcdRV64CalcSignatureHashBase + 136 := by
  obtain ⟨len, src, link⟩ := first.saved entry
  exact ⟨(answer.read (by decide) (by decide)).trans len,
    (answer.read (by decide) (by decide)).trans src,
    (answer.read (by decide) (by decide)).trans link⟩

/-- The two new stores leave every external byte and the signing link intact. -/
theorem CloneTables.kept (tables : CloneTables body b u) : CloneFrame b.mem u.mem := by
  rw [tables.mem]
  apply CloneFrame.stack
  · iterate 2 apply Framed.write (by decide)
    exact fun _ _ _ => rfl
  iterate 2 rw [DisjointRead.read_store (separate (by decide) (by decide) (by decide))]

/-- The first table pointer is nonempty because an input was selected.
The second count is read from the original output slice. -/
theorem CloneReply.output (entry : CloneAt body i method ptr code t c)
    (first : CloneReserve body.inputs.val.length c a)
    (answer : CloneReply .inPtrs body.inputs.val.length entry.space.inputPointers scratch a b) :
    ∃ u, CloneTables body b u := by
  have keep := first.kept.trans answer.kept
  have image := entry.clone.after keep.kept
  obtain ⟨v, path, target, link, top, thread, kind, len, cap, stores⟩ :=
    cloneOutput (r := b.regs) image.1 image.2.1
      (separate (by decide) (by decide +kernel) (by decide +kernel))
      (writable (by decide) (by decide)) (readable (by decide)) (by decide)
      (answer.caller.2.1.trans first.request.stack) (answer.saved entry first).2.1
      ⟨by decide, readable (by decide)⟩ (separate (by decide) (by decide) (by decide))
  have location := answer.caller.1.trans first.request.link
  rw [← location] at path
  have source := entry.tx.outs.2.1
  rw [entry.call.arg, BitVec.add_assoc (window 0 + 8)] at source
  have count : readLE b.mem (window 0 + 8 + 40) 8 = word body.outputs.val.length :=
    (keep.1 _ _ (readable (by decide))
      (separate (by decide) (by decide) (by decide))).trans source
  have ptr : b.regs 10 = TxCopy.inputTable := by
    have valid := entry.tx.valid
    rw [answer.ptr, CloneArray.address, ite_eq_right (by omega)]
    rfl
  rw [count] at len cap stores
  have frame : Framed b.mem v.mem cloneSP 248 := by
    rw [stores]
    iterate 2 apply Framed.write (by decide)
    exact fun _ _ _ => rfl
  have installed := entry.stack.after (keep.kept.trans (fun _ _ held gap =>
    frame _ _ (outside (by decide) (by decide) held gap)))
  obtain ⟨u, tail, call, mem⟩ :=
    cloneJump (r := v.regs) installed link top
      (thread.trans (answer.caller.2.2.1.trans first.request.thread)) kind len cap
  rw [← target] at tail
  exact ⟨u, path.trans tail, call, by rw [mem, stores, ptr]⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
