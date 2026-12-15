import BtcLean.Impl.ISA.X86.EngineWitnessCloneResult

/-!
  # The checked transaction copy return

  Checked claims:
  * The epilogue restores the saved caller and presents all
    eight argument registers at +148 in the signing routine.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

/-- The copy helper returns the selected transaction's version, two
new table slices and lock time through the reached stack link. -/
structure CloneReturn (body : TxBody) (y z : State) : Prop where
  /-- The actual RET follows the output loop. -/
  ret : Returns permissions y (· = z)
  /-- The caller resumes just after the copy call. -/
  pc : z.pc = btcdAMD64CalcSignatureHashBase + 148
  /-- The caller's frame, thread and reserved vector survive. -/
  caller : z.regs 4 = signingSP + 8 ∧ z.regs 5 = signingSP + 240 ∧ z.regs 14 = 0x6000 ∧
    z.fsBase = y.fsBase ∧ z.regs 46 = 0 ∧ z.regs 47 = 0
  /-- The register values are the actual outputs from the local copy. -/
  fields : z.regs 0 = body.version.toBitVec.zeroExtend 64 ∧ z.regs 3 = TxCopy.inputTable ∧
    z.regs 1 = word body.inputs.val.length ∧ z.regs 7 = word body.inputs.val.length ∧
    z.regs 6 = CloneArray.outPtrs.address body.outputs.val.length ∧
    z.regs 8 = word body.outputs.val.length ∧ z.regs 9 = word body.outputs.val.length ∧
    z.regs 10 = body.lockTime.toBitVec.zeroExtend 64
  /-- The header destination contains the same eight fields. -/
  result : CloneResult body z.mem
  /-- Only the return area changes after the loop. -/
  frame : Framed y.mem z.mem (cloneSP + 72) 64

/-- The completed output test and its preserved state supply the
adjacent header areas and the actual signing-method link. -/
theorem CloneOutput.deliver (entry : CloneAt body i method ptr code t a)
    (start : CloneRequest body a b)
    (full : CloneOutput body i a b body.outputs.val.length j)
    (pc : y.pc = btcdAMD64ShallowCopyTxBase + 807)
    (regs : y.regs = j.regs) (mem : y.mem = j.mem) :
    ∃ z, CloneReturn body y z := by
  have frame : CloneFrame b.mem y.mem := mem.symm ▸ full.kept
  obtain ⟨image, ex, _⟩ := entry.clone.after (start.kept frame)
  obtain ⟨top, _, gor, _, lo, hi⟩ := full.caller
  have rsp : y.regs 4 = cloneSP + 8 := by rw [regs, top]
  obtain ⟨_, u, path, loc, sp, g, fs, l, h, dst, src, m⟩ :=
    cloneResultStart (f := y.flags) (fs := y.fsBase) image ex rsp
  rw [← pc] at path
  obtain ⟨_, v, copy, next, stack, thread, seg, low, high, put⟩ :=
    cloneResult (f := u.flags) (fs := u.fsBase) (Eval.preserve path image ex) ex
      (separate (by decide) (by decide) (by decide)) (readable (by decide))
      (writable (by decide) (by decide)) src dst
  rw [← loc] at copy
  rw [m] at put
  have localCopy : CloneResult body v.mem := by
    have fields : CloneLocal body y.mem := mem.symm ▸ full.fields
    rw [put]
    exact fields.result
  have saved : Framed y.mem v.mem (cloneSP + 72) 64 := by
    rw [put]
    exact cloneResult_frame _
  have keep := frame.trans (CloneFrame.stack (heap := v.mem)
    (fun _ _ gap => saved _ _ (gap.storeField 72 64 (by decide))))
  obtain ⟨bp, link, _⟩ := start.high entry keep
  obtain ⟨last, z, tail, fetched, step, back, r, p, go, same, small, big, store,
    version, inputs, count, capacity, outputs, length, room, lock⟩ :=
    cloneRet (f := v.flags) (fs := v.fsBase) (Eval.preserve (path.trans copy) image ex)
      ex (readable (by decide)) (stack.trans sp) link
  rw [← next] at tail
  refine ⟨z, ⟨last, z, (path.trans copy).trans tail, fetched, step, rfl⟩, back,
    ⟨r.trans (by decide), p.trans bp, ?_, same.trans (seg.trans fs), ?_, ?_⟩,
    ?_, store.symm ▸ localCopy, store.symm ▸ saved⟩
  · rw [go, thread, g, regs, gor]
  · rw [small, low, l, regs, lo]
  · rw [big, high, h, regs, hi]
  obtain ⟨first, ip, n, bound, op, k, limit, final⟩ := localCopy
  exact ⟨version.trans (congrArg (BitVec.zeroExtend 64) first), inputs.trans ip, count.trans n,
    capacity.trans bound, outputs.trans op, length.trans k, room.trans limit,
    lock.trans (congrArg (BitVec.zeroExtend 64) final)⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
