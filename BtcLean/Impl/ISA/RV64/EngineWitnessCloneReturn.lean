import BtcLean.Impl.ISA.RV64.EngineWitnessCloneReturnFields

/-!
  # Returning from the linked transaction copy

  Checked claims:
  * After the output loop, the local copy reaches the return area.
  * The checked RET restores the signing stack and resumes at +136
    with the eight fields of the copied header in the argument registers.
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

variable {j y z : State}

/-- The return restores the caller and changes only the eight return slots. -/
structure CloneReturn (body : TxBody) (y z : State) : Prop where
  /-- The helper returns on the path that copied its header. -/
  ret : Returns permissions y (· = z)
  /-- The return link selects the signing continuation. -/
  pc : z.pc = btcdRV64CalcSignatureHashBase + 136
  /-- The caller's stack and thread are restored. -/
  caller : z.regs 2 = signingSP ∧ z.regs 27 = 0x6000
  /-- The registers encode the two allocated tables and both scalars. -/
  fields : CloneRegisters body z.regs
  /-- No other memory changes after the output loop. -/
  frame : Framed y.mem z.mem (cloneSP + 72) 64

/-- The checked copy and epilogue deliver the local transaction at +136. -/
theorem CloneOutput.deliver (entry : CloneAt body i method ptr code t c)
    (full : CloneOutput body i c.mem body.outputs.val.length j)
    (loc : y.pc = btcdRV64ShallowCopyTxBase + 628) (regs : y.regs = j.regs)
    (mem : y.mem = j.mem) : ∃ z, CloneReturn body y z := by
  have original : CloneFrame c.mem y.mem := mem.symm ▸ full.kept
  have img := entry.clone.after original.kept
  have top : y.regs 2 = cloneSP := regs.symm ▸ full.caller.1
  have safe : DisjointRead (cloneSP + 72) 64 btcdRV64ShallowCopyTxBase
      btcdRV64ShallowCopyTx.size :=
    separate (by decide) (by decide +kernel) (by decide +kernel)
  obtain ⟨b, path, pc, sp, g, moved⟩ :=
    cloneDeliver img.1 img.2.1 top safe (readable (by decide))
      (writable (by decide) (by decide)) (by decide) (by decide)
  rw [← loc] at path
  have frame : Framed y.mem b.mem (cloneSP + 72) 64 := by
    rw [moved]
    exact cloneReturn_frame
  have lastImage := frame.mapped safe img.1
  have link : readLE b.mem cloneSP 8 = btcdRV64CalcSignatureHashBase + 136 := by
    rw [frame _ _ (separate (by decide) (by decide) (by decide)), mem, full.link]
  obtain ⟨last, z, endPath, decoded, step, back, stack, thread, version, ins,
    count, cap, outs, len, room, lock, unchanged⟩ :=
    cloneDeliverExit lastImage img.2.1 sp (readable (by decide)) (by decide) link
  rw [← pc] at endPath
  have fields : CloneLocal body y.mem := mem.symm ▸ full.fields
  obtain ⟨v, a, n, k, x, l, w, r⟩ := fields.returned moved
  refine ⟨z, ⟨last, z, path.trans endPath, decoded, step, rfl⟩, back,
    ⟨stack.trans (by decide), ?_⟩, ⟨?_, ins.trans a, count.trans n, cap.trans k, outs.trans x,
    len.trans l, room.trans w, lock.trans r⟩, ?_⟩
  · rw [thread, g, regs, full.caller.2]
  · rw [version, v]
    simp
  rw [unchanged]
  exact frame

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
