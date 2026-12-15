import BtcLean.Impl.ISA.RV64.EngineWitnessCloneLaunch
import BtcLean.Impl.ISA.RV64.ExecuteCloneLoop

/-!
  # Initializing the input-copy cursor

  Checked claims:
  * The input table and count are both read from the original message.
  * The allocated row base is written to the stack.
  * The loop begins at zero with equal source and destination counts.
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

variable {first second third : Memory} {s x y z : State}

/-- The checked transition from the third runtime return to the first loop test. -/
structure CloneCursor (body : TxBody) (y z : State) : Prop where
  /-- Only old permissions are needed for the setup. -/
  trace : CheckedTrace permissions y z
  /-- The program is at the input loop condition. -/
  pc : z.pc = btcdRV64ShallowCopyTxBase + 234
  /-- The helper retains its caller stack and thread. -/
  caller : z.regs 2 = cloneSP ∧ z.regs 27 = 0x6000
  /-- The message pointer is the engine's copy of the selected transaction. -/
  tx : z.regs 5 = window 0 + 8
  /-- The source vector still points to the old table. -/
  source : z.regs 6 = 0x1000000
  /-- The length comes from the message. -/
  count : z.regs 7 = word body.inputs.val.length
  /-- The record count comes from the saved request. -/
  length : z.regs 8 = word body.inputs.val.length
  /-- No input has been visited yet. -/
  zero : z.regs 9 = 0
  /-- The actual returned pointer points to the new record array. -/
  dest : z.regs 10 = TxCopy.inputRows
  /-- The helper saves the base address and source length. -/
  mem : z.mem = storeLE 8 (storeLE 8 y.mem (cloneSP + 224) TxCopy.inputRows)
    (cloneSP + 64) (word body.inputs.val.length)

/-- The helper reaches its first loop condition with row zero selected,
using a fresh array large enough for all original records. -/
theorem CloneLaunch.cursor (entry : CloneAt body i method ptr code t c)
    (run : CloneLaunch body entry.space first second third c a b u v s x y) :
    ∃ z, CloneCursor body y z := by
  have image := entry.clone.after run.kept.kept
  obtain ⟨slot, len, _⟩ := run.saved entry
  obtain ⟨z, path, pc, sp, g, tx, src, count, size, zero, dest, mem⟩ :=
    cloneLoop (r := y.regs) image.1 image.2.1
      (separate (by decide) (by decide +kernel) (by decide +kernel))
      (writable (by decide) (by decide)) (readable (by decide)) (by decide)
      (run.array.caller.2.1.trans run.rows.request.stack) slot
      ⟨by decide, readable (by decide)⟩ ⟨by decide, readable (by decide)⟩
      (separate (by decide) (by decide) (by decide)) (separate (by decide) (by decide) (by decide))
  have loc := run.array.caller.1.trans run.rows.request.link
  rw [← loc] at path
  have orig := entry.tx.ins.1
  have n := entry.tx.ins.2.1
  rw [entry.call.arg] at orig
  rw [entry.call.arg, BitVec.add_assoc (window 0 + 8)] at n
  have source : readLE y.mem (window 0 + 8 + 8) 8 = 0x1000000 :=
    (run.kept.1 _ _ (readable (by decide))
      (separate (by decide) (by decide) (by decide))).trans orig
  have total : readLE y.mem (window 0 + 8 + 16) 8 = word body.inputs.val.length :=
    (run.kept.1 _ _ (readable (by decide))
      (separate (by decide) (by decide) (by decide))).trans n
  have ptr : y.regs 10 = TxCopy.inputRows := by
    have valid := entry.tx.valid
    rw [run.array.ptr, CloneArray.address, ite_eq_right (by omega)]
    rfl
  exact ⟨z, path, pc, ⟨sp, g.trans (run.array.caller.2.2.1.trans run.rows.request.thread)⟩,
    tx, src.trans source, count.trans total, size.trans len, zero, dest.trans ptr,
    by rw [mem, ptr, total]⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
