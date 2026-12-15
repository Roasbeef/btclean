import BtcLean.Impl.ISA.RV64.EngineWitnessCloneFields
import BtcLean.Impl.ISA.RV64.ExecuteCloneClear

/-!
  # Reaching the initialized header

  Checked claims:
  * Both allocator replies feed the header construction.
  * All eight fields agree with the source and the actual new pointers.
  * The header writes preserve the other stack locations.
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

variable {first second : Memory} {s : State}

/-- The output table return precedes the local clear and field writes. -/
structure CloneBuilt (body : TxBody) (v s : State) : Prop where
  /-- All writes are checked with the original permissions. -/
  trace : CheckedTrace permissions v s
  /-- The next operation prepares storage for the input records. -/
  pc : s.pc = btcdRV64ShallowCopyTxBase + 182
  /-- Frame and thread still identify the same invocation. -/
  caller : s.regs 2 = cloneSP ∧ s.regs 27 = 0x6000
  /-- The original transaction has been reloaded. -/
  ptr : s.regs 5 = window 0 + 8
  /-- The local object contains both tables and the original scalar fields. -/
  fields : CloneLocal body s.mem
  /-- The clear and field stores affect only this local. -/
  frame : Framed v.mem s.mem (cloneSP + 136) 64

/-- The local is below the caller link and above the table count words. -/
theorem CloneBuilt.kept (header : CloneBuilt body v s) : CloneFrame v.mem s.mem :=
  CloneFrame.stack (fun _ _ gap => header.frame _ _ (gap.storeField 136 64 (by decide)))
    (header.frame _ _ (separate (by decide) (by decide) (by decide)))

/-- The result of the second allocation is written into the local header
with the actual input table and both original counts. -/
theorem ClonePair.build (entry : CloneAt body i method ptr code t c)
    (start : CloneReserve body.inputs.val.length c a)
    (pair : ClonePair body entry.space first second a b u v) :
    ∃ s, CloneBuilt body v s := by
  have image := entry.clone.after (start.kept.trans pair.kept).kept
  have safe : DisjointRead cloneSP 248 btcdRV64ShallowCopyTxBase btcdRV64ShallowCopyTx.size :=
    separate (by decide) (by decide +kernel) (by decide +kernel)
  have write : Span permissions.writable cloneSP 248 := writable (by decide) (by decide)
  have request := pair.tables.request
  have reply := pair.outputs.caller
  obtain ⟨z, clear, pc, sp, g, out, mem⟩ :=
    cloneClear (r := v.regs) image.1 image.2.1 safe write (by decide)
      (reply.2.1.trans request.stack)
  have location := reply.1.trans request.link
  rw [← location] at clear
  have mapped := image.1.afterStore 64 0 (safe.storeField 136 64 (by decide))
  have src : readLE z.mem (cloneSP + 240) 8 = window 0 + 8 := by
    rw [mem]
    exact (DisjointRead.read_store (separate (by decide) (by decide) (by decide)) _ _).trans
      (pair.saved entry start).2.2.2.1
  have next : Text.Mapped btcdRV64ShallowCopyTxBase btcdRV64ShallowCopyTx z.mem := by
    rw [mem]
    exact mapped
  obtain ⟨s, stores, atPc, top, thread, tx, _, fields⟩ :=
    cloneInputs (r := z.regs) next image.2.1 safe write (readable (by decide)) (by decide)
      sp src ⟨by decide, readable (by decide)⟩ ⟨by decide, readable (by decide)⟩
      (separate (by decide) (by decide) (by decide))
  rw [← pc] at stores
  rw [mem, out] at fields
  refine ⟨s, clear.trans stores, atPc, ⟨top, thread.trans (g.trans
    (reply.2.2.1.trans request.thread))⟩, tx, ?_, ?_⟩
  · rw [fields]
    exact pair.fields entry start
  rw [fields]
  exact cloneLocal_frame

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
