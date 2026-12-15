import BtcLean.Impl.ISA.X86.EngineWitnessCloneSaved
import BtcLean.Impl.ISA.X86.ExecuteCloneOutput

/-!
  # Resuming the pointer-table allocator

  Checked claims:
  * The second request uses the saved source address and the original
    output count under the caller's original permissions.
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

/-- The input-table pointer and measured output count are spilled
before the second table allocation. -/
structure CloneTables (body : TxBody) (c d : State) : Prop where
  /-- The checked continuation reaches the second request. -/
  trace : CheckedTrace permissions c d
  /-- The caller's segment is unchanged. -/
  tls : d.fsBase = c.fsBase
  /-- Both argument registers use the actual output length. -/
  ask : CloneAsk .outPtrs body.outputs.val.length d
  /-- The caller writes two spills and the next link. -/
  mem : d.mem = storeLE 8 (storeLE 8 (storeLE 8 c.mem (cloneSP + 224) TxCopy.inputTable)
      (cloneSP + 56) (word body.outputs.val.length)) cloneSP (btcdAMD64ShallowCopyTxBase + 122)

private theorem preserved (m : Memory) (n : Nat) :
    CloneFrame m (storeLE 8 (storeLE 8 (storeLE 8 m (cloneSP + 224) TxCopy.inputTable)
      (cloneSP + 56) (word n)) cloneSP (btcdAMD64ShallowCopyTxBase + 122)) := by
  apply CloneFrame.stack
  intro x w gap
  have link : DisjointRead cloneSP 8 x w := by simpa using gap.storeField 0 8 (by decide)
  rw [link.read_store]
  erw [(gap.storeField 56 8 (by decide)).read_store, (gap.storeField 224 8 (by decide)).read_store]

/-- Neither spill nor the link touches any earlier caller word. -/
theorem CloneTables.frame (run : CloneTables body c d) : CloneFrame c.mem d.mem := by
  rw [run.mem]
  exact preserved _ _

/-- The restored BP and source pointer leave a checked path to the
second table request with the original output count and +122 link. -/
theorem CloneReply.output (entry : CloneAt body i method ptr code t a)
    (start : CloneRequest body a b)
    (reply : CloneReply .inPtrs body.inputs.val.length entry.space.inputPointers first b c) :
    ∃ d, CloneTables body c d := by
  obtain ⟨pc, top, bp, gor, _, lo, hi⟩ := reply.returns
  obtain ⟨image, ex, _⟩ := entry.clone.after (start.kept reply.kept)
  obtain ⟨_, d, step, loc, sp, old, thr, tls, l, h, typ, len, cap, mem⟩ :=
    cloneOutput (f := c.flags) (fs := c.fsBase) image ex (writable (by decide) (by decide))
      (readable (by decide)) top (start.high entry reply.kept).2.2 (readable (by decide))
      (separate (by decide) (by decide) (by decide))
  change c.pc = btcdAMD64ShallowCopyTxBase + 82 at pc
  rw [← pc] at step
  have count : readLE c.mem (window 0 + 8 + 40) 8 = word body.outputs.val.length := by
    rw [start.original reply.kept (by decide) (by decide), ← entry.call.arg]
    have original := entry.tx.outs.2.1
    rw [BitVec.add_assoc] at original
    exact original
  have addr : c.regs 0 = TxCopy.inputTable := by
    rw [reply.ptr, CloneArray.address, ite_eq_right
      (Nat.ne_of_gt (Nat.zero_lt_of_lt entry.tx.valid))]
    rfl
  rw [count, addr] at mem
  refine ⟨d, step, tls, ⟨loc, ⟨sp, old.trans bp, thr.trans gor, l.trans lo, h.trans hi⟩,
    ⟨typ, len.trans count, cap.trans count⟩, ?_, ?_⟩, mem⟩
  · rw [mem, readLE_store64]
    rfl
  apply entry.alloc.after
  exact start.kept (reply.kept.trans (by rw [mem]; exact preserved _ _))

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
