import BtcLean.Impl.ISA.X86.EngineWitnessCloneRetained
import BtcLean.Impl.ISA.X86.ExecuteCloneOutputCopy

/-!
  # The measured output length at the loop test

  Checked claims:
  * The loop starts with all input rows, including the empty output case.
  * An exhausted output cursor leads to the transaction epilogue.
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

variable {w : State} {space : TxCopy.Buffers permissions body}

/-- At each test the two grants for output storage identify an
ordered prefix, while all completed input records stay in place. -/
structure CloneOutput (body : TxBody) (i : Nat) (a b : State) (n : Nat) (z : State) : Prop where
  /-- The next instruction tests the output cursor. -/
  pc : z.pc = btcdAMD64ShallowCopyTxBase + 640
  /-- The original caller and reserved registers remain available. -/
  caller : z.regs 4 = cloneSP + 8 ∧ z.regs 5 = cloneSP + 232 ∧ z.regs 14 = 0x6000 ∧
    z.fsBase = a.fsBase ∧ z.regs 46 = 0 ∧ z.regs 47 = 0
  /-- SI retains the source output table. -/
  origin : z.regs 6 = 0x2000000
  /-- Source and destination bounds are the same actual count. -/
  counts : z.regs 2 = word body.outputs.val.length ∧ z.regs 7 = word body.outputs.val.length
  /-- CX tracks the number of records already published. -/
  cursor : z.regs 1 = word n
  /-- The destination is the output array. -/
  dest : z.regs 0 = TxCopy.outputRows
  /-- This is a valid test, including the final one. -/
  bound : n ≤ body.outputs.val.length
  /-- Each published pointer reaches a copy of the corresponding original record. -/
  done : TxCopy.Prefix a.mem TxFixture.outputPtr TxCopy.outputTable TxCopy.outputRows 32 n z.mem
  /-- The earlier input pointers still reach the full copied rows. -/
  inputs : TxCopy.Prefix a.mem (TxFixture.inputPtr i) TxCopy.inputTable TxCopy.inputRows
    96 body.inputs.val.length z.mem
  /-- All eight header fields have their measured contents. -/
  fields : CloneLocal body z.mem
  /-- BP, the caller, the transaction pointer and the original objects remain live. -/
  kept : CloneFrame b.mem z.mem

/-- The actual +598 response supplies the output allocation and
both measured lengths at the first loop test. -/
theorem CloneOutputs.start (entry : CloneAt body i method ptr code t a)
    (start : CloneRequest body a b)
    (full : CloneInput body i a b body.inputs.val.length w)
    (out : CloneOutputs body space scratch w u v) :
    ∃ z, CheckedTrace permissions v z ∧ CloneOutput body i a b 0 z := by
  have keep := full.kept.trans out.kept
  obtain ⟨image, ex, _⟩ := entry.clone.after (start.kept keep)
  obtain ⟨pc, top, bp, gor, tls, lo, hi⟩ := out.rows.returns
  obtain ⟨_, z, step, loc, sp, old, thread, fs, l, h, ax, si, dx, di, zero, mem⟩ :=
    cloneTestRows (f := v.flags) (fs := v.fsBase) image ex top (readable (by decide))
      (start.high entry keep).2.2 (readable (by decide))
  change v.pc = btcdAMD64ShallowCopyTxBase + 598 at pc
  rw [← pc] at step
  refine ⟨z, step, loc, ⟨sp.trans top, old.trans bp, thread.trans gor,
    fs.trans (tls.trans (out.tls.trans full.caller.2.2.2.1)), l.trans lo, h.trans hi⟩,
    si.trans ?_, ⟨dx.trans ?_, di.trans ?_⟩, zero, ax.trans ?_, Nat.zero_le _,
    TxCopy.Prefix.empty, ?_, ?_, ?_⟩
  · rw [start.original keep (by decide) (by decide), ← entry.call.arg]
    exact entry.tx.outs.1
  · rw [start.original keep (by decide) (by decide), ← entry.call.arg]
    have count := entry.tx.outs.2.1
    rw [BitVec.add_assoc] at count
    exact count
  · rw [out.rows.read (by decide) (by decide), out.mem,
      DisjointRead.read_store (separate (by decide) (by decide) (by decide)), readLE_store64]
  · rw [out.rows.ptr]
    simp [CloneArray.address, CloneArray.base]
  · rw [mem]
    exact out.prefix full
  · rw [mem]
    exact out.fields full.fields
  rw [mem]
  exact keep

/-- An exhausted output prefix reaches the return-copy block
without reading any further source row. -/
theorem CloneOutput.exit (entry : CloneAt body i method ptr code t a)
    (start : CloneRequest body a b)
    (loop : CloneOutput body i a b body.outputs.val.length z) :
    ∃ y, CheckedTrace permissions z y ∧ y.pc = btcdAMD64ShallowCopyTxBase + 807 ∧
      y.regs = z.regs ∧ y.fsBase = z.fsBase ∧ y.mem = z.mem := by
  obtain ⟨image, ex, _⟩ := entry.clone.after (start.kept loop.kept)
  obtain ⟨_, y, step, loc, regs, fs, mem⟩ :=
    cloneOutputDone (r := z.regs) (f := z.flags) (fs := z.fsBase) image ex
      (loop.cursor.trans loop.counts.1.symm)
  rw [← loop.pc] at step
  exact ⟨y, step, loc, regs, fs, mem⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
