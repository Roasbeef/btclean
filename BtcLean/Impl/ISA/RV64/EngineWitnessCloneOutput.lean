import BtcLean.Impl.ISA.RV64.EngineWitnessCloneProgress
import BtcLean.Impl.ISA.RV64.ExecuteCloneTestRows
import BtcLean.Impl.ISA.RV64.ExecuteCloneOutputDone

/-!
  # Starting and ending the output loop

  Checked claims:
  * The checked loads at the fourth allocation's return recover the
    original output table and both length arguments.
  * The first test includes the empty case. Equality of the two
    indices selects the exit without reading a pointer slot.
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

variable {space : TxCopy.Buffers permissions body} {w z : State}

/-- The output cursor counts published rows and preserves every input. -/
structure CloneOutput (body : TxBody) (i : Nat) (source : Memory) (n : Nat) (z : State) : Prop where
  /-- The next instruction compares the cursor with the length. -/
  pc : z.pc = btcdRV64ShallowCopyTxBase + 502
  /-- The helper's stack and goroutine remain live. -/
  caller : z.regs 2 = cloneSP ∧ z.regs 27 = 0x6000
  /-- The table pointer advances with the cursor. -/
  origin : z.regs 6 = 0x2000000 + word (8 * n)
  /-- The source and destination lengths agree. -/
  counts : z.regs 5 = word body.outputs.val.length ∧ z.regs 7 = word body.outputs.val.length
  /-- The cursor counts the rows already published. -/
  cursor : z.regs 8 = word n
  /-- The returned pointer names this allocation or the empty sentinel. -/
  dest : z.regs 10 = TxCopy.outputRows
  /-- The cursor is in range or at the end. -/
  bound : n ≤ body.outputs.val.length
  /-- All published outputs agree with their original records. -/
  done : TxCopy.Prefix source TxFixture.outputPtr TxCopy.outputTable TxCopy.outputRows 32 n z.mem
  /-- Every completed input retains its pointer and original record. -/
  inputs : TxCopy.Prefix source (TxFixture.inputPtr i) TxCopy.inputTable TxCopy.inputRows
    96 body.inputs.val.length z.mem
  /-- The eight local fields still represent the copied transaction. -/
  fields : CloneLocal body z.mem
  /-- The caller's original link word survives. -/
  link : readLE z.mem cloneSP 8 = btcdRV64CalcSignatureHashBase + 136
  /-- The source records, signing data and mapped images remain intact. -/
  kept : CloneFrame source z.mem

/-- The fourth reply leads to the first output test with both allocated
tables and the completed input prefix, even when there are no outputs. -/
theorem CloneOutputs.start (entry : CloneAt body i method ptr code t c)
    (full : CloneInput body i c.mem body.inputs.val.length w 0)
    (out : CloneOutputs body space scratch w a b) :
    ∃ z, CheckedTrace permissions b z ∧ CloneOutput body i c.mem 0 z := by
  have keep := full.kept.trans out.kept
  have img := entry.clone.after keep.kept
  have saved : readLE b.mem (cloneSP + 240) 8 = window 0 + 8 := by
    rw [out.rows.read (by decide) (by decide), out.mem,
      DisjointRead.read_store (separate (by decide) (by decide) (by decide)), full.pointers.2]
  obtain ⟨z, path, pc, sp, g, n, src, size, zero, base, mem⟩ :=
    cloneTestRows (r := b.regs) img.1 img.2.1
      (out.rows.caller.2.1.trans out.rows.request.stack) (readable (by decide)) (by decide)
      saved ⟨by decide, readable (by decide)⟩ ⟨by decide, readable (by decide)⟩
  have loc := out.rows.caller.1.trans out.rows.request.link
  change b.pc = btcdRV64ShallowCopyTxBase + 476 at loc
  rw [← loc] at path
  have input := entry.tx.outs.1
  have total := entry.tx.outs.2.1
  rw [entry.call.arg] at input
  rw [entry.call.arg, BitVec.add_assoc (window 0 + 8)] at total
  refine ⟨z, path, pc, ⟨sp, g.trans (out.rows.caller.2.2.1.trans out.rows.request.thread)⟩,
    src.trans ?_, ⟨n.trans ?_, size.trans ?_⟩, zero, base.trans ?_, Nat.zero_le _,
    TxCopy.Prefix.empty, ?_, ?_, ?_, ?_⟩
  · exact (keep.1 _ _ (readable (by decide))
      (separate (by decide) (by decide) (by decide))).trans input
  · exact (keep.1 _ _ (readable (by decide))
      (separate (by decide) (by decide) (by decide))).trans total
  · rw [out.rows.read (by decide) (by decide), out.mem, Scan.read_eight]
  · rw [out.rows.ptr]
    simp [CloneArray.address, CloneArray.base]
  · rw [mem]
    exact out.prefix full
  · rw [mem]
    exact out.fields full.fields
  · rw [mem, out.rows.read (by decide) (by decide), out.mem,
      DisjointRead.read_store (separate (by decide) (by decide) (by decide)), full.link]
  rw [mem]
  exact keep

/-- A completed prefix takes the checked exit at +628 without any memory change. -/
theorem CloneOutput.exit (entry : CloneAt body i method ptr code t c)
    (loop : CloneOutput body i c.mem body.outputs.val.length z) :
    ∃ y, CheckedTrace permissions z y ∧ y.pc = btcdRV64ShallowCopyTxBase + 628 ∧
      y.regs = z.regs ∧ y.mem = z.mem := by
  have img := entry.clone.after loop.kept.kept
  obtain ⟨y, path, pc, regs, mem⟩ := cloneOutputDone (r := z.regs) img.1 img.2.1
    (loop.cursor.trans loop.counts.1.symm)
  rw [← loop.pc] at path
  exact ⟨y, path, pc, regs, mem⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
