import BtcLean.Impl.ISA.RV64.EngineWitnessCloneOutputSource
import BtcLean.Impl.ISA.RV64.ExecuteCloneOutputCopy

/-!
  # Transferring the active output

  Checked claims:
  * The read through the moving output pointer uses exactly the row
    at the cursor. Its four words fill the fresh destination.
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

variable {w z : State} {space : TxCopy.Buffers permissions body} {n : Nat}

/-- The transfer has written the current row and is ready to publish its pointer. -/
structure OutputMove (space : TxCopy.Buffers permissions body) (n : Nat) (z w : State) : Prop where
  /-- All row accesses are checked under the four actual grants. -/
  trace : CheckedTrace space.outputs.grant z w
  /-- The next instruction reads the allocated table length. -/
  pc : w.pc = btcdRV64ShallowCopyTxBase + 582
  /-- The stack and goroutine are still live. -/
  caller : w.regs 2 = cloneSP ∧ w.regs 27 = 0x6000
  /-- Both bounds still agree with the transaction. -/
  counts : w.regs 5 = word body.outputs.val.length ∧ w.regs 7 = word body.outputs.val.length
  /-- The source pointer remains at this output. -/
  origin : w.regs 6 = 0x2000000 + word (8 * n)
  /-- The index is unchanged. -/
  cursor : w.regs 8 = word n
  /-- The row array is still live. -/
  base : w.regs 10 = TxCopy.outputRows
  /-- The result pointer identifies this output's exact offset. -/
  row : w.regs 18 = TxCopy.outputRows + word (32 * n)
  /-- The original four words determine the full memory effect. -/
  mem : w.mem = TxCopy.outputWrites z.mem (TxFixture.outputPtr n)
    (TxCopy.outputRows + word (32 * n))

/-- All writes of this checked field group are inside the current row. -/
theorem OutputMove.frame (copy : OutputMove space n z w) :
    Framed z.mem w.mem (TxCopy.outputRows + word (32 * n)) 32 := by
  rw [copy.mem]
  exact TxCopy.outputWrites_frame

private theorem scaled (n : Nat) :
    word n <<< 5 + TxCopy.outputRows = TxCopy.outputRows + word (32 * n) := by
  rw [BitVec.add_comm, word, word, BitVec.ofNat_mul]
  generalize BitVec.ofNat 64 n = a
  congr 1
  bv_decide

/-- The original table and the fresh row meet both bounds and all data
access checks on the path to the output publication test. -/
theorem CloneOutput.move (entry : CloneAt body i method ptr code t c)
    (loop : CloneOutput body i c.mem n z) (lt : n < body.outputs.val.length) :
    ∃ w, OutputMove entry.space n z w := by
  have img := entry.clone.after loop.kept.kept
  have prev := CloneOutput.prior entry.space
  obtain ⟨signed, fit⟩ := cloneBounds entry.tx.limits.outputs lt
  obtain ⟨slot, align, read, _, write⟩ := CloneOutput.access entry.space lt
  have fresh := (CloneOutput.fresh (lt.trans_le entry.tx.limits.outputs)).1
  obtain ⟨w, path, pc, sp, g, count, src, len, idx, base, row, mem⟩ :=
    cloneOutputCopy (p := entry.space.outputs.grant) (r := z.regs) img.1 img.2.1
      (by rw [loop.cursor, loop.counts.1]; exact signed)
      (by rw [loop.cursor, loop.counts.2]; exact fit)
      (by rw [loop.origin]; exact slot) (loop.slot entry lt)
      (by rw [loop.cursor, loop.dest, scaled]) read write align fresh.2.2
      ⟨by decide, (readable (by decide)).mono prev.2.1⟩ (loop.kept.disabled entry)
      (fresh.avoid (readable (by decide))) fresh.textGap
  rw [← loop.pc] at path
  exact ⟨w, path, pc, ⟨sp.trans loop.caller.1, g.trans loop.caller.2⟩,
    ⟨count.trans loop.counts.1, len.trans loop.counts.2⟩, src.trans loop.origin,
    idx.trans loop.cursor, base.trans loop.dest, row, mem⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
