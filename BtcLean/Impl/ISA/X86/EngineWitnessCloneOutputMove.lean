import BtcLean.Impl.ISA.X86.EngineWitnessCloneOutputAccess

/-!
  # The indexed output before publication

  Checked claims:
  * The helper reads the original four words before any write and
    reaches the publication test with the full output row.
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

/-- A complete output row is in place before the new table is written. -/
structure OutputMove (space : TxCopy.Buffers permissions body)
    (n : Nat) (z w : State) : Prop where
  /-- All allocation calls precede these stores. -/
  trace : CheckedTrace space.outputs.grant z w
  /-- The next instruction reads the output table's own bound. -/
  pc : w.pc = btcdAMD64ShallowCopyTxBase + 742
  /-- The live stack, thread, segment and zero vector still belong to the caller. -/
  caller : w.regs 4 = z.regs 4 ∧ w.regs 5 = z.regs 5 ∧ w.regs 14 = z.regs 14 ∧
    w.fsBase = z.fsBase ∧ w.regs 46 = z.regs 46 ∧ w.regs 47 = z.regs 47
  /-- The allocation, cursor, source and bounds have not changed. -/
  args : w.regs 0 = z.regs 0 ∧ w.regs 12 = z.regs 1 ∧ w.regs 2 = z.regs 2 ∧
    w.regs 6 = z.regs 6 ∧ w.regs 7 = z.regs 7
  /-- R8 names the new row. -/
  pointer : w.regs 8 = TxCopy.outputRows + word (32 * n)
  /-- The stored words cover the value and the script slice. -/
  mem : w.mem = TxCopy.outputWrites z.mem
    (TxFixture.outputPtr n) (TxCopy.outputRows + word (32 * n))

/-- The four writes affect only this one output record. -/
theorem OutputMove.frame (copy : OutputMove space n z w) :
    Framed z.mem w.mem (TxCopy.outputRows + word (32 * n)) 32 := by
  rw [copy.mem]
  exact TxCopy.outputWrites_frame

private theorem scaled (n : Nat) : word n <<< 5 = word (32 * n) := by
  rw [word, word, BitVec.ofNat_mul]
  generalize BitVec.ofNat 64 n = x
  bv_decide

/-- The current indexed table load, row reads and both bounds
select the original output and fill its new physical slot. -/
theorem CloneOutput.move (entry : CloneAt body i method ptr code t a)
    (start : CloneRequest body a b) (loop : CloneOutput body i a b n z)
    (lt : n < body.outputs.val.length) :
    ∃ w, OutputMove entry.space n z w := by
  have prev := CloneOutput.prior entry.space
  obtain ⟨image, ex, _⟩ := entry.clone.after (start.kept loop.kept)
  have small := lt.trans_le entry.tx.limits.outputs
  obtain ⟨slot, read⟩ := outputReadable small
  have fresh := (CloneOutput.fresh small).1
  obtain ⟨signed, fit⟩ := cloneBounds entry.tx.limits.outputs lt
  have scale : 8 * z.regs 1 = word (8 * n) := by
    rw [loop.cursor, word, word, BitVec.ofNat_mul]
    rfl
  obtain ⟨_, w, path, pc, sp, bp, gor, tls, lo, hi, ax, dx, si, di, cur, addr, mem⟩ :=
    cloneOutputCopy (p := entry.space.outputs.grant) (r := z.regs) (f := z.flags)
      (fs := z.fsBase) image ex (by rw [loop.cursor, loop.counts.1]; exact signed)
      (by rw [loop.cursor, loop.counts.2]; exact fit)
      (by rw [loop.origin, scale]; exact slot.mono (fun x h => ⟨h.1, prev.2.1 x h.2⟩))
      (loop.slot entry start lt) (by rw [loop.cursor, loop.dest, scaled])
      (read.mono (fun x h => ⟨h.1, prev.2.1 x h.2⟩)) (CloneOutput.access entry.space lt).2
      (cloneRead prev (by decide)) (start.disabled entry loop.kept)
      (fresh.avoid ((readable (by decide)).mono (fun _ h => h.2)))
  rw [← loop.pc] at path
  exact ⟨w, path, pc, ⟨sp, bp, gor, tls, lo, hi⟩, ⟨ax, cur, dx, si, di⟩, addr, mem⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
