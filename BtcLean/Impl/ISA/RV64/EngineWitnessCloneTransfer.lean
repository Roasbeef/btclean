import BtcLean.Impl.ISA.RV64.EngineWitnessCloneAddress
import BtcLean.Impl.ISA.RV64.ExecuteCloneRecord

/-!
  # The measured input transfer inside the copy loop

  Checked claims:
  * The saved cursor selects the current transaction's original table entry.
  * A checked transfer writes all 96 bytes of that record at its own
    index and reaches the table-publication bounds check.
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

variable {n : Nat} {z w : State}

/-- The checked input transfer, before the new row pointer is published. -/
structure CloneTransfer (space : TxCopy.Buffers permissions body) (i n : Nat)
    (z w : State) : Prop where
  /-- Only the grants made so far are available. -/
  trace : CheckedTrace space.inputs.grant z w
  /-- The next instruction checks the table's own bound. -/
  pc : w.pc = btcdRV64ShallowCopyTxBase + 410
  /-- The current stack and goroutine are unchanged. -/
  caller : w.regs 2 = cloneSP ∧ w.regs 27 = 0x6000
  /-- The source pointer still addresses the current input. -/
  source : w.regs 6 = 0x1000000 + word (8 * n)
  /-- The two array bounds still coincide. -/
  counts : w.regs 7 = word body.inputs.val.length ∧ w.regs 8 = word body.inputs.val.length
  /-- The current row has not been published yet. -/
  cursor : w.regs 9 = word n
  /-- The original allocation is unchanged. -/
  base : w.regs 10 = TxCopy.inputRows
  /-- The pending publication references the row just written. -/
  pointer : w.regs 11 = TxCopy.inputRows + word (96 * n)
  /-- The record receives twelve consecutive words from the input selected by index. -/
  mem : w.mem = copyVerifier z.mem (TxFixture.inputPtr i n) (TxCopy.inputRows + word (96 * n)) 12

/-- The checked call reads this slot, follows the inactive barrier path,
and copies all twelve words of the selected original row. -/
theorem CloneInput.transfer (entry : CloneAt body i method ptr code t c)
    (loop : CloneInput body i c.mem n z 0) (lt : n < body.inputs.val.length) :
    ∃ w, CloneTransfer entry.space i n z w := by
  have img := entry.clone.after loop.kept.kept
  have prev := CloneInput.prior entry.space
  have input : z.regs 6 = 0x1000000 + word (8 * n) := by simpa [word] using loop.origin.2
  have address : readLE z.mem (z.regs 6) 8 = TxFixture.inputPtr i n := by
    simpa [word] using loop.slot entry lt
  obtain ⟨signed, index⟩ := cloneBounds (entry.tx.limits.inputs.trans (by decide)) lt
  obtain ⟨slot, align, read, _, write⟩ := CloneInput.access entry.space lt i
  obtain ⟨fresh, _⟩ := CloneInput.fresh (lt.trans_le entry.tx.limits.inputs)
  obtain ⟨v, before, pc, sp, g, src, count, len, j, base, target, fromPtr, mem⟩ :=
    cloneActive (p := entry.space.inputs.grant) (r := z.regs) img.1 img.2.1
      (by rw [loop.cursor, loop.counts.1]; exact signed)
      (by rw [loop.cursor, loop.counts.2]; exact index) (by rw [input]; exact slot)
      (by rw [address]; exact ⟨Nat.mod_one _, by simpa using read.field 0 1 (by decide)⟩)
      ⟨by decide, (readable (by decide)).mono prev.2.1⟩ (loop.kept.disabled entry)
  rw [← loop.pc] at before
  rw [address] at fromPtr
  have dst : v.regs 11 = TxCopy.inputRows + word (96 * n) := by
    rw [target, loop.dest, loop.cursor, word, word, BitVec.ofNat_mul]
    rfl
  obtain ⟨w, after, test, rs, rg, r6, r7, r8, r9, r10, r11, writes⟩ :=
    cloneRecord (p := entry.space.inputs.grant) (r := v.regs) img.1 img.2.1 fresh.textGap
      read write align fresh.2.2 fromPtr dst
  rw [← mem, ← pc] at after
  exact ⟨w, before.trans after, test, ⟨rs.trans (sp.trans loop.caller.1),
    rg.trans (g.trans loop.caller.2)⟩, r6.trans (src.trans input),
    ⟨r7.trans (count.trans loop.counts.1), r8.trans (len.trans loop.counts.2)⟩,
    r9.trans (j.trans loop.cursor), r10.trans (base.trans loop.dest), r11, writes⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
