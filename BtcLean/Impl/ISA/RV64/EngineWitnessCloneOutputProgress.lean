import BtcLean.Impl.ISA.RV64.EngineWitnessCloneOutputPrefix
import BtcLean.Impl.ISA.RV64.ExecuteCloneOutputPut

/-!
  # Induction through the final output publication

  Checked claims:
  * Each checked iteration writes and publishes one original output.
  * The loop terminates at the original count, retaining both arrays.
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

/-- At an active output the second barrier check guards the actual table
store. Both cursors then advance and all previous records survive. -/
theorem OutputMove.next (entry : CloneAt body i method ptr code t c)
    (loop : CloneOutput body i c.mem n z) (lt : n < body.outputs.val.length)
    (copy : OutputMove entry.space n z w) :
    ∃ y, CheckedTrace entry.space.outputs.grant w y ∧ CloneOutput body i c.mem (n + 1) y := by
  obtain ⟨row, slot⟩ := CloneOutput.fresh (lt.trans_le entry.tx.limits.outputs)
  have keep := loop.kept.trans (row.kept copy.frame)
  have img := entry.clone.after keep.kept
  have header := row.localFields copy.frame loop.fields
  have prev := CloneOutput.prior entry.space
  have addr : w.regs 8 <<< 3 + readLE w.mem (cloneSP + 168) 8 =
      TxCopy.outputTable + word (8 * n) := by
    rw [copy.cursor, header.outputs, CloneArray.address, ite_eq_right (by omega), cloneAddress]
    rfl
  obtain ⟨y, path, pc, sp, g, len, src, cap, idx, base, mem⟩ :=
    cloneOutputPut (p := entry.space.outputs.grant) (r := w.regs) img.1 img.2.1 copy.caller.1
      ((readable (by decide)).mono prev.2.1) (by decide)
      (by rw [copy.cursor, header.length]; exact (cloneBounds entry.tx.limits.outputs lt).2)
      ⟨by decide, (readable (by decide)).mono prev.2.1⟩ (keep.disabled entry) addr
      (CloneOutput.access entry.space lt).2.2.2.1 slot.textGap
  rw [← copy.pc] at path
  rw [copy.origin, cloneNext] at src
  rw [copy.row] at mem
  have store : Framed w.mem y.mem (TxCopy.outputTable + word (8 * n)) 8 := by
    rw [mem]
    exact fun _ _ gap => gap.read_store ..
  refine ⟨y, path, pc, ⟨sp, g.trans copy.caller.2⟩, src, ⟨len.trans copy.counts.1,
    cap.trans copy.counts.2⟩, ?_, base.trans copy.base, lt, copy.publish entry loop lt mem,
    copy.inputs entry loop lt store, slot.localFields store header, ?_,
    keep.trans (slot.kept store)⟩
  · rw [idx, copy.cursor, word, word, BitVec.ofNat_add]
    rfl
  exact (store _ _ (slot.avoid (readable (by decide)))).trans
    ((copy.frame _ _ (row.avoid (readable (by decide)))).trans loop.link)

/-- Every remaining output is copied in order up to the original array length. -/
theorem CloneOutput.complete (entry : CloneAt body i method ptr code t c)
    {n : Nat} {z : State} (loop : CloneOutput body i c.mem n z) :
    ∃ y, CheckedTrace entry.space.outputs.grant z y ∧
      CloneOutput body i c.mem body.outputs.val.length y := by
  by_cases done : n = body.outputs.val.length
  · subst n
    exact ⟨z, .refl, loop⟩
  have lt := lt_of_le_of_ne loop.bound done
  obtain ⟨w, copy⟩ := loop.move entry lt
  obtain ⟨x, step, more⟩ := copy.next entry loop lt
  obtain ⟨y, rest, full⟩ := more.complete entry
  exact ⟨y, copy.trace.trans (step.trans rest), full⟩
termination_by body.outputs.val.length - n

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
