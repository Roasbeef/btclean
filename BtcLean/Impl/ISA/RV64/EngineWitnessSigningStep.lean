import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWrite

/-!
  # One selected or unselected input at the script test

  Checked claims:
  * The selected-index branch uses the measured table slot.
  * Both branches install the exact script header, retain the other
    registers and return to the test with the next cursor.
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

variable {n : Nat} {y z w : State}

/-- The register words discriminate
the selected position under the original input bound. -/
theorem signingIndex {n i : Nat} (small : n < 2 ^ 15) (valid : i < 2 ^ 15) :
    word n = word i ↔ n = i := by
  simp only [← BitVec.toNat_inj, word, BitVec.toNat_ofNat]
  omega

/-- The active signed test and the second unsigned bound check access
the exact next copied record on either script branch. -/
theorem SigningCursor.write (entry : CloneAt body i method ptr code t c)
    (copied : CloneCopied body i method ptr code c y z)
    (loop : SigningCursor body i ptr code.length z n w)
    (valid : i < body.inputs.val.length) (lt : n < body.inputs.val.length) :
    ∃ b, CheckedTrace entry.space.outputs.grant w b ∧
      b.pc = btcdRV64CalcSignatureHashBase + 242 ∧ b.regs 2 = signingSP ∧
      b.regs 27 = w.regs 27 ∧ b.regs 5 = w.regs 5 ∧ b.regs 6 = w.regs 6 ∧
      b.regs 7 = w.regs 7 ∧ b.regs 8 = w.regs 8 ∧ b.regs 9 = w.regs 9 ∧
      b.regs 10 = w.regs 10 + 1 ∧ b.mem = scriptEdit w.mem n i ptr code.length := by
  have img := entry.signing.after (copied.kept.kept.trans loop.frame.kept)
  obtain ⟨signed, index⟩ := cloneBounds (entry.tx.limits.inputs.trans (by decide)) lt
  obtain ⟨u, before, pc, regs, mem⟩ :=
    signingActive (p := entry.space.outputs.grant) (r := w.regs) img.1 img.2.1
      (by rw [loop.cursor, loop.count]; exact signed)
  rw [← loop.pc] at before
  simp only [loop.cursor, loop.selected, signingIndex (lt.trans_le entry.tx.limits.inputs)
    (valid.trans_le entry.tx.limits.inputs)] at pc
  have low : readLE w.mem (signingSP + 80) 8 = TxCopy.inputTable := loop.fields.inputs
  have count : readLE w.mem (signingSP + 88) 8 = word body.inputs.val.length := loop.fields.count
  have addr : readLE w.mem (signingSP + 80) 8 + (word n <<< 3) =
      TxCopy.inputTable + word (8 * n) := by rw [low, BitVec.add_comm, cloneAddress]
  obtain ⟨access, write⟩ := signingAccess entry.space lt
  have slot := loop.data.1.slot n lt
  have fresh := (CloneInput.fresh (lt.trans_le entry.tx.limits.inputs)).1
  have read : Span entry.space.outputs.grant.readable signingSP 296 :=
    (readable (by decide)).mono
    (CloneOutput.prior entry.space).2.1
  have barrier : DataAccess entry.space.outputs.grant.readable btcdRV64Barrier 4 :=
    ⟨by decide, (readable (by decide)).mono (CloneOutput.prior entry.space).2.1⟩
  have safe : DisjointRead (TxCopy.row n) 96 btcdRV64CalcSignatureHashBase
      btcdRV64CalcSignatureHash.size := fresh.avoid (readable (by decide +kernel))
  have clear : DisjointRead (TxCopy.row n) 96 btcdRV64Barrier 4 :=
    fresh.avoid (readable (by decide))
  by_cases same : n = i
  · rw [ite_eq_left same] at pc
    obtain ⟨b, path, dest, sp, g, r5, r6, r7, r8, r9, r10, writes⟩ :=
      signingSelectRow (p := entry.space.outputs.grant) (r := w.regs) img.1 img.2.1
        loop.caller.1 read (by decide)
        (by rw [loop.selected, ← same, count]; exact index)
        (by rw [loop.selected, ← same]; exact addr) access slot safe write fresh.2.2
        barrier (loop.frame.disabled entry copied) clear
    rw [← pc, ← regs, ← mem] at path
    refine ⟨b, before.trans path, dest, sp, g, r5, r6, r7, r8, r9, r10, ?_⟩
    rw [writes, loop.script.1, loop.script.2.1, loop.script.2.2, scriptEdit, ite_eq_left same,
      ite_eq_left same, ite_eq_left same]
  rw [ite_eq_right same] at pc
  obtain ⟨b, path, dest, sp, g, r5, r6, r7, r8, r9, r10, writes⟩ :=
    signingOmitRow (p := entry.space.outputs.grant) (r := w.regs) img.1 img.2.1
        loop.caller.1 read (by decide)
      (by rw [loop.cursor, count]; exact index) (by rw [loop.cursor]; exact addr)
      access slot safe write fresh.2.2 barrier (loop.frame.disabled entry copied) clear
  rw [← pc, ← regs, ← mem] at path
  refine ⟨b, before.trans path, dest, sp, g, r5, r6, r7, r8, r9, r10, ?_⟩
  simp only [scriptEdit, ite_eq_right same, writes]

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
