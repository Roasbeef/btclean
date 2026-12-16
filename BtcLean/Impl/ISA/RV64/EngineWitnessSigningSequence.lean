import BtcLean.Impl.ISA.RV64.EngineWitnessSigningBlankExit
import BtcLean.Impl.ISA.RV64.ExecuteSigningSequenceStep

/-!
  # One sequence pass step on the copied inputs

  Checked claims:
  * The current copied pointer supplies the four-byte sequence address.
  * Only a nonselected input changes, and the output edits survive.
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

open BtcLean.Script.Sighash

variable {n blank len : Nat} {y z w : State}

/-- The selected sequence survives without a store. Other sequences
become zero. Neither case changes an output record or its slot. -/
theorem SigningData.sequence (data : SigningData body i ptr len body.inputs.val.length n blank m)
    (lt : n < body.inputs.val.length)
    (change : heap = if n = i then m else storeLE 4 m (TxCopy.row n + 88) 0) :
    Framed m heap (TxCopy.row n) 96 ∧
      SigningData body i ptr len body.inputs.val.length (n + 1) blank heap := by
  by_cases selected : n = i
  · subst n
    rw [ite_eq_left rfl] at change
    subst heap
    exact ⟨fun _ _ _ => rfl, data.1.skipSelected, data.2⟩
  rw [ite_eq_right selected] at change
  subst heap
  have narrow : Framed m (storeLE 4 m (TxCopy.row n + 88) 0) (TxCopy.row n + 88) 4 :=
    fun _ _ gap => gap.read_store ..
  have row : Framed m (storeLE 4 m (TxCopy.row n + 88) 0) (TxCopy.row n) 96 :=
    fun _ _ gap => narrow _ _ (gap.storeField 88 4 (by decide))
  have small := lt.trans_le data.1.count
  have bound := data.2.count
  have addr : (TxCopy.row n).toNat = 0x4300000 + 96 * n := by
    rw [TxCopy.row, BitVec.toNat_add, word, BitVec.toNat_ofNat]
    change (0x4300000 + _) % _ = _
    omega
  refine ⟨row, data.1.zeroSequence lt selected narrow (by rw [readLE_store32]; rfl),
    data.2.after row ?_ ?_⟩
  · have x : TxCopy.outputTable.toNat = 0x4200000 := rfl
    apply separate <;> omega
  have x : TxCopy.outputRows.toNat = 0x4600000 := rfl
  apply separate <;> omega

/-- Either loop takes exactly one guarded step. It tests the current
cursor against the selected index retained from the original call. -/
theorem SigningState.sequence (entry : CloneAt body i method ptr code t c)
    (copied : CloneCopied body i method ptr code c y z)
    (work : SigningState body i method ptr code.length z n blank w)
    (position : SigningSequenceAt body method n w) (lt : n < body.inputs.val.length) :
    ∃ b, CheckedTrace entry.space.outputs.grant w b ∧
      SigningState body i method ptr code.length z (n + 1) blank b ∧
      SigningSequenceAt body method (n + 1) b := by
  obtain ⟨pc, count, idx⟩ := position
  have img := entry.signing.after (copied.kept.kept.trans work.frame.kept)
  obtain ⟨signed, fit⟩ := cloneBounds (entry.tx.limits.inputs.trans (by decide)) lt
  obtain ⟨access, write⟩ := signingAccess entry.space lt
  have small := lt.trans_le entry.tx.limits.inputs
  have row := (CloneInput.fresh small).1
  have read : Span entry.space.outputs.grant.readable signingSP 296 :=
    (readable (by decide)).mono (CloneOutput.prior entry.space).2.1
  obtain ⟨b, path, dest, top, len, inc, pick, thread, mem⟩ :=
    signingSequenceStep (p := entry.space.outputs.grant) (r := w.regs)
      (isNone method.toUInt32) img.1 img.2.1 work.caller.1 read (by decide)
      (by rw [idx, work.header.count]; exact fit)
      (by rw [work.header.inputs, idx, BitVec.add_comm, cloneAddress])
      access (work.data.1.slot n lt) write row.2.2 (row.avoid (readable (by decide +kernel)))
      (by rw [idx, count]; exact signed)
  rw [← pc] at path
  simp only [idx, work.selected, signingIndex small
    (entry.tx.valid.trans_le entry.tx.limits.inputs)] at mem
  obtain ⟨frame, data⟩ := work.data.sequence lt mem
  refine ⟨b, path, ⟨⟨top, thread.trans work.caller.2⟩, pick.trans work.selected,
    work.header.array row frame, data, work.frame.trans (.array row frame)⟩, dest,
    len.trans count, ?_⟩
  rw [inc, idx, word, word, BitVec.ofNat_add]
  rfl

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
