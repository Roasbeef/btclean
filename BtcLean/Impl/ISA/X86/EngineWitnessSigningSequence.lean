import BtcLean.Impl.ISA.X86.EngineWitnessSigningBlankExit
import BtcLean.Impl.ISA.X86.ExecuteSigningSequenceStep
import BtcLean.Impl.ISA.Spend.TxCopySigning

/-!
  # Editing the next input sequence

  Checked claims:
  * The active method indexes each copied row through its granted
    table. Only a nonselected sequence receives a write.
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

open BtcLean.Script.Sighash

variable {w : State} {len blank : Nat}

/-- The current position advances in both cases. Only a nonselected
input has its sequence written, leaving every output intact. -/
theorem SigningData.sequence
    (data : SigningData body i ptr len body.inputs.val.length n blank m)
    (valid : n < body.inputs.val.length)
    (mem : heap = if n = i then m else storeLE 4 m (TxCopy.row n + 88) 0) :
    Framed m heap (TxCopy.row n) 96 ∧
      SigningData body i ptr len body.inputs.val.length (n + 1) blank heap := by
  by_cases same : n = i
  · subst n
    rw [ite_eq_left rfl] at mem
    subst heap
    exact ⟨fun _ _ _ => rfl, data.inputs.skipSelected, data.outputs⟩
  rw [ite_eq_right same] at mem
  subst heap
  have narrow : Framed m (storeLE 4 m (TxCopy.row n + 88) 0) (TxCopy.row n + 88) 4 :=
    fun _ _ gap => gap.read_store ..
  have row : Framed m (storeLE 4 m (TxCopy.row n + 88) 0) (TxCopy.row n) 96 :=
    fun _ _ gap => narrow _ _ (gap.storeField 88 4 (by decide))
  exact ⟨row, data.inputs.zeroSequence valid same narrow
    (by rw [BtcLean.Impl.Btcd.RiscV.readLE_store32]; rfl),
    outputsAfterInput data.outputs (valid.trans_le data.inputs.count) row⟩

/-- Either active loop reaches its next test after exactly the
write or skip dictated by the checked comparison. -/
theorem SigningWork.sequence (entry : CloneAt body i method ptr code t a)
    (start : CloneRequest body a b)
    (copied : CloneCopied body i method ptr code a b z)
    (work : SigningWork body i method ptr code.length z n blank w)
    (position : SigningSequenceAt body method n w) (lt : n < body.inputs.val.length) :
    ∃ x, CheckedTrace entry.space.outputs.grant w x ∧
      SigningWork body i method ptr code.length z (n + 1) blank x ∧
      SigningSequenceAt body method (n + 1) x := by
  obtain ⟨pc, idx, count⟩ := position
  have prior := CloneOutput.prior entry.space
  obtain ⟨image, ex, _⟩ := entry.signing.after ((start.kept copied.kept).trans work.frame.kept)
  obtain ⟨signed, fit⟩ := cloneBounds (entry.tx.limits.inputs.trans (by decide)) lt
  have tab : readLE w.mem (signingSP + 80) 8 = TxCopy.inputTable := work.fields.inputs
  have size : readLE w.mem (signingSP + 88) 8 = word body.inputs.val.length := work.fields.length
  have addr : readLE w.mem (signingSP + 80) 8 + 8 * w.regs 0 =
      TxCopy.inputTable + word (8 * n) := by
    rw [tab, idx, word, word, BitVec.ofNat_mul]
    rfl
  have small := lt.trans_le entry.tx.limits.inputs
  have row := (CloneInput.fresh small).1
  obtain ⟨slot, write⟩ := signingAccess entry.space lt
  obtain ⟨top, saved, thread, tls, low, high⟩ := work.caller
  obtain ⟨_, x, path, loc, sp, bp, gor, fs, lo, hi, r10, ax, cx, mem⟩ :=
    signingSequenceStep (p := entry.space.outputs.grant) (f := w.flags) (fs := w.fsBase)
      (isNone method.toUInt32) image ex top (by rw [idx, count]; exact signed)
      (cloneRead prior (by decide)) (by rw [idx, size]; exact fit)
      (by rw [addr]; exact slot) (by rw [addr]; exact work.data.inputs.slot n lt) write
  rw [← pc] at path
  simp only [idx, work.selected,
    signingIndex small (entry.tx.valid.trans_le entry.tx.limits.inputs)]
    at mem
  obtain ⟨frame, data⟩ := work.data.sequence lt mem
  refine ⟨x, path, ⟨⟨sp.trans top, bp.trans saved, gor.trans thread, fs.trans tls,
    lo.trans low, hi.trans high⟩, r10.trans work.selected,
    work.fields.after frame (row.avoid ((readable (by decide)).mono (fun _ h => h.2))),
    data, work.frame.trans (.high row frame)⟩, loc, ?_, cx.trans count⟩
  rw [ax, idx, word, word, BitVec.ofNat_add]
  rfl

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
