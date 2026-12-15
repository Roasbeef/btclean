import BtcLean.Impl.ISA.X86.EngineWitnessSigningAccess

/-!
  # The script pass over the measured input array

  Checked claims:
  * Each iteration installs exactly the next script header.
  * The original bound terminates the pass with all sequence
    and output fields unchanged.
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

variable {w : State}

/-- Both cursor branches address the same row as the table
invariant and write the selected script only at the original input index. -/
theorem SigningCursor.next (entry : CloneAt body i method ptr code t a)
    (start : CloneRequest body a b)
    (copied : CloneCopied body i method ptr code a b z)
    (loop : SigningCursor body i ptr code.length z n w) (lt : n < body.inputs.val.length) :
    ∃ x, CheckedTrace entry.space.outputs.grant w x ∧
      SigningCursor body i ptr code.length z (n + 1) x := by
  have prior := CloneOutput.prior entry.space
  obtain ⟨image, ex, _⟩ := entry.signing.after ((start.kept copied.kept).trans loop.frame.kept)
  obtain ⟨signed, fit⟩ := cloneBounds (entry.tx.limits.inputs.trans (by decide)) lt
  have tab : readLE w.mem (signingSP + 80) 8 = TxCopy.inputTable := loop.fields.inputs
  have count : readLE w.mem (signingSP + 88) 8 = word body.inputs.val.length := loop.fields.length
  have addr : readLE w.mem (signingSP + 80) 8 + 8 * w.regs 0 =
      TxCopy.inputTable + word (8 * n) := by
    rw [tab, loop.cursor, word, word, BitVec.ofNat_mul]
    rfl
  have small := lt.trans_le entry.tx.limits.inputs
  have row := (CloneInput.fresh small).1
  obtain ⟨slot, write⟩ := signingAccess entry.space lt
  obtain ⟨top, saved, thread, tls, low, high⟩ := loop.caller
  obtain ⟨_, x, path, pc, sp, bp, gor, fs, lo, hi, ax, dx, si, r8, r9, r10, mem⟩ :=
    signingStep (p := entry.space.outputs.grant) (f := w.flags) (fs := w.fsBase)
      image ex top low high (by rw [loop.cursor, loop.count]; exact signed)
      (cloneRead prior (by decide)) (by rw [loop.cursor, count]; exact fit)
      (by rw [addr]; exact slot) (by rw [addr]; exact loop.data.inputs.slot n lt)
      write (cloneRead prior (by decide)) (loop.frame.disabled entry start copied)
      (row.avoid ((readable (by decide)).mono (fun _ h => h.2)))
  rw [← loop.pc] at path
  obtain ⟨len, ptr', cap⟩ := loop.script
  simp only [loop.cursor, loop.selected, ptr', len, cap,
    signingIndex small (entry.tx.valid.trans_le entry.tx.limits.inputs)] at mem
  have edit : Framed w.mem x.mem (TxCopy.row n + 40) 24 := by
    rw [mem]
    exact signingWrite_frame
  have wide : Framed w.mem x.mem (TxCopy.row n) 96 :=
    fun _ _ gap => edit _ _ (gap.storeField 40 24 (by decide))
  have header : TxCopy.SigningHeader x.mem n i ptr code.length := by
    rw [mem]
    exact signingWrite_fields
  refine ⟨x, path, pc, ⟨sp.trans top, bp.trans saved, gor.trans thread, fs.trans tls,
    lo.trans low, hi.trans high⟩, ?_, dx.trans loop.count,
    ⟨si.trans len, r8.trans ptr', r9.trans cap⟩, r10.trans loop.selected, lt,
    loop.fields.after wide (row.avoid ((readable (by decide)).mono (fun _ h => h.2))),
    ⟨loop.data.inputs.setScript lt edit header, outputsAfterInput loop.data.outputs small wide⟩,
    loop.frame.trans (.high row wide)⟩
  rw [ax, loop.cursor, word, word, BitVec.ofNat_add]
  rfl

/-- The script loop reaches its final test with exactly the
original input count processed, including the selected record. -/
theorem SigningCursor.complete (entry : CloneAt body i method ptr code t a)
    (start : CloneRequest body a b)
    (copied : CloneCopied body i method ptr code a b z)
    {n : Nat} {w : State} (loop : SigningCursor body i ptr code.length z n w) :
    ∃ x, CheckedTrace entry.space.outputs.grant w x ∧
      SigningCursor body i ptr code.length z body.inputs.val.length x := by
  by_cases done : n = body.inputs.val.length
  · subst n
    exact ⟨w, .refl, loop⟩
  have lt := lt_of_le_of_ne loop.bound done
  obtain ⟨u, step, more⟩ := loop.next entry start copied lt
  obtain ⟨x, rest, full⟩ := more.complete entry start copied
  exact ⟨x, step.trans rest, full⟩
termination_by body.inputs.val.length - n

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
