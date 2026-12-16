import BtcLean.Impl.ISA.X86.EngineWitnessSigningBlankData

/-!
  # The complete SINGLE blank prefix

  Checked claims:
  * Each strict-prefix iteration overwrites only its own record.
  * The checked loop stops before changing the selected output.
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

variable {w : State}

/-- A strict prefix index names an existing slot in the actual
shortened slice. Both reads reach its allocated output. -/
theorem SigningWork.blank (entry : CloneAt body i method ptr code t a)
    (start : CloneRequest body a b)
    (copied : CloneCopied body i method ptr code a b z)
    (single : isSingle method.toUInt32) (valid : i < body.outputs.val.length)
    (work : SigningWork body i method ptr code.length z 0 n w)
    (pc : w.pc = btcdAMD64CalcSignatureHashBase + 736)
    (idx : w.regs 0 = word n) (lt : n < i) :
    ∃ x, CheckedTrace entry.space.outputs.grant w x ∧
      SigningWork body i method ptr code.length z 0 (n + 1) x ∧
      x.pc = btcdAMD64CalcSignatureHashBase + 736 ∧ x.regs 0 = word (n + 1) := by
  have prior := CloneOutput.prior entry.space
  obtain ⟨image, ex, _⟩ := entry.signing.after ((start.kept copied.kept).trans work.frame.kept)
  have limit := entry.tx.limits.outputs
  have existing := lt.trans valid
  have small := existing.trans_le limit
  have signed := (cloneBounds (valid.le.trans limit) lt).1
  have fit := (cloneBounds (valid.trans_le limit) (lt.trans (Nat.lt_succ_self i))).2
  have count : readLE w.mem (signingSP + 112) 8 = word (i + 1) := by
    have size := work.fields.size
    rw [TxCopy.outputCount, ite_eq_right (signingSeparate single), ite_eq_left single] at size
    exact size
  have tab : readLE w.mem (signingSP + 104) 8 = TxCopy.outputTable := by
    have ptr := work.fields.outputs
    rw [CloneArray.address, ite_eq_right (Nat.ne_of_gt (Nat.zero_lt_of_lt valid))] at ptr
    exact ptr
  have addr : readLE w.mem (signingSP + 104) 8 + 8 * w.regs 0 =
      TxCopy.outputTable + word (8 * n) := by
    rw [tab, idx, word, word, BitVec.ofNat_mul]
    rfl
  have row := (CloneOutput.fresh small).1
  obtain ⟨slot, write, table⟩ := blankAccess entry.space existing
  obtain ⟨top, saved, thread, tls, low, high⟩ := work.caller
  obtain ⟨_, x, path, loc, sp, bp, gor, fs, lo, hi, r10, ax, mem⟩ :=
    signingBlankStep (p := entry.space.outputs.grant) (f := w.flags) (fs := w.fsBase)
      image ex (cloneRead prior (by decide)) top low high
      (by rw [idx, work.selected]; exact signed) (by rw [idx, count]; exact fit)
      (by rw [addr]; exact slot) (by rw [addr]; exact work.data.outputs.slot n existing)
      write (row.avoid ((readable (by decide)).mono (fun _ h => h.2)))
      (by rw [addr]; exact table)
      (cloneRead prior (by decide)) (work.frame.disabled entry start copied)
      (row.avoid ((readable (by decide)).mono (fun _ h => h.2)))
  rw [← pc] at path
  have frame : Framed w.mem x.mem (TxCopy.outputRow n) 32 := by
    rw [mem]
    exact blankRow_frame
  refine ⟨x, path, ⟨⟨sp.trans top, bp.trans saved, gor.trans thread, fs.trans tls,
    lo.trans low, hi.trans high⟩, r10.trans work.selected,
    work.fields.after frame (row.avoid ((readable (by decide)).mono (fun _ h => h.2))),
    ?_, work.frame.trans (.high row frame)⟩, loc, ?_⟩
  · rw [mem]
    exact work.data.blank existing
  rw [ax, idx, word, word, BitVec.ofNat_add]
  rfl

/-- The checked loop blanks exactly the rows before the selected
output and stops on that row, including when it is the first row. -/
theorem SigningWork.blanks (entry : CloneAt body i method ptr code t a)
    (start : CloneRequest body a b)
    (copied : CloneCopied body i method ptr code a b z)
    (single : isSingle method.toUInt32) (valid : i < body.outputs.val.length)
    {n : Nat} {w : State} (work : SigningWork body i method ptr code.length z 0 n w)
    (pc : w.pc = btcdAMD64CalcSignatureHashBase + 736)
    (idx : w.regs 0 = word n) (le : n ≤ i) :
    ∃ x, CheckedTrace entry.space.outputs.grant w x ∧
      SigningWork body i method ptr code.length z 0 i x ∧
      x.pc = btcdAMD64CalcSignatureHashBase + 736 ∧ x.regs 0 = word i := by
  by_cases done : n = i
  · subst n
    exact ⟨w, .refl, work, pc, idx⟩
  have lt := lt_of_le_of_ne le done
  obtain ⟨u, step, more, loc, next⟩ := work.blank entry start copied single valid pc idx lt
  obtain ⟨x, rest, full⟩ := more.blanks entry start copied single valid loc next lt
  exact ⟨x, step.trans rest, full⟩
termination_by i - n

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
