import BtcLean.Impl.ISA.X86.EngineWitnessSigningSequence

/-!
  # The full legacy sequence pass

  Checked claims:
  * Both active loop headers terminate at the original length.
  * The common continuation retains the method-specific sequence edits.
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

variable {w : State} {blank : Nat}

/-- Repeated tests and guarded edits terminate at the original input count. -/
theorem SigningWork.remaining (entry : CloneAt body i method ptr code t a)
    (start : CloneRequest body a b)
    (copied : CloneCopied body i method ptr code a b z)
    {n : Nat} {w : State} (work : SigningWork body i method ptr code.length z n blank w)
    (position : SigningSequenceAt body method n w) (le : n ≤ body.inputs.val.length) :
    ∃ x, CheckedTrace entry.space.outputs.grant w x ∧
      SigningWork body i method ptr code.length z body.inputs.val.length blank x ∧
      SigningSequenceAt body method body.inputs.val.length x := by
  by_cases eq : n = body.inputs.val.length
  · subst n
    exact ⟨w, .refl, work, position⟩
  have lt := lt_of_le_of_ne le eq
  obtain ⟨u, step, more, pos⟩ := work.sequence entry start copied position lt
  obtain ⟨x, rest, full⟩ := more.remaining entry start copied pos lt
  exact ⟨x, step.trans rest, full⟩
termination_by body.inputs.val.length - n

/-- NONE and SINGLE reach the same input-slice decision with every
other input sequence zeroed. All remaining methods preserve the original ones. -/
theorem SigningWork.sequences (entry : CloneAt body i method ptr code t a)
    (start : CloneRequest body a b)
    (copied : CloneCopied body i method ptr code a b z)
    (work : SigningWork body i method ptr code.length z 0 blank w)
    (choice : SigningSequenceChoice body method w) :
    ∃ x y, CheckedTrace entry.space.outputs.grant w x ∧ CheckedTrace permissions x y ∧
      SigningWork body i method ptr code.length z
        (TxCopy.sequenceCount method.toUInt32 body.inputs.val.length) blank y ∧
      y.pc = btcdAMD64CalcSignatureHashBase + 521 := by
  unfold SigningSequenceChoice at choice
  unfold TxCopy.sequenceCount
  split at choice
  · rename_i active
    rw [ite_eq_left active]
    obtain ⟨x, path, full, loc, idx, count⟩ := work.remaining entry start copied choice
      (Nat.zero_le _)
    have img := entry.signing.after ((start.kept copied.kept).trans full.frame.kept)
    obtain ⟨_, y, step, pos, regs, fs, mem⟩ :=
      signingSequenceExit (f := x.flags) (fs := x.fsBase) (isNone method.toUInt32)
        img.1 img.2.1 (idx.trans count.symm)
    rw [← loc] at step
    exact ⟨x, y, path, step, full.same (by rw [regs]) (by rw [regs]) (by rw [regs]) fs
      (by rw [regs]) (by rw [regs]) (by rw [regs]) mem, pos⟩
  rename_i other
  rw [ite_eq_right other]
  exact ⟨w, w, .refl, .refl, work, choice⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
