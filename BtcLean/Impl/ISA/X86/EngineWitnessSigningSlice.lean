import BtcLean.Impl.ISA.X86.EngineWitnessSigningReady

/-!
  # The signing input table

  Checked claims:
  * The saved method chooses between the original table and the
    guarded singleton. Both paths reach the same allocation site.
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

/-- The bit in the actual saved four-byte method selects either the
unchanged table or the guarded update to a one-input table. -/
theorem SigningWork.ready (entry : CloneAt body i method ptr code t a)
    (start : CloneRequest body a b)
    (copied : CloneCopied body i method ptr code a b z)
    {w : State} (work : SigningWork body i method ptr code.length z
      (TxCopy.sequenceCount method.toUInt32 body.inputs.val.length)
      (TxCopy.blankCount i method.toUInt32) w)
    (pc : w.pc = btcdAMD64CalcSignatureHashBase + 521) :
    ∃ x, CheckedTrace permissions w x ∧ SigningReady body i method ptr code.length z x := by
  obtain ⟨image, ex, _⟩ := entry.signing.after ((start.kept copied.kept).trans work.frame.kept)
  obtain ⟨_, _, _, _, _, _, kind, _, _⟩ := work.frame.slots copied.slots
  obtain ⟨_, u, test, point, sp, bp, g, fs, lo, hi, idx, mem⟩ :=
    signingAnyone (f := w.flags) (fs := w.fsBase) image ex work.caller.1
      (readable (by decide)) kind
  rw [← pc] at test
  have same := work.same sp bp g fs lo hi idx mem
  by_cases only : anyoneCanPay method.toUInt32
  · rw [ite_eq_left only] at point
    obtain ⟨x, store, done⟩ := same.slice entry start copied only point
    exact ⟨x, test.trans store, done⟩
  rw [ite_eq_right only] at point
  refine ⟨u, test, point, same.caller, same.selected, ?_, same.data, same.frame⟩
  rw [SigningHeader, ite_eq_right only, ite_eq_right only, ite_eq_right only]
  exact same.fields

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
