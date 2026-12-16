import BtcLean.Impl.ISA.X86.EngineWitnessSigningBlankProgress

/-!
  # From the output edits to both sequence loops

  Checked claims:
  * The SINGLE loop leaves the selected output intact.
  * Its exit and the NONE branch both use the original input count.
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

variable {w : State} {len seq blank : Nat}

/-- Each active sequence loop tests the count from the working
input header, with AX as its cursor. -/
def SigningSequenceAt (body : TxBody) (method : UInt8) (n : Nat) (x : State) : Prop :=
  x.pc = btcdAMD64CalcSignatureHashBase + (if isNone method.toUInt32 then 897 else 832) ∧
    x.regs 0 = word n ∧ x.regs 1 = word body.inputs.val.length

/-- Only NONE and SINGLE enter a sequence loop. -/
def SigningSequenceChoice (body : TxBody) (method : UInt8) (x : State) : Prop :=
  if isNone method.toUInt32 || isSingle method.toUInt32 then
    SigningSequenceAt body method 0 x
  else x.pc = btcdAMD64CalcSignatureHashBase + 521

/-- A branch without writes preserves the entire transaction view
when the caller registers, selected index and memory are unchanged. -/
theorem SigningWork.same (work : SigningWork body i method ptr len z seq blank w)
    (sp : x.regs 4 = w.regs 4) (bp : x.regs 5 = w.regs 5) (g : x.regs 14 = w.regs 14)
    (fs : x.fsBase = w.fsBase) (lo : x.regs 46 = w.regs 46) (hi : x.regs 47 = w.regs 47)
    (idx : x.regs 10 = w.regs 10) (mem : x.mem = w.mem) :
    SigningWork body i method ptr len z seq blank x := by
  obtain ⟨top, saved, thread, tls, low, high⟩ := work.caller
  exact ⟨⟨sp.trans top, bp.trans saved, g.trans thread, fs.trans tls, lo.trans low,
    hi.trans high⟩, idx.trans work.selected, mem.symm ▸ work.fields,
    mem.symm ▸ work.data, mem.symm ▸ work.frame⟩

/-- Only SINGLE blanks rows. Its checked exit restores the input
count before the sequence loop. Both other paths require no output writes. -/
theorem SigningWork.blanked (entry : CloneAt body i method ptr code t a)
    (start : CloneRequest body a b)
    (copied : CloneCopied body i method ptr code a b z)
    (regular : ¬(isSingle method.toUInt32 ∧ body.outputs.val.length ≤ i))
    (work : SigningWork body i method ptr code.length z 0 0 w)
    (choice : SigningChoice body method w) :
    ∃ x y, CheckedTrace entry.space.outputs.grant w x ∧ CheckedTrace permissions x y ∧
      SigningWork body i method ptr code.length z 0 (TxCopy.blankCount i method.toUInt32) y ∧
      SigningSequenceChoice body method y := by
  by_cases single : isSingle method.toUInt32
  · have none := signingSeparate single
    rw [SigningChoice, ite_eq_right none, ite_eq_left single] at choice
    have valid : i < body.outputs.val.length := lt_of_not_ge (fun h => regular ⟨single, h⟩)
    obtain ⟨x, run, full, pc, idx⟩ :=
      work.blanks entry start copied single valid choice.1 choice.2 (Nat.zero_le _)
    have img := entry.signing.after ((start.kept copied.kept).trans full.frame.kept)
    obtain ⟨_, y, step, pos, sp, bp, g, fs, lo, hi, r10, zero, count, mem⟩ :=
      signingBlankExit (f := x.flags) (fs := x.fsBase) img.1 img.2.1 (readable (by decide))
        full.caller.1 (idx.trans full.selected.symm)
    rw [← pc] at step
    rw [TxCopy.blankCount, ite_eq_left single]
    refine ⟨x, y, run, step, full.same sp bp g fs lo hi r10 mem, ?_⟩
    simp only [SigningSequenceChoice, single, Bool.or_true, ↓reduceIte, SigningSequenceAt, none]
    exact ⟨pos, zero, count.trans full.fields.length⟩
  rw [TxCopy.blankCount, ite_eq_right single]
  refine ⟨w, w, .refl, .refl, work, ?_⟩
  by_cases none : isNone method.toUInt32
  · rw [SigningChoice, ite_eq_left none] at choice
    simp only [SigningSequenceChoice, none, Bool.true_or, ↓reduceIte, SigningSequenceAt]
    exact choice
  rw [SigningChoice, ite_eq_right none, ite_eq_right single] at choice
  simpa [SigningSequenceChoice, single, none] using choice

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
