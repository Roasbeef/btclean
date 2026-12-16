import BtcLean.Impl.ISA.X86.EngineWitnessSigningOne

/-!
  # The transaction after input selection

  Checked claims:
  * The selected input pointer, count and capacity follow from
    the measured index and original table. Both arrays keep their edits.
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

/-- The transaction and caller after the input selection, immediately
before the request for the digest buffer. -/
structure SigningReady (body : TxBody) (i : Nat) (method : UInt8)
    (ptr : Word) (len : Nat) (z w : State) : Prop where
  /-- Execution has reached the shared allocation path. -/
  pc : w.pc = btcdAMD64CalcSignatureHashBase + 593
  /-- The caller's stack and thread registers are intact. -/
  caller : w.regs 4 = signingSP + 8 ∧ w.regs 5 = signingSP + 240 ∧ w.regs 14 = 0x6000 ∧
    w.fsBase = z.fsBase ∧ w.regs 46 = 0 ∧ w.regs 47 = 0
  /-- The original index is preserved. -/
  selected : w.regs 10 = word i
  /-- The working transaction has the method-specific vector headers. -/
  fields : SigningHeader body i method w.mem (signingSP + 72)
  /-- All record edits are visible through the allocated tables. -/
  data : SigningData body i ptr len body.inputs.val.length
    (TxCopy.sequenceCount method.toUInt32 body.inputs.val.length)
    (TxCopy.blankCount i method.toUInt32) w.mem
  /-- Original script data and caller slots outside the two working copies survive. -/
  frame : SigningFrame z.mem w.mem

/-- The two unsigned bounds hold for the selected input. The stores
leave the singleton pointing to that input at its original table index. -/
theorem SigningWork.slice (entry : CloneAt body i method ptr code t a)
    (start : CloneRequest body a b)
    (copied : CloneCopied body i method ptr code a b z)
    (work : SigningWork body i method ptr code.length z
      (TxCopy.sequenceCount method.toUInt32 body.inputs.val.length)
      (TxCopy.blankCount i method.toUInt32) w)
    (only : anyoneCanPay method.toUInt32)
    (pc : w.pc = btcdAMD64CalcSignatureHashBase + 534) :
    ∃ x, CheckedTrace permissions w x ∧ SigningReady body i method ptr code.length z x := by
  obtain ⟨image, ex, _⟩ := entry.signing.after ((start.kept copied.kept).trans work.frame.kept)
  have small := entry.tx.limits.inputs
  have valid := entry.tx.valid
  have inc : w.regs 10 + 1 = word (i + 1) := by
    rw [work.selected, word, word, BitVec.ofNat_add]
    rfl
  have capacity : readLE w.mem (signingSP + 96) 8 = word body.inputs.val.length :=
    work.fields.capacity
  have addr : readLE w.mem (signingSP + 80) 8 = TxCopy.inputTable := work.fields.inputs
  obtain ⟨_, u, test, atWrite, sp, bp, g, fs, lo, hi, idx, base, cap, mem⟩ :=
    signingAnyoneBounds (f := w.flags) (fs := w.fsBase) image ex work.caller.1
      (readable (by decide))
      (by rw [capacity, inc]; simp only [word, BitVec.toNat_ofNat]; omega)
      (by rw [inc, work.selected]; simp only [word, BitVec.toNat_ofNat]; omega)
  rw [← pc] at test
  rw [← mem] at image
  obtain ⟨_, x, write, done, top, saved, thread, tls, low, high, selected, out⟩ :=
    signingAnyoneStore (f := u.flags) (fs := u.fsBase) image ex (sp.trans work.caller.1)
      (writable (by decide) (by decide))
  rw [← atWrite] at write
  have delta : word body.inputs.val.length - word i = word (body.inputs.val.length - i) := by
    apply BitVec.eq_of_toNat_eq
    simp only [word, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have scale : 8 * word i = word (8 * i) := by
    rw [word, word, BitVec.ofNat_mul]
    rfl
  rw [base, cap, mem, addr, capacity, work.selected, delta, scale] at out
  have same := work.same sp bp g fs lo hi idx mem
  obtain ⟨r, b, th, seg, l, h⟩ := same.caller
  refine ⟨x, test.trans write, done, ⟨top.trans r, saved.trans b, thread.trans th,
    tls.trans seg, low.trans l, high.trans h⟩, selected.trans same.selected, ?_, ?_, ?_⟩
  · simp only [out, SigningHeader, only, ↓reduceIte]
    exact work.fields.one
  · rw [out]
    exact work.data.stack signingOne_frame (by decide)
  rw [out]
  exact work.frame.trans signingOne_kept

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
