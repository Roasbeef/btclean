import BtcLean.Impl.ISA.X86.EvalDeletionSave

/-!
  # The signature encoding prologue

  This helper saves the same six words below the link as
  FindAndDelete but reserves only 40 bytes below the saves. We
  keep the earlier frame origin to reuse the same memory model.

  Checked claims:
  * The real pushes and reservation reach the load at +18.
  * The vector address, status pointer and flags are still the caller arguments.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Encoding

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs data array atByte script guard : Word} {s t : State} {n h : Nat}

/-- The six checked pushes and the stack adjustment reach +18 with
the signature slot, status pointer and verification flags intact. -/
theorem signatureSaveStatus (code : Mapped base coreAMD64CheckSignatureEncoding m)
    (ex : UserSpan p.executable base coreAMD64CheckSignatureEncoding.size)
    (rsp : r 4 = sp + 184) (write : UserSpan p.writable sp 184) :
    CheckedArrives p ⟨base + 0, r, f, m, fs⟩ (fun t =>
      t.pc = base + 18 ∧ t.fsBase = fs ∧ t.mem = CheckSig.prologue m sp r ∧
      t.regs 4 = sp + 96 ∧ t.regs 7 = r 7 ∧ t.regs 6 = r 6 ∧ t.regs 2 = r 2) := by
  have safe := Payload.textAway write ex
  x86_block code
  simp only [rsp, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have s0 := code.afterStore 8 (r 15) (safe.storeField 176 8 (by decide))
  x86_block s0
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have s1 := s0.afterStore 8 (r 14) (safe.storeField 168 8 (by decide))
  x86_block s1
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have s2 := s1.afterStore 8 (r 13) (safe.storeField 160 8 (by decide))
  x86_block s2
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have s3 := s2.afterStore 8 (r 12) (safe.storeField 152 8 (by decide))
  x86_block s3
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have s4 := s3.afterStore 8 (r 5) (safe.storeField 144 8 (by decide))
  x86_block s4
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have s5 := s4.afterStore 8 (r 3) (safe.storeField 136 8 (by decide))
  x86_block s5 18
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  exact ⟨(ex.2 18 (by decide +kernel)).1, _, .refl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The six checked pushes and the stack adjustment reach +18 with
the signature slot and verification flags intact. -/
theorem signatureSave (code : Mapped base coreAMD64CheckSignatureEncoding m)
    (ex : UserSpan p.executable base coreAMD64CheckSignatureEncoding.size)
    (rsp : r 4 = sp + 184) (write : UserSpan p.writable sp 184) :
    CheckedArrives p ⟨base + 0, r, f, m, fs⟩ (fun t =>
      t.pc = base + 18 ∧ t.fsBase = fs ∧ t.mem = CheckSig.prologue m sp r ∧
      t.regs 4 = sp + 96 ∧ t.regs 7 = r 7 ∧ t.regs 6 = r 6) := by
  obtain ⟨ok, t, path, pc, seg, mem, top, input, flags, _⟩ :=
    signatureSaveStatus (fs := fs) (f := f) code ex rsp write
  exact ⟨ok, t, path, pc, seg, mem, top, input, flags⟩

end BtcLean.Impl.ISA.X86.Eval.Encoding
