import BtcLean.Impl.ISA.X86.EvalCheckerCall

/-!
  # Entering CheckECDSASignature

  The method uses a frame pointer and saves RBX after moving the
  signature argument into R12. The six writes leave the return
  address above the callee frame.

  Checked claims:
  * Six stack stores and the local reservation lead to +27.
  * The remaining checker arguments retain their incoming values.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Checker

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

/-- The prologue saves the six callee-saved registers below the link,
starting with the old frame pointer. -/
def spills (m : Memory) (sp : Word) (r : Nat → Word) : Memory :=
  let a := storeLE 8 m (sp + 208) (r 5)
  let b := storeLE 8 a (sp + 200) (r 15)
  let c := storeLE 8 b (sp + 192) (r 14)
  let d := storeLE 8 c (sp + 184) (r 13)
  let e := storeLE 8 d (sp + 176) (r 12)
  storeLE 8 e (sp + 168) (r 3)

/-- The ECDSA method pushes six words, installs RBP, reserves
168 more bytes and retains the signature slot in R12. -/
theorem save (code : Mapped base coreAMD64CheckECDSASignature m)
    (ex : UserSpan p.executable base coreAMD64CheckECDSASignature.size)
    (top : r 4 = sp + 216) (write : UserSpan p.writable sp 216) :
    CheckedArrives p ⟨base + 0, r, f, m, fs⟩ (fun t =>
      t.pc = base + 27 ∧ t.fsBase = fs ∧ t.mem = spills m sp r ∧
      t.regs 4 = sp ∧ t.regs 5 = sp + 208 ∧ t.regs 12 = r 6 ∧
      t.regs 7 = r 7 ∧ t.regs 2 = r 2 ∧ t.regs 1 = r 1 ∧ t.regs 8 = r 8) := by
  have safe := Payload.textAway write ex
  x86_block code
  simp only [top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have s0 := code.afterStore 8 (r 5) (safe.storeField 208 8 (by decide))
  x86_block s0
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have s1 := s0.afterStore 8 (r 15) (safe.storeField 200 8 (by decide))
  x86_block s1
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have s2 := s1.afterStore 8 (r 14) (safe.storeField 192 8 (by decide))
  x86_block s2
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have s3 := s2.afterStore 8 (r 13) (safe.storeField 184 8 (by decide))
  x86_block s3
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have s4 := s3.afterStore 8 (r 12) (safe.storeField 176 8 (by decide))
  x86_block s4
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have s5 := s4.afterStore 8 (r 3) (safe.storeField 168 8 (by decide))
  x86_block s5 27
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  exact ⟨(ex.2 27 (by decide +kernel)).1, _, .refl,
    rfl, rfl, rfl, BitVec.add_zero sp, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Checker
