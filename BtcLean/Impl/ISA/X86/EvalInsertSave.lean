import BtcLean.Impl.ISA.X86.EvalSignatureValue

/-!
  # The Core x86-64 inline insertion saves its caller

  The selected prevector helper receives three pointers. A byte
  reference lives above the helper and is retained in R14 across
  the subsequent call to memmove.

  Checked claims:
  * The linked prologue preserves five registers below the link.
  * The destination, insertion point and reference survive to +21.
-/

namespace BtcLean.Impl.ISA.X86.Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs data atByte script guard : Word} {s t : State} {n : Nat}

/-- The five saved words sit directly below the caller's link. -/
def prologue (m : Memory) (sp : Word) (r : Nat → Word) : Memory :=
  let a := storeLE 8 m (sp + 48) (r 14)
  let b := storeLE 8 a (sp + 40) (r 13)
  let c := storeLE 8 b (sp + 32) (r 12)
  let d := storeLE 8 c (sp + 24) (r 5)
  storeLE 8 d (sp + 16) (r 3)

/-- The checked push sequence and reservation reach the size load,
with the three arguments retained in saved registers. -/
theorem save (code : Mapped base coreAMD64PrevectorInsert m)
    (ex : UserSpan p.executable base coreAMD64PrevectorInsert.size)
    (top : r 4 = sp + 56) (write : UserSpan p.writable sp 56) :
    CheckedArrives p ⟨base + 0, r, f, m, fs⟩ (fun t =>
      t.pc = base + 21 ∧ t.fsBase = fs ∧ t.mem = prologue m sp r ∧
      t.regs 4 = sp ∧ t.regs 14 = r 2 ∧ t.regs 5 = r 7 ∧
      t.regs 3 = r 6 ∧ t.regs 7 = r 7 ∧ t.regs 15 = r 15) := by
  have safe := Payload.textAway write ex
  x86_block code
  simp only [top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have s0 := code.afterStore 8 (r 14) (safe.storeField 48 8 (by decide))
  x86_block s0
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have s1 := s0.afterStore 8 (r 13) (safe.storeField 40 8 (by decide))
  x86_block s1
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have s2 := s1.afterStore 8 (r 12) (safe.storeField 32 8 (by decide))
  x86_block s2
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have s3 := s2.afterStore 8 (r 5) (safe.storeField 24 8 (by decide))
  x86_block s3
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have s4 := s3.afterStore 8 (r 3) (safe.storeField 16 8 (by decide))
  x86_block s4 21
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  exact ⟨(ex.2 21 (by decide +kernel)).1, _, .refl,
    rfl, rfl, rfl, BitVec.add_zero sp, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.InlineInsert
