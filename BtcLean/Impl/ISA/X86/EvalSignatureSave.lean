import BtcLean.Impl.ISA.X86.EvalCheckSigSave

/-!
  # The Core x86-64 signature push operator saves its caller

  The script starts in RDI. The signature vector arrives in RSI.
  After the six pushes, the builder reserves 24 bytes for temporary
  arguments and the canary.

  Checked claims:
  * The linked entry saves six registers and reaches +24.
  * Both arguments remain available for the length checks.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Signature

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs data array script guard : Word} {s t : State} {n : Nat}

/-- The six pushes preserve the incoming callee-saved registers. -/
def prologue (m : Memory) (sp : Word) (r : Nat → Word) : Memory :=
  let a := storeLE 8 m (sp + 64) (r 15)
  let b := storeLE 8 a (sp + 56) (r 14)
  let c := storeLE 8 b (sp + 48) (r 13)
  let d := storeLE 8 c (sp + 40) (r 12)
  let e := storeLE 8 d (sp + 32) (r 5)
  storeLE 8 e (sp + 24) (r 3)

/-- The checked entry reaches the signature length load at +24.
The destination and vector are now also in RBX and RBP. -/
theorem save (code : Mapped base coreAMD64BuildSignatureScript m)
    (ex : UserSpan p.executable base coreAMD64BuildSignatureScript.size)
    (rsp : r 4 = sp + 72) (write : UserSpan p.writable sp 72) :
    CheckedArrives p ⟨base + 0, r, f, m, fs⟩ (fun t =>
      t.pc = base + 24 ∧ t.fsBase = fs ∧ t.mem = prologue m sp r ∧ t.regs 4 = sp ∧
      t.regs 3 = r 7 ∧ t.regs 5 = r 6 ∧ t.regs 7 = r 7 ∧ t.regs 6 = r 6) := by
  have safe := Payload.textAway write ex
  x86_block code
  simp only [rsp, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have s0 := code.afterStore 8 (r 15) (safe.storeField 64 8 (by decide))
  x86_block s0
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have s1 := s0.afterStore 8 (r 14) (safe.storeField 56 8 (by decide))
  x86_block s1
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have s2 := s1.afterStore 8 (r 13) (safe.storeField 48 8 (by decide))
  x86_block s2
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have s3 := s2.afterStore 8 (r 12) (safe.storeField 40 8 (by decide))
  x86_block s3
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have s4 := s3.afterStore 8 (r 5) (safe.storeField 32 8 (by decide))
  x86_block s4
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have s5 := s4.afterStore 8 (r 3) (safe.storeField 24 8 (by decide))
  x86_block s5 24
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  exact ⟨(ex.2 24 (by decide +kernel)).1, _, .refl,
    rfl, rfl, rfl, BitVec.add_zero sp, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Signature
