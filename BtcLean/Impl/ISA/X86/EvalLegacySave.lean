import BtcLean.Impl.ISA.X86.EvalCheckerHashEntry

/-!
  # The x86-64 SignatureHash prologue

  The entry saves six registers before reserving 744 bytes of local
  space. R15 holds the transaction pointer, R14 the input index and
  RBX the script object. The immediate in RSI is the inverse of 13
  used to recover the input count from the two vector pointers.

  Checked claims:
  * The six writes and stack reservation reach the first local store.
  * The output pointer, hash type and amount pointer survive in registers.
-/

namespace BtcLean.Impl.ISA.X86.Eval.LegacyHash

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

/-- The six words pushed before allocating the local variables. -/
def spills (m : Memory) (sp : Word) (r : Nat → Word) : Memory :=
  let a := storeLE 8 m (sp + 784) (r 15)
  let b := storeLE 8 a (sp + 776) (r 14)
  let c := storeLE 8 b (sp + 768) (r 13)
  let d := storeLE 8 c (sp + 760) (r 12)
  let e := storeLE 8 d (sp + 752) (r 5)
  storeLE 8 e (sp + 744) (r 3)

/-- SignatureHash saves six registers, reserves its frame and keeps
the transaction, input index and script in R15, R14 and RBX. -/
theorem save (code : Mapped base coreAMD64SignatureHash m)
    (ex : UserSpan p.executable base coreAMD64SignatureHash.size)
    (top : r 4 = sp + 792) (write : UserSpan p.writable sp 792) :
    CheckedArrives p ⟨base + 0, r, f, m, fs⟩ (fun t =>
      t.pc = base + 40 ∧ t.fsBase = fs ∧ t.mem = spills m sp r ∧
      t.regs 4 = sp ∧ t.regs 15 = r 2 ∧
      t.regs 14 = ((r 1).truncate 32).zeroExtend 64 ∧ t.regs 3 = r 6 ∧
      t.regs 6 = 5675921253449092805 ∧ t.regs 7 = r 7 ∧ t.regs 8 = r 8 ∧
      t.regs 9 = r 9) := by
  have safe := Payload.textAway write ex
  x86_block code
  simp only [top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have s0 := code.afterStore 8 (r 15) (safe.storeField 784 8 (by decide))
  x86_block s0
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have s1 := s0.afterStore 8 (r 14) (safe.storeField 776 8 (by decide))
  x86_block s1
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have s2 := s1.afterStore 8 (r 13) (safe.storeField 768 8 (by decide))
  x86_block s2
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have s3 := s2.afterStore 8 (r 12) (safe.storeField 760 8 (by decide))
  x86_block s3
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have s4 := s3.afterStore 8 (r 5) (safe.storeField 752 8 (by decide))
  x86_block s4
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have s5 := s4.afterStore 8 (r 3) (safe.storeField 744 8 (by decide))
  x86_block s5 40
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  exact ⟨(ex.2 40 (by decide +kernel)).1, _, .refl,
    rfl, rfl, rfl, BitVec.add_zero sp, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.LegacyHash
