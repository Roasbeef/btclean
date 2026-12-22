import BtcLean.Impl.ISA.X86.EvalCheckSigSave

/-!
  # The flag word in the x86-64 signature helper prologue

  The incoming argument occupies R9D. The helper copies those
  same 32 bits to R13D after saving the old register.

  Checked claims:
  * The six pushes and stack reservation preserve both arguments.
  * The zero-extended consensus word is in R13 at offset 26.
-/

namespace BtcLean.Impl.ISA.X86.Eval.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs data array checker err slot guard : Word} {s t : State}

/-- The entry pushes six registers, remembers both arguments and
the actual flags, then reserves 136 more bytes for its local data. -/
theorem saveFlags {mask : BitVec 32} (code : Mapped base coreAMD64EvalCheckSig m)
    (ex : UserSpan p.executable base coreAMD64EvalCheckSig.size)
    (rsp : r 4 = sp + 184) (flags : r 9 = mask.zeroExtend 64)
    (write : UserSpan p.writable sp 184) :
    CheckedArrives p ⟨base + 0, r, f, m, fs⟩ (fun t =>
      t.pc = base + 26 ∧ t.fsBase = fs ∧ t.mem = prologue m sp r ∧ t.regs 4 = sp ∧
      t.regs 5 = r 7 ∧ t.regs 12 = r 6 ∧ t.regs 13 = mask.zeroExtend 64 ∧
      t.regs 2 = r 2 ∧ t.regs 1 = r 1) := by
  have low : (mask.zeroExtend 64).truncate 32 = mask := by
    simp [BitVec.truncate, BitVec.zeroExtend]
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
  x86_block s5 26
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd,
    flags, low]
  exact ⟨(ex.2 26 (by decide +kernel)).1, _, .refl,
    rfl, rfl, rfl, BitVec.add_zero sp, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.CheckSig
