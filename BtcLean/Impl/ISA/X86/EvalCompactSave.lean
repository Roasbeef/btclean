import BtcLean.Impl.ISA.CoreCompactImages
import BtcLean.Impl.ISA.X86.EvalLegacyAllCount

/-!
  # The x86-64 CompactSize writer frame

  The caller supplies the writer receiver and the unsigned input count.
  The helper saves two registers before reserving its local storage.

  Checked claims:
  * The linked prologue saves RBP and RBX, loads the thread guard and
    reaches the first size test with the original count and receiver.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Compact

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs : Word} {s t : State}

/-- The two preserved words and the local copy of the thread guard. -/
def saved (m : Memory) (sp fs : Word) (r : Nat → Word) : Memory :=
  let a := storeLE 8 m (sp + 48) (r 5)
  let b := storeLE 8 a (sp + 40) (r 3)
  storeLE 8 b (sp + 24) (readLE m (fs + 40) 8)

/-- On entry the writer preserves both saved words, moves the receiver and
count into callee-saved registers and stores the thread guard at offset 24. -/
theorem save (code : Mapped base coreAMD64WriteCompactSize m)
    (ex : UserSpan p.executable base coreAMD64WriteCompactSize.size)
    (top : r 4 = sp + 56) (write : UserSpan p.writable sp 56)
    (tls : UserSpan p.readable (fs + 40) 8) (gap : DisjointRead sp 56 (fs + 40) 8) :
    CheckedArrives p ⟨base + 0, r, f, m, fs⟩ (fun t =>
      t.pc = base + 30 ∧ t.fsBase = fs ∧ t.mem = saved m sp fs r ∧
      t.regs 4 = sp ∧ t.regs 5 = r 7 ∧ t.regs 3 = r 6 ∧ t.regs 6 = r 6 ∧
      t.regs 7 = r 7 ∧ t.regs 12 = r 12 ∧ t.regs 13 = r 13 ∧
      t.regs 14 = r 14 ∧ t.regs 15 = r 15) := by
  have safe := Payload.textAway write ex
  x86_block code
  simp only [top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have s0 := code.afterStore 8 (r 5) (safe.storeField 48 8 (by decide))
  x86_block s0
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have s1 := s0.afterStore 8 (r 3) (safe.storeField 40 8 (by decide))
  x86_block s1
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd,
    zeroAdd]
  refine ⟨tls, Spend.xSlot write (by decide), ?_⟩
  rw [(gap.storeField 40 8 (by decide)).read_store, (gap.storeField 48 8 (by decide)).read_store]
  refine ⟨(ex.2 30 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, ?_, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl⟩
  exact BitVec.add_zero _

end BtcLean.Impl.ISA.X86.Eval.Compact
