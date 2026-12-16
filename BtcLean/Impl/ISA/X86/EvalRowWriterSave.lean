import BtcLean.Impl.ISA.CoreWriterImages
import BtcLean.Impl.ISA.X86.EvalLegacyOutputCall

/-!
  # The x86-64 output writer frame

  The caller supplies the writer receiver and the output amount and script.
  The helper saves two registers before reserving its local storage.

  Checked claims:
  * The linked prologue saves RBP and RBX, loads the thread guard and
    stores the eight-byte amount at the base of its local frame.
-/

namespace BtcLean.Impl.ISA.X86.Eval.RowWriter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs : Word} {s t : State}

/-- Both preserved words, the local guard copy and the eight-byte amount. -/
def saved (m : Memory) (sp fs : Word) (r : Nat → Word) : Memory :=
  let a := storeLE 8 m (sp + 32) (r 5)
  let b := storeLE 8 a (sp + 24) (r 3)
  let c := storeLE 8 b (sp + 8) (readLE m (fs + 40) 8)
  storeLE 8 c sp (r 6)

/-- On entry the writer preserves both saved words, moves the receiver and
script into callee-saved registers and stores the amount and guard. -/
theorem save (code : Mapped base coreAMD64OutputWriter m)
    (ex : UserSpan p.executable base coreAMD64OutputWriter.size)
    (top : r 4 = sp + 40) (write : UserSpan p.writable sp 40)
    (tls : UserSpan p.readable (fs + 40) 8) (gap : DisjointRead sp 40 (fs + 40) 8) :
    CheckedArrives p ⟨base + 0, r, f, m, fs⟩ (fun t =>
      t.pc = base + 37 ∧ t.fsBase = fs ∧ t.mem = saved m sp fs r ∧
      t.regs 4 = sp ∧ t.regs 5 = r 7 ∧ t.regs 3 = r 2 ∧ t.regs 2 = 8 ∧
      t.regs 7 = r 7 ∧ t.regs 12 = r 12 ∧ t.regs 13 = r 13 ∧
      t.regs 14 = r 14 ∧ t.regs 15 = r 15) := by
  have safe := Payload.textAway write ex
  x86_block code
  simp only [top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have s0 := code.afterStore 8 (r 5) (safe.storeField 32 8 (by decide))
  x86_block s0
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have s1 := s0.afterStore 8 (r 3) (safe.storeField 24 8 (by decide))
  x86_block s1
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd,
    zeroAdd]
  refine ⟨tls, Spend.xSlot write (by decide), ?_⟩
  rw [(gap.storeField 24 8 (by decide)).read_store, (gap.storeField 32 8 (by decide)).read_store]
  have s2 := s1.afterStore 8 (readLE m (fs + 40) 8) (safe.storeField 8 8 (by decide))
  x86_block s2
  simp only [addZero, zeroAdd]
  exact ⟨by simpa using write.field 0 8 (by decide),
    (ex.2 37 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.RowWriter
