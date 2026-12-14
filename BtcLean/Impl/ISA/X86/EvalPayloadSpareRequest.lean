import BtcLean.Impl.ISA.X86.EvalPayloadDispatch
import BtcLean.Impl.ISA.X86.StackCopyArray

/-!
  # The x86-64 inline vector insertion request

  With room in the main stack, the handler clears the slot it is
  about to fill and calls operator new for the reader's byte count.

  Checked claims:
  * The checked request uses the old end, exact length and real link.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open VectorFrame (zeroAdd addZero)
open Numeric (handler)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs buf ptr array elt stack limit a : Word} {tail : List UInt8} {count n : Nat}
  {t : State}

/-- For a positive payload with MINIMALDATA off and an unused stack slot,
the in-place branch clears that slot and requests the exact byte count. -/
theorem spareRequest (mapped : Mapped base handler m)
    (top : r 4 = sp) (bp : r 5 = sp + 1840)
    (access : UserSpan p.readable sp 1848) (write : UserSpan p.writable (sp - 8) 8)
    (minimal : (readLE m (sp + 68#64) 4).truncate 32 = 0)
    (ptr : readLE m (sp + 160#64) 8 = stack)
    (read : UserSpan p.readable stack 24) (head : Output.Header m stack array elt limit)
    (room : elt ≠ limit) (dest : UserSpan p.writable elt 24)
    (src : readLE m (sp + 288#64) 8 = buf)
    (stop : readLE m (sp + 296#64) 8 = buf + word n)
    (pos : 0 < n) (bound : n ≤ 520)
    (target : (base + 2972794).toNat < 2 ^ 47)
    (ex : UserSpan p.executable base handler.size) :
    CheckedArrives p ⟨base + 627, r, f, m, fs⟩ (fun t =>
      t.pc = base + 2972794 ∧ t.fsBase = fs ∧ t.regs 4 = sp - 8 ∧
      t.regs 5 = sp + 1840 ∧ t.regs 3 = elt ∧ t.regs 7 = word n ∧
      t.regs 13 = word n ∧ t.regs 12 = r 12 ∧
      t.mem = storeLE 8 (StackCopy.cleared m elt) (sp - 8) (base + 730)) := by
  x86_block mapped
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot access (by decide), ?_⟩
  rw [minimal, ite_eq_left (by decide)]
  x86_block mapped
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd, ptr]
  refine ⟨Spend.xSlot access (by decide), Spend.xSlot read (by decide),
    Spend.xSlot read (by decide), ?_⟩
  rw [head.2.1, head.2.2, ite_eq_right (by simpa using room)]
  x86_block mapped
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd, stop, src]
  have tail := Spend.xSlot (off := 16#64) (n := 8) dest (by decide)
  refine ⟨Spend.xSlot access (by decide), Spend.xSlot access (by decide), tail, ?_⟩
  have a := Eval.mapStore (v := 0) mapped ex tail
  x86_block a
  simp only [zeroAdd, addZero]
  have pair : UserSpan p.writable elt 16 := by simpa using dest.field 0 16 (by decide)
  refine ⟨pair, ?_⟩
  have lo : UserSpan p.writable elt 8 := by simpa using dest.field 0 8 (by decide)
  have b := Eval.mapStore (v := 0) a ex lo
  have c := Eval.mapStore (v := 0) b ex (Spend.xSlot (off := 8#64) (n := 8) dest (by decide))
  x86_block c
  have ne : buf + word n ≠ buf := by
    intro eq
    have same := congrArg (· - buf) eq
    rw [BitVec.add_comm buf, BitVec.add_sub_cancel, BitVec.sub_self] at same
    have h := Tokenizer.word_signed (by omega : n < 2 ^ 63)
    rw [same] at h
    simp at h
    omega
  rw [ite_eq_right (by simpa using ne)]
  x86_block c
  rw [BitVec.add_comm buf, BitVec.add_sub_cancel, Tokenizer.word_signed (by omega)]
  rw [ite_eq_right (by simp)]
  x86_block c
  simp only [top]
  exact ⟨write, target, _, .refl, rfl, rfl, rfl, bp, rfl, rfl, rfl, rfl,
    by simp [StackCopy.cleared]⟩

end BtcLean.Impl.ISA.X86.Eval.Payload
