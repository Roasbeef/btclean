import BtcLean.Impl.ISA.X86.EvalDupDispatch

/-!
  # The x86-64 OP_DUP temporary vector request

  With a nonempty top item, the linked handler locates the old top,
  clears the temporary vector and requests the original byte length.

  Checked claims:
  * The actual call link and the frame and source registers survive
    to the allocation request with all three temporary fields clear.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Dup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs ptr old stack buf script : Word} {n : Nat}

private def piece := isa_region coreAMD64EvalScript 6656 258

/-- The main linked OP_DUP handler includes the final delete continuation. -/
def handler := piece.val

/-- The handler starts at the checked destination of table entry 39. -/
theorem handler_eq : handler = region coreAMD64EvalScript 6656 258 := piece.property

/-- The temporary vector starts empty in EvalScript's frame. -/
def cleared (m : Memory) (sp : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 m (sp + 736#64) 0) (sp + 744#64) 0) (sp + 752#64) 0

/-- The temporary header lies on a 16-byte boundary as required by MOVAPS. -/
theorem alignedTemp (aligned : sp.toNat % 16 = 0) : (sp + 736#64).toNat % 16 = 0 := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

set_option maxHeartbeats 1500000 in
-- Check the nonempty stack and source branches through the pushed link.
/-- With a nonempty top item the checked handler requests exactly its
length, retaining the original slot and script pointers. -/
theorem request {front : Word} (mapped : Mapped base handler m)
    (top : r 4 = sp) (bp : r 5 = sp + 1840) (aligned : sp.toNat % 16 = 0)
    (access : UserSpan p.readable sp 1848) (dest : UserSpan p.writable sp 1848)
    (write : UserSpan p.writable (sp - 8) 8)
    (arg : readLE m (sp + 160#64) 8 = stack)
    (read : UserSpan p.readable stack 24)
    (head : Output.Header m stack front (old + 24) (old + 24))
    (src : UserSpan p.readable old 24)
    (start : readLE m old 8 = ptr) (stop : readLE m (old + 8#64) 8 = ptr + word n)
    (pos : 0 < n) (bound : n ≤ 520)
    (target : (base + 2967232).toNat < 2 ^ 47)
    (ex : UserSpan p.executable base handler.size) (occupied : old + 24 ≠ front := by simp) :
    CheckedArrives p ⟨base + 0, r, f, m, fs⟩ (fun t =>
      t.pc = base + 2967232 ∧ t.fsBase = fs ∧ t.regs 4 = sp - 8 ∧
      t.regs 5 = sp + 1840 ∧ t.regs 3 = word n ∧ t.regs 7 = word n ∧
      t.regs 13 = old ∧ t.regs 12 = r 12 ∧
      t.mem = storeLE 8 (cleared m sp) (sp - 8) (base + 93)) := by
  x86_block mapped
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd, arg, addZero]
  have obj : UserSpan p.readable stack 8 := by simpa using read.field 0 8 (by decide)
  refine ⟨Spend.xSlot access (by decide), Spend.xSlot read (by decide), obj, ?_⟩
  rw [head.2.1, head.1, ite_eq_right (by simpa using occupied)]
  x86_block mapped
  have width : old + 24 - front ≠ 0 := by
    intro h
    exact occupied (by rw [← BitVec.sub_add_cancel (old + 24) front, h, zeroAdd])
  rw [ite_eq_right (by simpa using width)]
  x86_block mapped
  have last (i : Word) : front + (old + 24 - front + i) = old + (24 + i) := by
    rw [← BitVec.add_assoc, BitVec.add_comm front, BitVec.sub_add_cancel, BitVec.add_assoc]
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd,
    last, BitVec.add_zero]
  have slot : UserSpan p.readable old 8 := by simpa using src.field 0 8 (by decide)
  refine ⟨Spend.xSlot src (by decide), slot, Spend.xSlot dest (by decide),
    alignedTemp aligned, ?_⟩
  rw [stop, start]
  have a := Eval.mapStore (v := 0) mapped ex
    (Spend.xSlot (off := 736#64) (n := 8) dest (by decide))
  have b := Eval.mapStore (v := 0) a ex (Spend.xSlot (off := 744#64) (n := 8) dest (by decide))
  x86_block b
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot dest (by decide), ?_⟩
  have c := Eval.mapStore (v := 0) b ex (Spend.xSlot (off := 752#64) (n := 8) dest (by decide))
  x86_block c
  have ne : ptr + word n ≠ ptr := by
    intro eq
    have same := congrArg (· - ptr) eq
    rw [BitVec.add_comm ptr, BitVec.add_sub_cancel, BitVec.sub_self] at same
    have h := Tokenizer.word_signed (by omega : n < 2 ^ 63)
    rw [same] at h
    simp at h
    omega
  rw [ite_eq_right (by simpa using ne)]
  x86_block c
  rw [BitVec.add_comm ptr, BitVec.add_sub_cancel, Tokenizer.word_signed (by omega)]
  rw [ite_eq_right (by simp)]
  x86_block c
  simp only [top]
  exact ⟨write, target, _, .refl, rfl, rfl, rfl, bp, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Dup
