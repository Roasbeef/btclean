import BtcLean.Impl.ISA.X86.EvalDupPrepare

/-!
  # Preparing x86-64 OP_DUP for an empty vector

  Equal source cursors branch around the payload allocation. The cold
  block supplies a null pointer to the same temporary setup.

  Checked claims:
  * The branch clears the temporary header before any call.
  * The setup reaches the short-length test with zero in both operands.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Dup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)
open Payload (sparePrepared sparePrepared_frame)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs old stack script : Word}

private def nullPiece := isa_region coreAMD64EvalScript 8150 7

/-- The cold block supplies a null payload pointer. -/
def nullCode := nullPiece.val

/-- The cold block is cut from the pinned interpreter. -/
theorem null_eq : nullCode = region coreAMD64EvalScript 8150 7 := nullPiece.property

/-- With a null top item the handler clears the temporary header and
skips the payload allocator. -/
theorem emptyRequest {front : Word} (mapped : Mapped base handler m)
    (bp : r 5 = sp + 1840) (aligned : sp.toNat % 16 = 0)
    (access : UserSpan p.readable sp 1848) (dest : UserSpan p.writable sp 1848)
    (arg : readLE m (sp + 160#64) 8 = stack) (read : UserSpan p.readable stack 24)
    (head : Output.Header m stack front (old + 24) (old + 24))
    (src : UserSpan p.readable old 24) (item : Output.Header m old 0 0 0)
    (target : (base + 1494).toNat < 2 ^ 47)
    (ex : UserSpan p.executable base handler.size) (occupied : old + 24 ≠ front) :
    CheckedArrives p ⟨base + 0, r, f, m, fs⟩ (fun t =>
      t.pc = base + 1494 ∧ t.fsBase = fs ∧ t.regs 4 = r 4 ∧ t.regs 5 = sp + 1840 ∧
      t.regs 3 = 0 ∧ t.regs 13 = old ∧ t.regs 12 = r 12 ∧ t.mem = cleared m sp) := by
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
  have stop : readLE m (old + 8#64) 8 = 0 := item.2.1
  rw [stop, item.1, BitVec.sub_self]
  have a := Eval.mapStore (v := 0) mapped ex
    (Spend.xSlot (off := 736#64) (n := 8) dest (by decide))
  have b := Eval.mapStore (v := 0) a ex (Spend.xSlot (off := 744#64) (n := 8) dest (by decide))
  x86_block b
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot dest (by decide), ?_⟩
  have c := Eval.mapStore (v := 0) b ex (Spend.xSlot (off := 752#64) (n := 8) dest (by decide))
  x86_block c
  exact ⟨target, _, .refl, rfl, rfl, rfl, bp, rfl, rfl, rfl, rfl⟩

/-- The null pointer reaches the common setup, which installs three
zero cursors and compares the zero length with one. -/
theorem emptyPrepare (null : Mapped (base + 1494) nullCode m) (mapped : Mapped base handler m)
    (bp : r 5 = sp + 1840) (aligned : sp.toNat % 16 = 0) (len : r 3 = 0) (slot : r 13 = old)
    (dest : UserSpan p.writable sp 1848) (src : UserSpan p.readable old 24)
    (away : DisjointRead (sp + 736#64) 24 old 24) (item : Output.Header m old 0 0 0)
    (target : (base + 3007).toNat < 2 ^ 47)
    (cold : UserSpan p.executable (base + 1494) nullCode.size)
    (ex : UserSpan p.executable base handler.size) :
    CheckedArrives p ⟨base + 1494, r, f, m, fs⟩ (fun t =>
      t.pc = base + 3007 ∧ t.fsBase = fs ∧ t.regs 4 = r 4 ∧ t.regs 5 = sp + 1840 ∧
      t.regs 12 = r 12 ∧ t.regs 1 = 0 ∧ t.regs 0 = 0 ∧ t.flags = .compare true 0 1 ∧
      t.mem = sparePrepared m (sp + 736#64) 0 0) := by
  generalize line : base + 1494 = whereAt at null cold ⊢
  rw [← BitVec.add_zero whereAt]
  x86_block null
  rw [← line, BitVec.add_assoc]
  change CheckedArrives p ⟨base + 96, _, _, _, _⟩ _
  x86_block mapped
  simp only [bp, len, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot dest (by decide), ?_⟩
  have a := Eval.mapStore (v := 0) mapped ex
    (Spend.xSlot (off := 752#64) (n := 8) dest (by decide))
  x86_block a
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot dest (by decide), alignedTemp aligned, ?_⟩
  have b := Eval.mapStore (v := 0) a ex (Spend.xSlot (off := 736#64) (n := 8) dest (by decide))
  have c := Eval.mapStore (v := 0) b ex (Spend.xSlot (off := 744#64) (n := 8) dest (by decide))
  x86_block c
  simp only [slot, zeroAdd, addZero]
  have initial : UserSpan p.readable old 8 := by simpa using src.field 0 8 (by decide)
  refine ⟨initial, Spend.xSlot src (by decide), ?_⟩
  have visit := sparePrepared_frame m (sp + 736#64) 0 0
  have hd := visit _ _ (away.field 0 8 (by decide))
  have tl := visit _ _ (away.field 8 8 (by decide))
  have zero : (0 : Word) + word 0 = 0 := rfl
  simp only [sparePrepared, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero, zero] at hd tl
  have plain : (8 : Word) = 8#64 := rfl
  have stop : readLE m (old + 8#64) 8 = 0 := item.2.1
  rw [show old + 8 = old + 8#64 by rw [plain], tl, hd, stop, item.1, BitVec.sub_self]
  rw [ite_eq_left (show decide ((0#64).toInt ≤ (1 : Word).toInt) = true by decide)]
  exact ⟨target, _, .refl, rfl, rfl, rfl, bp, rfl, rfl, rfl, rfl,
    by simp [sparePrepared, BitVec.add_assoc]⟩

end BtcLean.Impl.ISA.X86.Eval.Dup
