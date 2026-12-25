import BtcLean.Impl.ISA.LegacyImages
import BtcLean.Impl.ISA.X86.FetchPrevOutNone

/-!
  # The x86-64 output lookup up to its allocation

  With a fetcher, fetchInputPrevOut makes a table with one pointer for each
  input of the transaction.

  Checked claims:
  * For an index in range the function asks for a table of that length.
  * It writes only to its frame, which then holds its arguments.
-/

namespace BtcLean.Impl.ISA.X86.FetchPrevOut

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {r : Nat → Word} {f : Flags} {m : Memory} {sp n fs : Word}

private theorem zeroAdd (a : Word) : 0 + a = a := BitVec.zero_add a

/-- The frame during the allocation. The function was called with the registers
`r`, and the transaction has `n` inputs. The address `sp` is the lowest one that
the function writes. -/
structure Spilled (m : Memory) (r : Nat → Word) (sp n : Word) (heap : Memory) : Prop where
  /-- Nothing else changed. -/
  frame : Framed m heap sp 160
  /-- The return link of the caller. -/
  outer : readLE heap (sp + 120) 8 = readLE m (sp + 120) 8
  /-- The base pointer of the caller. -/
  base : readLE heap (sp + 112) 8 = r 5
  /-- The number of inputs. -/
  count : readLE heap (sp + 96) 8 = n
  /-- The transaction. -/
  tx : readLE heap (sp + 128) 8 = r 0
  /-- The index of the input. -/
  index : readLE heap (sp + 136) 8 = r 3
  /-- The method table of the fetcher. -/
  itab : readLE heap (sp + 144) 8 = r 1
  /-- The fetcher. -/
  data : readLE heap (sp + 152) 8 = r 7

set_option hygiene false in
local macro "spill" : tactic =>
  `(tactic|
    (simp only [zeroAdd, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg,
       BitVec.reduceAdd]
     refine ⟨Spend.xSlot write (by decide), ?_⟩))

/-- With a fetcher and an index in range the function asks for the table. -/
theorem asks
    (mapped : Mapped btcdAMD64FetchInputPrevOutBase btcdAMD64FetchInputPrevOut m)
    (ex : UserSpan p.executable btcdAMD64FetchInputPrevOutBase btcdAMD64FetchInputPrevOut.size)
    (safe : DisjointRead sp 160 btcdAMD64FetchInputPrevOutBase btcdAMD64FetchInputPrevOut.size)
    (write : UserSpan p.writable sp 160)
    (stack : r 4 = sp + 120) (guard : UserSpan p.readable (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < (sp + 120).toNat)
    (some : r 1 ≠ 0) (source : UserSpan p.readable (r 0 + 16) 8)
    (away : DisjointRead sp 160 (r 0 + 16) 8) (count : readLE m (r 0 + 16) 8 = n)
    (low : 0 ≤ (r 3).toInt) (high : (r 3).toInt < n.toInt) :
    CheckedArrives p ⟨btcdAMD64FetchInputPrevOutBase, r, f, m, fs⟩ fun t =>
      t.pc = btcdAMD64MakeSliceBase ∧ t.regs 4 = sp ∧ t.regs 5 = sp + 112 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = btcdAMD64TxOutPointerTypeBase ∧ t.regs 3 = n ∧ t.regs 1 = n ∧
      readLE t.mem sp 8 = btcdAMD64FetchInputPrevOutBase + 125 ∧ Spilled m r sp n t.mem := by
  x86_block mapped
  simp only [zeroAdd, stack]
  refine ⟨guard, ?_⟩
  rw [ite_eq_right (Execute.above room)]
  x86_block mapped
  have base : r 4 - 8 = sp + 112 := by
    rw [stack]
    bv_decide
  simp only [base]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have start : Framed m m sp 160 := fun _ _ _ => rfl
  have one := start.write (off := 112) (v := r 5) (width := 8) (by decide)
  have code := one.mapped safe mapped
  x86_block code
  spill
  have two := one.write (off := 144) (v := r 1) (width := 8) (by decide)
  have code := two.mapped safe mapped
  x86_block code
  spill
  have three := two.write (off := 152) (v := r 7) (width := 8) (by decide)
  have code := three.mapped safe mapped
  x86_block code
  rw [ite_eq_right (by simpa using some)]
  x86_block code
  rw [ite_eq_right (by simpa using low)]
  x86_block code
  have total : readLE _ (r 0 + 16) 8 = n := (three _ _ away).trans count
  simp only [zeroAdd, total]
  refine ⟨source, ?_⟩
  rw [ite_eq_right (by simpa using high)]
  x86_block code
  spill
  have four := three.write (off := 128) (v := r 0) (width := 8) (by decide)
  have code := four.mapped safe mapped
  x86_block code
  spill
  have five := four.write (off := 136) (v := r 3) (width := 8) (by decide)
  have code := five.mapped safe mapped
  x86_block code
  spill
  have six := five.write (off := 96) (v := n) (width := 8) (by decide)
  have code := six.mapped safe mapped
  x86_block code
  spill
  have seven := six.write (off := 144) (v := r 1) (width := 8) (by decide)
  have code := seven.mapped safe mapped
  x86_block code
  spill
  have eight := seven.write (off := 152) (v := r 7) (width := 8) (by decide)
  have code := eight.mapped safe mapped
  x86_block code
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  have nine := eight.write (off := 0) (v := btcdAMD64FetchInputPrevOutBase + 125) (width := 8)
    (by decide)
  have zero : sp + 0#64 = sp := BitVec.add_zero _
  refine ⟨Spend.xSlot write (by decide), by dsimp only; decide, _, .refl, rfl, zero, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, ?_, nine, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only
    rw [zero]
    exact Scan.read_eight ..
  all_goals
    simp (disch := decide) only [BitVec.ofNat_eq_ofNat, DisjointRead.read_field, Scan.read_eight]

end BtcLean.Impl.ISA.X86.FetchPrevOut
