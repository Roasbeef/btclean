import BtcLean.Impl.ISA.LegacyImages
import BtcLean.Impl.ISA.ProgramImages
import BtcLean.Impl.ISA.RV64.BuildWitnessEntry

/-!
  # The RV64 output lookup up to its allocation

  With a fetcher, fetchInputPrevOut makes a table with one pointer for each
  input of the transaction.

  Checked claims:
  * For an index in range the function asks for a table of that length.
  * It writes only to its frame, which then holds its arguments.
-/

namespace BtcLean.Impl.ISA.RV64.FetchPrevOut

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {r : Nat → Word} {m heap : Memory} {sp : Word}

/-- The frame during the allocation. The function was called with the registers
`r`, and the transaction has `n` inputs. -/
structure Spilled (m : Memory) (r : Nat → Word) (sp n : Word) (heap : Memory) : Prop where
  /-- Nothing else changed. -/
  frame : Framed m heap sp 168
  /-- The return link. -/
  link : readLE heap sp 8 = r 1
  /-- The return link of the caller. -/
  outer : readLE heap (sp + 128) 8 = readLE m (sp + 128) 8
  /-- The number of inputs. -/
  count : readLE heap (sp + 96) 8 = n
  /-- The transaction. -/
  tx : readLE heap (sp + 136) 8 = r 10
  /-- The index of the input. -/
  index : readLE heap (sp + 144) 8 = r 11
  /-- The method table of the fetcher. -/
  itab : readLE heap (sp + 152) 8 = r 12
  /-- The fetcher. -/
  data : readLE heap (sp + 160) 8 = r 13

private theorem go {addr : Word} {post : State → Prop}
    (mapped : Mapped btcdRV64FetchInputPrevOutBase btcdRV64FetchInputPrevOut m)
    (safe : DisjointRead sp 168 btcdRV64FetchInputPrevOutBase btcdRV64FetchInputPrevOut.size)
    (frame : Framed m heap sp 168)
    (run : Mapped btcdRV64FetchInputPrevOutBase btcdRV64FetchInputPrevOut heap →
      Framed m heap sp 168 → CheckedArrives p ⟨addr, r, heap⟩ post) :
    CheckedArrives p ⟨addr, r, heap⟩ post :=
  run (frame.mapped safe mapped) frame

set_option hygiene false in
local macro "store_next " mapped:ident safe:ident write:ident aligned:ident : tactic =>
  `(tactic|
    (simp only [store64]
     refine ⟨Spend.rvSlot $write $aligned (by decide) (by decide) (by decide), ?_⟩
     apply go $mapped $safe
     · exact Framed.write (by decide) (by assumption)
     intro live written
     rv_block live))

/-- With a fetcher and an index in range the function asks for the table. -/
theorem asks {n : Word}
    (mapped : Mapped btcdRV64FetchInputPrevOutBase btcdRV64FetchInputPrevOut m)
    (ex : TextAccess p btcdRV64FetchInputPrevOutBase btcdRV64FetchInputPrevOut.size)
    (safe : DisjointRead sp 168 btcdRV64FetchInputPrevOutBase btcdRV64FetchInputPrevOut.size)
    (write : Span p.writable sp 168) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp + 128) (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (r 2).toNat)
    (some : r 12 ≠ 0) (source : DataAccess p.readable (r 10 + 16) 8)
    (away : DisjointRead sp 168 (r 10 + 16) 8) (count : readLE m (r 10 + 16) 8 = n)
    (low : 0 ≤ (r 11).toInt) (high : (r 11).toInt < n.toInt) :
    CheckedArrives p ⟨btcdRV64FetchInputPrevOutBase, r, m⟩ (fun t =>
      t.pc = btcdRV64MakeSliceTrampolineBase ∧ t.regs 1 = btcdRV64FetchInputPrevOutBase + 86 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = btcdRV64TxOutPointerTypeBase ∧
      t.regs 11 = n ∧ t.regs 12 = n ∧ Spilled m r sp n t.mem) := by
  have start : Framed m m sp 168 := fun _ _ _ => rfl
  have base : r 2 + -128 = sp := by rw [stack, BitVec.add_assoc]; exact BitVec.add_zero _
  have zero : sp = sp + 0 := (BitVec.add_zero _).symm
  have lined : DataAccess p.writable sp 8 := ⟨aligned, by simpa using write.field 0 8 (by decide)⟩
  rv_block mapped
  refine ⟨guard, ?_⟩
  rw [ite_eq_left (decide_eq_true room)]
  rv_block mapped
  simp only [base, store64]
  refine ⟨lined, ?_⟩
  have one : Framed m (storeLE 8 m sp (r 1)) sp 168 := by
    simpa using start.write (off := 0) (v := r 1) (width := 8) (by decide)
  have code := one.mapped safe mapped
  rv_block code
  simp only [base, store64]
  refine ⟨lined, ?_⟩
  have two : Framed m (storeLE 8 (storeLE 8 m sp (r 1)) sp (r 1)) sp 168 := by
    simpa using one.write (off := 0) (v := r 1) (width := 8) (by decide)
  have code := two.mapped safe mapped
  rv_block code
  store_next mapped safe write aligned
  store_next mapped safe write aligned
  rw [ite_eq_right (by simpa using some)]
  rv_block live
  rw [ite_eq_right (by simpa using low)]
  rv_block live
  have total : readLE _ (r 10 + 16) 8 = n := (written _ _ away).trans count
  rw [total, ite_eq_right (by simpa using high)]
  refine ⟨source, ?_⟩
  rv_block live
  iterate 5 store_next mapped safe write aligned
  refine ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, written, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (congrArg (readLE _ · 8) zero).trans ?_
    simp (disch := decide) only [DisjointRead.read_field]
    rw [← zero, Scan.read_eight]
  · have past (m : Memory) (v : Word) :
        readLE (storeLE 8 m sp v) (sp + 128) 8 = readLE m (sp + 128) 8 := by
      simpa using DisjointRead.read_field m sp 0 128 v 8 8 (by decide)
    simp (disch := decide) only [DisjointRead.read_field, past]
  all_goals simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight]

end BtcLean.Impl.ISA.RV64.FetchPrevOut
