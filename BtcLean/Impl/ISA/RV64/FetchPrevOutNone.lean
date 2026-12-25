import BtcLean.Impl.ISA.ProgramImages
import BtcLean.Impl.ISA.RV64.BuildWitnessEntry

/-!
  # The RV64 output lookup without a fetcher

  NewEngine calls fetchInputPrevOut for a witness program when the caller
  supplied a hash cache. With a nil fetcher the function has nothing to ask.

  Checked claims:
  * It returns the nil slice and restores the caller's link.
  * It writes its link and two argument slots, and nothing else.
-/

namespace BtcLean.Impl.ISA.RV64.FetchPrevOut

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {r : Nat → Word} {m : Memory} {sp : Word}

/-- The memory after the lookup, from the stack pointer of the function. -/
def spilled (m : Memory) (sp link itab obj : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m sp link) sp link) (sp + 152) itab) (sp + 160) obj

/-- The lookup writes only between its link and its last argument slot. -/
theorem spilled_framed (m : Memory) (sp link itab obj : Word) :
    Framed m (spilled m sp link itab obj) sp 168 := by
  have start : Framed m m sp 168 := fun _ _ _ => rfl
  have one := start.write (off := 0) (v := link) (width := 8) (by decide)
  have two := one.write (off := 0) (v := link) (width := 8) (by decide)
  have all := (two.write (off := 152) (v := itab) (width := 8) (by decide)).write
    (off := 160) (v := obj) (width := 8) (by decide)
  simpa [spilled] using all

/-- With a nil fetcher the lookup returns the nil slice. -/
theorem returns_none
    (mapped : Mapped btcdRV64FetchInputPrevOutBase btcdRV64FetchInputPrevOut m)
    (ex : TextAccess p btcdRV64FetchInputPrevOutBase btcdRV64FetchInputPrevOut.size)
    (safe : DisjointRead sp 168 btcdRV64FetchInputPrevOutBase btcdRV64FetchInputPrevOut.size)
    (read : Span p.readable sp 168) (write : Span p.writable sp 168) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp + 128) (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (r 2).toNat)
    (nil : r 12 = 0) (even : r 1 &&& ~~~1 = r 1) :
    RunToRet (some p) ⟨btcdRV64FetchInputPrevOutBase, r, m⟩ (fun t =>
      t.pc = r 1 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 10 = 0 ∧ t.regs 11 = 0 ∧ t.regs 12 = 0 ∧ t.mem = spilled m sp (r 1) 0 (r 13)) := by
  have ex₁ : Need (some p) (fun p => TextAccess p btcdRV64FetchInputPrevOutBase
      btcdRV64FetchInputPrevOut.size) := Need.some.mpr ex
  have start : Framed m m sp 168 := fun _ _ _ => rfl
  rv_block mapped
  refine ⟨guard, ?_⟩
  rw [ite_eq_left (decide_eq_true room)]
  rv_block mapped
  have base : r 2 + -128 = sp := by rw [stack, BitVec.add_assoc]; exact BitVec.add_zero _
  have low {allow : Word → Prop} (span : Span allow sp 168) : DataAccess allow sp 8 :=
    ⟨aligned, by simpa using span.field 0 8 (by decide)⟩
  rw [base, store64]
  refine ⟨low write, ?_⟩
  have one : Framed m (storeLE 8 m sp (r 1)) sp 168 := by
    simpa using start.write (off := 0) (v := r 1) (width := 8) (by decide)
  have code := one.mapped safe mapped
  rv_block code
  simp only [base, store64]
  refine ⟨low write, ?_⟩
  have two : Framed m (storeLE 8 (storeLE 8 m sp (r 1)) sp (r 1)) sp 168 := by
    simpa using one.write (off := 0) (v := r 1) (width := 8) (by decide)
  have code := two.mapped safe mapped
  rv_block code
  simp only [nil, store64]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have three := two.write (off := 152) (v := 0) (width := 8) (by decide)
  have code := three.mapped safe mapped
  rv_block code
  simp only [store64]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have all : Framed m (spilled m sp (r 1) 0 (r 13)) sp 168 := spilled_framed _ _ _ _ _
  change RunToRet _ ⟨_, _, spilled m sp (r 1) 0 (r 13)⟩ _
  have code := all.mapped safe mapped
  rv_block code
  rw [nil, ite_eq_left (by decide)]
  rv_block code
  have link : readLE (spilled m sp (r 1) 0 (r 13)) sp 8 = r 1 := by
    rw [spilled, show sp = sp + 0 from (BitVec.add_zero _).symm]
    simp (disch := decide) only [BitVec.add_assoc, DisjointRead.read_field,
      Scan.read_eight]
  rw [link]
  exact ⟨low read, even, stack.symm, trivial⟩

end BtcLean.Impl.ISA.RV64.FetchPrevOut
