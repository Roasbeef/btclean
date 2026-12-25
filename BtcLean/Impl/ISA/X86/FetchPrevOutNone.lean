import BtcLean.Impl.ISA.ProgramImages
import BtcLean.Impl.ISA.X86.BuildWitnessCall

/-!
  # The x86-64 output lookup without a fetcher

  NewEngine calls fetchInputPrevOut for a witness program when the caller
  supplied a hash cache. With a nil fetcher the function has nothing to ask.

  Checked claims:
  * It returns the nil slice and restores the caller's frame.
  * It writes the saved base pointer and two argument slots, and nothing else.
-/

namespace BtcLean.Impl.ISA.X86.FetchPrevOut

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {r : Nat → Word} {f : Flags} {m : Memory} {sp ra fs : Word}

private theorem zeroAdd (a : Word) : 0 + a = a := BitVec.zero_add a

/-- The memory after the lookup. The address `sp` is one word below the return
link. -/
def spilled (m : Memory) (sp bp itab obj : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 m (sp + 0) bp) (sp + 32) itab) (sp + 40) obj

/-- The lookup writes only between the saved base pointer and its last argument
slot. -/
theorem spilled_framed (m : Memory) (sp bp itab obj : Word) :
    Framed m (spilled m sp bp itab obj) sp 48 := by
  unfold spilled
  iterate 3
    apply Framed.write
    · decide
  exact fun _ _ _ => rfl

/-- With a nil fetcher the lookup returns the nil slice. -/
theorem returns_none
    (mapped : Mapped btcdAMD64FetchInputPrevOutBase btcdAMD64FetchInputPrevOut m)
    (ex : UserSpan p.executable btcdAMD64FetchInputPrevOutBase btcdAMD64FetchInputPrevOut.size)
    (safe : DisjointRead sp 48 btcdAMD64FetchInputPrevOutBase btcdAMD64FetchInputPrevOut.size)
    (read : UserSpan p.readable sp 48) (write : UserSpan p.writable sp 48)
    (stack : r 4 = sp + 8) (guard : UserSpan p.readable (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < (sp + 8).toNat)
    (link : readLE m (sp + 8) 8 = ra) (canonical : ra.toNat < 2 ^ 47) (nil : r 1 = 0) :
    RunToRet (some p) ⟨btcdAMD64FetchInputPrevOutBase, r, f, m, fs⟩ (fun t =>
      t.pc = ra ∧ t.regs 4 = sp + 16 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 0 = 0 ∧ t.regs 3 = 0 ∧ t.regs 1 = 0 ∧
      t.mem = spilled m sp (r 5) 0 (r 7)) := by
  have exec : Need (some p) (fun p => UserSpan p.executable btcdAMD64FetchInputPrevOutBase
      btcdAMD64FetchInputPrevOut.size) := Need.some.mpr ex
  have start : Framed m m sp 48 := fun _ _ _ => rfl
  x86_block mapped
  simp only [zeroAdd, stack]
  refine ⟨guard, ?_⟩
  rw [ite_eq_right (Execute.above room)]
  x86_block mapped
  have low : r 4 - 8 = sp + 0 := by
    rw [stack]; exact (BitVec.add_sub_cancel _ _).trans (BitVec.add_zero _).symm
  simp only [low]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have one := start.write (off := 0) (v := r 5) (width := 8) (by decide)
  have code := one.mapped safe mapped
  x86_block code
  simp only [zeroAdd, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  rw [nil]
  have two := one.write (off := 32) (v := 0) (width := 8) (by decide)
  have code := two.mapped safe mapped
  x86_block code
  simp only [zeroAdd, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have three := two.write (off := 40) (v := r 7) (width := 8) (by decide)
  have code := three.mapped safe mapped
  x86_block code
  rw [ite_eq_left (by rw [nil]; decide)]
  x86_block code
  simp only [BitVec.reduceAdd]
  simp (disch := decide) only [BitVec.ofNat_eq_ofNat, DisjointRead.read_field, Scan.read_eight]
  exact ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide), by
    exact (congrArg BitVec.toNat link).trans_lt canonical, link, trivial, trivial, rfl⟩

end BtcLean.Impl.ISA.X86.FetchPrevOut
