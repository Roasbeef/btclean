import BtcLean.Impl.ISA.RV64.FetchPrevOutNone

/-!
  # The RV64 output lookup after the fetcher

  When the fetcher returns, fetchInputPrevOut puts the answer in the table and
  returns the table.

  Checked claims:
  * The answer goes to the entry of the input, and nothing else changes.
  * The result is a slice with one entry for each input.
-/

namespace BtcLean.Impl.ISA.RV64.FetchPrevOut

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {r : Nat → Word} {m : Memory} {sp : Word}

/-- With the write barrier off, the function stores the answer and returns. -/
theorem stores {q off n link : Word}
    (mapped : Mapped btcdRV64FetchInputPrevOutBase btcdRV64FetchInputPrevOut m)
    (ex : TextAccess p btcdRV64FetchInputPrevOutBase btcdRV64FetchInputPrevOut.size)
    (read : Span p.readable sp 168) (aligned : sp.toNat % 8 = 0) (stack : r 2 = sp)
    (table : readLE m (sp + 120) 8 = q) (offset : readLE m (sp + 112) 8 = off)
    (count : readLE m (sp + 96) 8 = n) (back : readLE m sp 8 = link)
    (even : link &&& ~~~1 = link)
    (flag : DataAccess p.readable btcdRV64Barrier 4) (quiet : readLE m btcdRV64Barrier 4 = 0)
    (entry : DataAccess p.writable (q + off) 8)
    (safe : DisjointRead (q + off) 8 btcdRV64FetchInputPrevOutBase btcdRV64FetchInputPrevOut.size)
    (apart : DisjointRead (q + off) 8 sp 8 ∧ DisjointRead (q + off) 8 (sp + 96) 8) :
    RunToRet (some p) ⟨btcdRV64FetchInputPrevOutBase + 286, r, m⟩ (fun t =>
      t.pc = link ∧ t.regs 2 = sp + 128 ∧ t.regs 27 = r 27 ∧ t.regs 10 = q ∧ t.regs 11 = n ∧
      t.regs 12 = n ∧ t.mem = storeLE 8 m (q + off) (r 10)) := by
  have ex₁ : Need (some p) (fun p => TextAccess p btcdRV64FetchInputPrevOutBase
      btcdRV64FetchInputPrevOut.size) := Need.some.mpr ex
  have get {off : Word} (fits : off.toNat + 8 ≤ 168) (even : off.toNat % 8 = 0) :
      DataAccess p.readable (sp + off) 8 := Spend.rvSlot read aligned fits (by decide) even
  rv_block mapped
  have place : btcdRV64FetchInputPrevOutBase + (286#64 + (8257536 + -254)) = btcdRV64Barrier := rfl
  rw [place, stack, table, offset, quiet, ite_eq_left (by decide)]
  refine ⟨flag, get (by decide) (by decide), get (by decide) (by decide), ?_⟩
  rv_block mapped
  rw [BitVec.add_comm off q, store64]
  refine ⟨entry, ?_⟩
  have code : Mapped btcdRV64FetchInputPrevOutBase btcdRV64FetchInputPrevOut
      (storeLE 8 m (q + off) (r 10)) := 
    Framed.mapped (sp := q + off) (size := 8) (fun _ _ away => away.read_store _ _) safe mapped
  rv_block code
  rw [stack, apart.2.read_store, apart.1.read_store, count, back]
  exact ⟨get (by decide) (by decide), ⟨aligned, by simpa using read.field 0 8 (by decide)⟩, even,
    rfl, trivial, trivial, rfl, rfl, trivial⟩

end BtcLean.Impl.ISA.RV64.FetchPrevOut
