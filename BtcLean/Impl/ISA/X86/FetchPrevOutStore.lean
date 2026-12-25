import BtcLean.Impl.ISA.X86.FetchPrevOutNone

/-!
  # The x86-64 output lookup after the fetcher

  When the fetcher returns, fetchInputPrevOut puts the answer in the table and
  returns the table.

  Checked claims:
  * The answer goes to the entry of the input, and nothing else changes.
  * The result is a slice with one entry for each input.
-/

namespace BtcLean.Impl.ISA.X86.FetchPrevOut

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

set_option maxRecDepth 32768

variable {p : Permissions} {r : Nat → Word} {f : Flags} {m : Memory} {sp fs : Word}

private theorem zeroAdd (a : Word) : 0 + a = a := BitVec.zero_add a

private theorem addZero (a : Word) : a + 0 = a := BitVec.add_zero a

/-- With the write barrier off, the function stores the answer and returns. -/
theorem stores {q idx n bp link : Word}
    (mapped : Mapped btcdAMD64FetchInputPrevOutBase btcdAMD64FetchInputPrevOut m)
    (ex : UserSpan p.executable btcdAMD64FetchInputPrevOutBase btcdAMD64FetchInputPrevOut.size)
    (read : UserSpan p.readable sp 160) (stack : r 4 = sp + 8)
    (table : readLE m (sp + 104) 8 = q) (index : readLE m (sp + 136) 8 = idx)
    (count : readLE m (sp + 96) 8 = n) (base : readLE m (sp + 112) 8 = bp)
    (back : readLE m (sp + 120) 8 = link) (canonical : link.toNat < 2 ^ 47)
    (flag : UserSpan p.readable btcdAMD64Barrier 4) (quiet : readLE m btcdAMD64Barrier 4 = 0)
    (entry : UserSpan p.writable (q + idx <<< 3) 8)
    (safe : DisjointRead (q + idx <<< 3) 8 btcdAMD64FetchInputPrevOutBase
      btcdAMD64FetchInputPrevOut.size)
    (apart : ∀ off : Word, 96 ≤ off.toNat → off.toNat + 8 ≤ 160 →
      DisjointRead (q + idx <<< 3) 8 (sp + off) 8) :
    RunToRet (some p) ⟨btcdAMD64FetchInputPrevOutBase + 250, r, f, m, fs⟩ (fun t =>
      t.pc = link ∧ t.regs 4 = sp + 128 ∧ t.regs 5 = bp ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 0 = q ∧ t.regs 3 = n ∧ t.regs 1 = n ∧
      t.mem = storeLE 8 m (q + idx <<< 3) (r 0)) := by
  have exec : Need (some p) (fun p => UserSpan p.executable btcdAMD64FetchInputPrevOutBase
      btcdAMD64FetchInputPrevOut.size) := Need.some.mpr ex
  simp only [BitVec.ofNat_eq_ofNat] at table index count base back
  x86_block mapped
  rw [show btcdAMD64FetchInputPrevOutBase + (250#64 + (7#64 + 8684271)) = btcdAMD64Barrier from rfl]
  rw [quiet, ite_eq_right (by decide)]
  refine ⟨flag, ?_⟩
  x86_block mapped
  simp only [zeroAdd, stack, BitVec.add_assoc, BitVec.reduceAdd]
  simp only [BitVec.ofNat_eq_ofNat, table, index]
  refine ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide), ?_⟩
  x86_block mapped
  simp only [zeroAdd, addZero]
  refine ⟨entry, ?_⟩
  have code : Mapped btcdAMD64FetchInputPrevOutBase btcdAMD64FetchInputPrevOut
      (storeLE 8 m (q + idx <<< 3) (r 0)) :=
    Framed.mapped (sp := q + idx <<< 3) (size := 8) (fun _ _ away => away.read_store _ _) safe
      mapped
  x86_block code
  simp only [zeroAdd, stack, BitVec.add_assoc, BitVec.reduceAdd]
  have keep {off : Word} (low : 96 ≤ off.toNat) (fits : off.toNat + 8 ≤ 160) (v : Word) :
      readLE (storeLE 8 m (q + idx <<< 3) v) (sp + off) 8 = readLE m (sp + off) 8 :=
    (apart off low fits).read_store _ _
  rw [keep (by decide) (by decide), keep (by decide) (by decide), keep (by decide) (by decide),
    count, base, back]
  exact ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide), Spend.xSlot read (by decide),
    canonical, rfl, by simp⟩

end BtcLean.Impl.ISA.X86.FetchPrevOut
