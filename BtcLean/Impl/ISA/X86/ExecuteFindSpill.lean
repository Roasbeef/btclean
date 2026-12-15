import BtcLean.Impl.ISA.X86.ExecuteFindStart

/-!
  # The two saved slices in x86-64 legacy deletion

  Checked claims:
  * The nonempty branch saves pointer, length and capacity for
    the script, and pointer and length for the pattern.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs main ptr len capacity : Word} {d : Nat}

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

/-- All five incoming argument words are saved above the caller link. -/
def findSpills (m : Memory) (sp : Word) (r : Nat → Word) : Memory :=
  let m := storeLE 8 m (sp + 144) (r 3)
  let m := storeLE 8 m (sp + 136) (r 0)
  let m := storeLE 8 m (sp + 168) (r 6)
  let m := storeLE 8 m (sp + 160) (r 7)
  storeLE 8 m (sp + 152) (r 1)

/-- The checked stores retain the script length in BX for allocation. -/
theorem findSpill (mapped : Mapped btcdAMD64FindAndDeleteBase btcdAMD64FindAndDelete m)
    (ex : UserSpan p.executable btcdAMD64FindAndDeleteBase btcdAMD64FindAndDelete.size)
    (write : UserSpan p.writable sp 176) (top : r 4 = sp + 8) :
    CheckedArrives p ⟨btcdAMD64FindAndDeleteBase + 39, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64FindAndDeleteBase + 79 ∧ t.mem = findSpills m sp r ∧
      t.regs = r ∧ t.fsBase = fs) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have m0 := mapped.afterStore 8 (r 3) (safe.storeField 144 8 (by decide))
  x86_block m0
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have m1 := m0.afterStore 8 (r 0) (safe.storeField 136 8 (by decide))
  x86_block m1
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have m2 := m1.afterStore 8 (r 6) (safe.storeField 168 8 (by decide))
  x86_block m2
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have m3 := m2.afterStore 8 (r 7) (safe.storeField 160 8 (by decide))
  x86_block m3
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  exact ⟨Spend.xSlot write (by decide), by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
