import BtcLean.Impl.ISA.X86.ExecuteFindRoom

/-!
  # The x86-64 copy of a retained interval

  Checked claims:
  * Three stores record the new slice header before the
    linked memmove call with the measured cursor difference.
  * After the runtime response the saved arguments and flag
    reach the next length test.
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

variable {idx n : Nat} {flag : Word}

variable {cut len : Nat}

/-- The checked stores save capacity, pointer and length before
the caller pushes the actual +315 return link. -/
def findAppend (m : Memory) (sp ptr : Word) (n : Nat) : Memory :=
  let m := storeLE 8 m (sp + 64) 25
  let m := storeLE 8 m (sp + 104) ptr
  let m := storeLE 8 m (sp + 56) (word n)
  storeLE 8 m sp (btcdAMD64FindAndDeleteBase + 315)

/-- The real CALL passes the interval to the first free byte of
the result, saving the three header fields and the return link. -/
theorem findEmit (mapped : Mapped btcdAMD64FindAndDeleteBase btcdAMD64FindAndDelete m)
    (ex : UserSpan p.executable btcdAMD64FindAndDeleteBase btcdAMD64FindAndDelete.size)
    (write : UserSpan p.writable sp 120) (top : r 4 = sp + 8) (size : r 3 = 25)
    (base : r 0 = ptr) (length : r 6 = word len) (total : r 10 = word n) :
    CheckedArrives p ⟨btcdAMD64FindAndDeleteBase + 286, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64MemmoveBase ∧ t.mem = findAppend m sp ptr n ∧
      t.regs 4 = sp ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.fsBase = fs ∧
      t.regs 0 = ptr + word len ∧ t.regs 3 = r 2 ∧ t.regs 1 = r 9) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd, size]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have m1 := mapped.afterStore 8 25 (safe.storeField 64 8 (by decide))
  x86_block m1
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd, base]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have m2 := m1.afterStore 8 ptr (safe.storeField 104 8 (by decide))
  x86_block m2
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd, total]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have m3 := m2.afterStore 8 (word n) (safe.storeField 56 8 (by decide))
  x86_block m3
  simp only [top, BitVec.add_sub_cancel, base, length]
  exact ⟨by simpa using write.field 0 8 (by decide), by dsimp only; decide, _, .refl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The resumed caller restores the comparison operands, cursor
and change flag before jumping to the length guard. -/
theorem findEmitted (mapped : Mapped btcdAMD64FindAndDeleteBase btcdAMD64FindAndDelete m)
    (ex : UserSpan p.executable btcdAMD64FindAndDeleteBase btcdAMD64FindAndDelete.size)
    (read : UserSpan p.readable sp 176) (top : r 4 = sp + 8)
    (width : readLE m (sp + 168#64) 8 = word n)
    (size : readLE m (sp + 144#64) 8 = 25)
    (pos : readLE m (sp + 80#64) 8 = word idx)
    (bit : readLE m (sp + 55#64) 1 = flag) :
    CheckedArrives p ⟨btcdAMD64FindAndDeleteBase + 315, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64FindAndDeleteBase + 356 ∧ t.mem = m ∧
      t.regs 4 = sp + 8 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.fsBase = fs ∧
      t.regs 2 = word n ∧ t.regs 6 = 25 ∧ t.regs 7 = word idx ∧ t.regs 8 = flag) := by
  x86_block mapped
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd, width, size, pos, bit]
  iterate 4 refine ⟨Spend.xSlot read (by decide), ?_⟩
  exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, top, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
