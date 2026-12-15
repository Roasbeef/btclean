import BtcLean.Impl.ISA.X86.ExecuteFindTail

/-!
  # The final x86-64 deletion result stores

  Checked claims:
  * The linked caller records all three result words and the +703 link.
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
the caller pushes the actual +703 return link. -/
def findFinal (m : Memory) (sp ptr : Word) (n : Nat) : Memory :=
  let m := storeLE 8 m (sp + 112) ptr
  let m := storeLE 8 m (sp + 96) 25
  let m := storeLE 8 m (sp + 88) (word n)
  storeLE 8 m sp (btcdAMD64FindAndDeleteBase + 703)

/-- The terminal move receives the first free byte of the
result, saving the three header fields and the return link. -/
theorem findPublish (mapped : Mapped btcdAMD64FindAndDeleteBase btcdAMD64FindAndDelete m)
    (ex : UserSpan p.executable btcdAMD64FindAndDeleteBase btcdAMD64FindAndDelete.size)
    (write : UserSpan p.writable sp 120) (top : r 4 = sp + 8) (size : r 1 = 25)
    (base : r 0 = ptr) (length : r 2 = word n) (total : r 3 = word n) :
    CheckedArrives p ⟨btcdAMD64FindAndDeleteBase + 674, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64MemmoveBase ∧ t.mem = findFinal m sp ptr n ∧
      t.regs 4 = sp ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.fsBase = fs ∧
      t.regs 0 = ptr + word n ∧ t.regs 3 = r 8 ∧ t.regs 1 = r 7) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd, base]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have m1 := mapped.afterStore 8 ptr (safe.storeField 112 8 (by decide))
  x86_block m1
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd, size]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have m2 := m1.afterStore 8 25 (safe.storeField 96 8 (by decide))
  x86_block m2
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd, total]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have m3 := m2.afterStore 8 (word n) (safe.storeField 88 8 (by decide))
  x86_block m3
  simp only [top, BitVec.add_sub_cancel, base, length]
  exact ⟨by simpa using write.field 0 8 (by decide), by dsimp only; decide, _, .refl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
