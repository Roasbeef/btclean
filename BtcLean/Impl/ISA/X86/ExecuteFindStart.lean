import BtcLean.Impl.ISA.X86.ExecutePatternFind

/-!
  # Entering the x86-64 legacy deletion routine

  Checked claims:
  * The checked guard and nonempty-pattern test preserve the
    two pointers, three measured words and outer return link.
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

/-- The prologue saves BP and both pointers around the caller link. -/
def findStartSaved (m : Memory) (sp : Word) (r : Nat → Word) : Memory :=
  let m := storeLE 8 m (sp + 120) (r 5)
  let m := storeLE 8 m (sp + 136) (r 0)
  storeLE 8 m (sp + 160) (r 7)

/-- A positive pattern length selects the allocation path. -/
theorem findStart (mapped : Mapped btcdAMD64FindAndDeleteBase btcdAMD64FindAndDelete m)
    (ex : UserSpan p.executable btcdAMD64FindAndDeleteBase btcdAMD64FindAndDelete.size)
    (write : UserSpan p.writable sp 176) (guard : UserSpan p.readable (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < (sp + 128).toNat)
    (top : r 4 = sp + 128) (positive : r 6 ≠ 0) :
    CheckedArrives p ⟨btcdAMD64FindAndDeleteBase, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64FindAndDeleteBase + 39 ∧ t.mem = findStartSaved m sp r ∧
      t.regs 4 = sp + 8 ∧ t.regs 5 = sp + 120 ∧ t.regs 14 = r 14 ∧
      t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = r 0 ∧ t.regs 1 = r 1 ∧ t.regs 3 = r 3 ∧
      t.regs 6 = r 6 ∧ t.regs 7 = r 7) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [zeroAdd, top]
  refine ⟨guard, ?_⟩
  erw [ite_eq_right (above room)]
  x86_block mapped
  simp only [top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have m0 := mapped.afterStore 8 (r 5) (safe.storeField 120 8 (by decide))
  x86_block m0
  simp only [zeroAdd, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have m1 := m0.afterStore 8 (r 0) (safe.storeField 136 8 (by decide))
  x86_block m1
  simp only [zeroAdd, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have m2 := m1.afterStore 8 (r 7) (safe.storeField 160 8 (by decide))
  x86_block m2
  rw [ite_eq_right (by simpa using positive)]
  exact ⟨by dsimp only; decide, _, .refl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
