import BtcLean.Impl.ISA.X86.ExecuteFindSpill

/-!
  # The x86-64 allocation call in findAndDelete

  Checked claims:
  * The checked call requests a fresh byte slice with initial length
    zero and capacity equal to the incoming script length.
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

/-- The five argument words retain the measured inputs. -/
def findSaved (m : Memory) (sp : Word) (r : Nat → Word) : Memory :=
  storeLE 8 (findSpills (findStartSaved m sp r) sp r) sp (btcdAMD64FindAndDeleteBase + 101)

/-- The checked saves and allocation link fit in the active frame. -/
theorem findSaved_frame : Framed m (findSaved m sp r) sp 176 := by
  have inner : Framed m (findSpills (findStartSaved m sp r) sp r) sp 176 := by
    unfold findSpills findStartSaved
    iterate 8 apply Framed.write (by decide)
    exact fun _ _ _ => rfl
  intro a k gap
  have outer := gap.storeField 0 8 (by decide)
  rw [show sp + BitVec.ofNat 64 0 = sp from BitVec.add_zero _] at outer
  exact (outer.read_store _ _).trans (inner _ _ gap)

/-- The actual CALL uses the linked byte descriptor and saves the
return address at the base of the frame. -/
theorem findReserve (mapped : Mapped btcdAMD64FindAndDeleteBase btcdAMD64FindAndDelete m)
    (ex : UserSpan p.executable btcdAMD64FindAndDeleteBase btcdAMD64FindAndDelete.size)
    (write : UserSpan p.writable sp 8) (top : r 4 = sp + 8) :
    CheckedArrives p ⟨btcdAMD64FindAndDeleteBase + 79, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64MakeSliceBase ∧ t.regs 4 = sp ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = btcdAMD64ByteTypeBase ∧ t.regs 3 = 0 ∧ t.regs 1 = r 3 ∧
      t.mem = storeLE 8 m sp (btcdAMD64FindAndDeleteBase + 101)) := by
  x86_block mapped
  simp only [top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg,
    BitVec.reduceAdd, BitVec.add_zero]
  exact ⟨write, by dsimp only; decide, _, .refl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
