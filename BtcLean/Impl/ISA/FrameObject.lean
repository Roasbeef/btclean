import BtcLean.Impl.ISA.GoOwned

/-!
  # An object in the frame of a Go routine

  The compiler can keep an object in the frame of a routine. The routine passes
  its address to a callee, which uses only the lower part of the frame.

  Checked claims:
  * A range of the frame belongs to the callee as an object.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- A range of the frame of a routine is an object for a part of the frame that
ends before it. -/
theorem GoFrame.object {p : Permissions} {H : GoHeap} {sp g : Word} {depth top cut off n : Nat}
    {I : Word → Prop} {start m : Memory} (f : GoFrame p H ⟨sp, depth, top⟩ g I start m)
    (away : cut ≤ off) (fits : off + n ≤ top) :
    GoOwned p H ⟨sp, depth, cut⟩ I (sp + word off) n m := by
  have low := f.held.deep
  have high := (f.held.base f.held.write).1
  dsimp only at low high
  have slot := f.slot fits
  refine ⟨f.held.high f.held.read fits, f.held.high f.held.write fits, slot,
    ⟨slot.1, fun i hi => ?_⟩, f.spare fits⟩
  unfold StackArea.Off
  dsimp only
  rw [BitVec.toNat_sub, StackArea.below_nat (by omega), BitVec.toNat_add, BitVec.toNat_add, word,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

end BtcLean.Impl.ISA
