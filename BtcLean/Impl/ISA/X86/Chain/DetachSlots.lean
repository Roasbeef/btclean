import BtcLean.Impl.ISA.X86.Chain.VerifyPlace
import BtcLean.Impl.ISA.RV64.Chain.Go.Slice

/-!
  # The slices of the blocks to detach on x86-64

  The first loop of verifyReorganizationValidity appends to two slices.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)

/-- Both slices have `k` elements. -/
structure DetachSlots (sp : Word) (J : VerifyPlace) (k : Nat) (heap : Memory) : Prop where
  /-- The room for blocks. -/
  room : readLE heap (sp + 128#64) 8 = BitVec.ofNat 64 J.vs.length
  /-- The number of blocks. -/
  size : readLE heap (sp + 120#64) 8 = BitVec.ofNat 64 k
  /-- The array of blocks. -/
  one : readLE heap (sp + 200#64) 8 = J.one
  /-- The room for slices of coins. -/
  room' : readLE heap (sp + 112#64) 8 = BitVec.ofNat 64 J.vs.length
  /-- The number of these slices. -/
  size' : readLE heap (sp + 104#64) 8 = BitVec.ofNat 64 k
  /-- The array of these slices. -/
  two : readLE heap (sp + 192#64) 8 = J.two

end BtcLean.Impl.ISA.X86.Chain
