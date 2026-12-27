import BtcLean.Impl.ISA.RV64.Chain.Go.Slice
import BtcLean.Impl.ISA.X86.Chain.VerifyPlace

/-!
  # The slice of the blocks to attach on x86-64

  The second loop of verifyReorganizationValidity appends to one slice.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)

/-- The slice has `k` elements. -/
structure AttachSlots (sp : Word) (J : VerifyPlace) (k : Nat) (heap : Memory) : Prop where
  /-- The room for blocks. -/
  room : readLE heap (sp + 144#64) 8 = BitVec.ofNat 64 J.ws.length
  /-- The number of blocks. -/
  size : readLE heap (sp + 136#64) 8 = BitVec.ofNat 64 k
  /-- The array of blocks. -/
  three : readLE heap (sp + 216#64) 8 = J.three

end BtcLean.Impl.ISA.X86.Chain
