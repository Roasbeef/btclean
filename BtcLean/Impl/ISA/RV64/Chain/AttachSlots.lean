import BtcLean.Impl.ISA.RV64.Chain.VerifyPlace
import BtcLean.Impl.ISA.RV64.Chain.Go.Slice

/-!
  # The slice of the blocks to attach

  The second loop of verifyReorganizationValidity appends to one slice.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)

/-- The slice has `k` elements. -/
structure AttachSlots (sp : Word) (J : VerifyPlace) (k : Nat) (heap : Memory) : Prop where
  /-- The room for blocks. -/
  room : readLE heap (sp + 152#64) 8 = BitVec.ofNat 64 J.ws.length
  /-- The number of blocks. -/
  size : readLE heap (sp + 144#64) 8 = BitVec.ofNat 64 k
  /-- The array of blocks. -/
  three : readLE heap (sp + 224#64) 8 = J.three

end BtcLean.Impl.ISA.RV64.Chain
