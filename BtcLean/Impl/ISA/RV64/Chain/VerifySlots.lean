import BtcLean.Impl.ISA.RV64.Chain.Go.Slice
import BtcLean.Impl.ISA.RV64.Chain.VerifyPlace

/-!
  # The local variables of btcd's verifyReorganizationValidity
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)

/-- These local variables do not change in the loops. The BlockChain is at `b`, and the view
of the coins at `p`. -/
structure VerifySlots (sp b p : Word) (J : VerifyPlace) (heap : Memory) : Prop where
  /-- The return address. -/
  back : readLE heap sp 8 = J.back
  /-- The BlockChain. -/
  chain : readLE heap (sp + 424#64) 8 = b
  /-- The list of the blocks to detach. -/
  down : readLE heap (sp + 432#64) 8 = J.down
  /-- The list of the blocks to attach. -/
  up : readLE heap (sp + 440#64) 8 = J.up
  /-- The view of the coins. -/
  view : readLE heap (sp + 160#64) 8 = p
  /-- The room in the third array. -/
  room : readLE heap (sp + 80#64) 8 = BitVec.ofNat 64 J.ws.length
  /-- The third array. -/
  three : readLE heap (sp + 328#64) 8 = J.three

end BtcLean.Impl.ISA.RV64.Chain
