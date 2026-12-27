import BtcLean.Impl.ISA.RV64.Chain.Go.Slice
import BtcLean.Impl.ISA.X86.Chain.VerifyPlace

/-!
  # The local variables of btcd's verifyReorganizationValidity on x86-64
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)

/-- These local variables do not change in the loops. The BlockChain is at `b`, and the view
of the coins at `p`. -/
structure VerifySlots (sp b p : Word) (J : VerifyPlace) (heap : Memory) : Prop where
  /-- The return address. -/
  back : readLE heap (sp + 408#64) 8 = J.back
  /-- The saved RBP. -/
  base : readLE heap (sp + 400#64) 8 = J.base
  /-- The BlockChain. -/
  chain : readLE heap (sp + 432#64) 8 = b
  /-- The list of the blocks to detach. -/
  down : readLE heap (sp + 440#64) 8 = J.down
  /-- The list of the blocks to attach. -/
  up : readLE heap (sp + 448#64) 8 = J.up
  /-- The view of the coins. -/
  view : readLE heap (sp + 152#64) 8 = p
  /-- The room in the third array. -/
  room : readLE heap (sp + 72#64) 8 = BitVec.ofNat 64 J.ws.length
  /-- The third array. -/
  three : readLE heap (sp + 312#64) 8 = J.three

end BtcLean.Impl.ISA.X86.Chain
