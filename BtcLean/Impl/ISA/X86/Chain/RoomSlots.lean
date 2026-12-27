import BtcLean.Impl.ISA.RV64.Chain.Go.Slice
import BtcLean.Impl.ISA.X86.Chain.VerifyPlace

/-!
  # The new arrays of verifyReorganizationValidity on the stack on x86-64
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)

/-- The function has allocated its three arrays. -/
structure RoomSlots (sp : Word) (J : VerifyPlace) (m : Memory) : Prop where
  /-- The room for blocks to detach. -/
  room : readLE m (sp + 88#64) 8 = BitVec.ofNat 64 J.vs.length
  /-- The room for slices of coins. -/
  room' : readLE m (sp + 80#64) 8 = BitVec.ofNat 64 J.vs.length
  /-- The room for blocks to attach. -/
  room₃ : readLE m (sp + 72#64) 8 = BitVec.ofNat 64 J.ws.length
  /-- The array of blocks to detach. -/
  one : readLE m (sp + 328#64) 8 = J.one
  /-- The array of slices of coins. -/
  two : readLE m (sp + 320#64) 8 = J.two
  /-- The array of blocks to attach. -/
  three : readLE m (sp + 312#64) 8 = J.three

end BtcLean.Impl.ISA.X86.Chain
