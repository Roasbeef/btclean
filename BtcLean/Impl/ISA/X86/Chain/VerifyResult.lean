import BtcLean.Impl.ISA.X86.Chain.VerifyPlace

/-!
  # The results of verifyReorganizationValidity on x86-64

  The function returns three slices in registers, and an error on the stack.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)

/-- The registers have the three slices. The words behind the return address have no error. -/
structure VerifyResult (J : VerifyPlace) (q : Nat → Word) (m : Memory) : Prop where
  /-- The array of the blocks to detach. -/
  one : q 0 = J.one
  /-- Their number. -/
  size : q 3 = BitVec.ofNat 64 J.vs.length
  /-- The room in this array. -/
  room : q 1 = BitVec.ofNat 64 J.vs.length
  /-- The array of the blocks to attach. -/
  three : q 7 = J.three
  /-- Their number. -/
  size₃ : q 6 = BitVec.ofNat 64 J.ws.length
  /-- The room in this array. -/
  room₃ : q 8 = BitVec.ofNat 64 J.ws.length
  /-- The array of the slices of spent coins. -/
  two : q 9 = J.two
  /-- Their number. -/
  size₂ : q 10 = BitVec.ofNat 64 J.vs.length
  /-- The room in this array. -/
  room₂ : q 11 = BitVec.ofNat 64 J.vs.length
  /-- There is no error. -/
  nil : readLE m (q 4) 8 = 0#64

end BtcLean.Impl.ISA.X86.Chain
