import BtcLean.Impl.ISA.RV64.Chain.VerifyPlace

/-!
  # The results of verifyReorganizationValidity

  The function returns three slices and an error.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)

/-- The registers have the three slices, and no error. -/
structure VerifyResult (J : VerifyPlace) (q : Nat → Word) : Prop where
  /-- The array of the blocks to detach. -/
  one : q 10 = J.one
  /-- Their number. -/
  size : q 11 = BitVec.ofNat 64 J.vs.length
  /-- The room in this array. -/
  room : q 12 = BitVec.ofNat 64 J.vs.length
  /-- The array of the blocks to attach. -/
  three : q 13 = J.three
  /-- Their number. -/
  size₃ : q 14 = BitVec.ofNat 64 J.ws.length
  /-- The room in this array. -/
  room₃ : q 15 = BitVec.ofNat 64 J.ws.length
  /-- The array of the slices of spent coins. -/
  two : q 16 = J.two
  /-- Their number. -/
  size₂ : q 17 = BitVec.ofNat 64 J.vs.length
  /-- The room in this array. -/
  room₂ : q 8 = BitVec.ofNat 64 J.vs.length
  /-- There is no error. -/
  nil : q 9 = 0#64

end BtcLean.Impl.ISA.RV64.Chain
