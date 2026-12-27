import BtcLean.Impl.ISA.RV64.Chain.Go.SwitchLists
import BtcLean.Impl.ISA.RV64.Chain.VerifyPlace

/-!
  # The registers at the head of the second loop

  The second loop of verifyReorganizationValidity checks the blocks to attach.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open Go

/-- The loop has handled `k` blocks to attach. -/
structure AttachHead (J : VerifyPlace) (k : Nat) (q : Nat → Word) : Prop where
  /-- The next element of the list. -/
  next : q 5 = cursor J.ls k
  /-- The room for blocks to detach. -/
  room : q 6 = BitVec.ofNat 64 J.vs.length
  /-- The room for slices of coins. -/
  room' : q 7 = BitVec.ofNat 64 J.vs.length
  /-- The array of blocks to detach. -/
  one : q 8 = J.one
  /-- The array of these slices. -/
  two : q 9 = J.two
  /-- The number of blocks to detach. -/
  size : q 11 = BitVec.ofNat 64 J.vs.length
  /-- The number of slices. -/
  size' : q 12 = BitVec.ofNat 64 J.vs.length
  /-- The room for blocks to attach. -/
  room₃ : q 13 = BitVec.ofNat 64 J.ws.length
  /-- The array of blocks to attach. -/
  three : q 14 = J.three
  /-- The number of these blocks. -/
  size₃ : q 15 = BitVec.ofNat 64 k

end BtcLean.Impl.ISA.RV64.Chain
