import BtcLean.Impl.ISA.RV64.Chain.Go.SwitchLists
import BtcLean.Impl.ISA.X86.Chain.VerifyPlace

/-!
  # The registers at the head of the second loop on x86-64

  The second loop of verifyReorganizationValidity checks the blocks to attach.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64.Go (cursor)

/-- The loop has handled `k` blocks to attach. -/
structure AttachHead (J : VerifyPlace) (k : Nat) (q : Nat → Word) : Prop where
  /-- The next element of the list. -/
  next : q 2 = cursor J.ls k
  /-- The room for blocks to detach. -/
  room : q 1 = BitVec.ofNat 64 J.vs.length
  /-- The room for slices of coins. -/
  room' : q 3 = BitVec.ofNat 64 J.vs.length
  /-- The array of blocks to detach. -/
  one : q 6 = J.one
  /-- The array of these slices. -/
  two : q 7 = J.two
  /-- The number of blocks to detach. -/
  size : q 8 = BitVec.ofNat 64 J.vs.length
  /-- The number of slices. -/
  size' : q 9 = BitVec.ofNat 64 J.vs.length
  /-- The room for blocks to attach. -/
  room₃ : q 10 = BitVec.ofNat 64 J.ws.length
  /-- The array of blocks to attach. -/
  three : q 11 = J.three
  /-- The number of these blocks. -/
  size₃ : q 12 = BitVec.ofNat 64 k

end BtcLean.Impl.ISA.X86.Chain
