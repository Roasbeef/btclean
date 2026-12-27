import BtcLean.Impl.ISA.RV64.Chain.Go.Slice
import BtcLean.Impl.ISA.RV64.Chain.VerifyPlace

/-!
  # The local variables of btcd's reorganizeChain on x86-64
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)

/-- The frame, the return address with the arguments, and the arrays of
verifyReorganizationValidity. -/
abbrev switchFrame (sp : Word) (J : RV64.Chain.VerifyPlace) : List (Word × Nat) :=
  [(J.one, 8 * J.vs.length), (J.two, 24 * J.vs.length), (J.three, 8 * J.ws.length), (sp, 256),
    (sp + 256#64, 32)]

/-- These local variables do not change in the loops. The BlockChain is at `b`, the view of the
coins at `p`, and the old tip at `t`. The return address is `back`, and the caller's value of
RBP is `base`. -/
structure SwitchSlots (sp back base b p t : Word) (J : RV64.Chain.VerifyPlace) (m : Memory) :
  Prop where
  /-- The return address. -/
  back : readLE m (sp + 256#64) 8 = back
  /-- The saved RBP. -/
  base : readLE m (sp + 248#64) 8 = base
  /-- The BlockChain. -/
  chain : readLE m (sp + 264#64) 8 = b
  /-- The list of the blocks to detach. -/
  down : readLE m (sp + 272#64) 8 = J.down
  /-- The list of the blocks to attach. -/
  up : readLE m (sp + 280#64) 8 = J.up
  /-- The old tip. -/
  old : readLE m (sp + 120#64) 8 = t
  /-- The view of the coins. -/
  view : readLE m (sp + 112#64) 8 = p
  /-- The number of slices of spent coins. -/
  size₂ : readLE m (sp + 80#64) 8 = BitVec.ofNat 64 J.vs.length
  /-- The number of blocks to detach. -/
  size : readLE m (sp + 88#64) 8 = BitVec.ofNat 64 J.vs.length
  /-- The number of blocks to attach. -/
  size₃ : readLE m (sp + 96#64) 8 = BitVec.ofNat 64 J.ws.length
  /-- The array of blocks to detach. -/
  one : readLE m (sp + 192#64) 8 = J.one
  /-- The array of slices of spent coins. -/
  two : readLE m (sp + 184#64) 8 = J.two
  /-- The array of blocks to attach. -/
  three : readLE m (sp + 216#64) 8 = J.three

end BtcLean.Impl.ISA.X86.Chain
