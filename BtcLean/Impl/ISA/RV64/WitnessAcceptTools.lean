import BtcLean.Impl.ISA.RV64.HashRoutines
import BtcLean.Impl.ISA.RV64.LoopSave
import BtcLean.Impl.ISA.RV64.WitnessStartCode

/-!
  # The code that verifyWitnessProgram uses for a later version on RV64
-/

namespace BtcLean.Impl.ISA.RV64.WitnessStart

open BtcLean.Impl.Btcd.RiscV (readLE)
open BtcLean.Impl.ISA.Handler (Ground)
open BtcLean.Impl.ISA.Multisig (Seen)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

/-- The code of the function and of its callees for a program that starts no script. -/
structure AcceptCode (G : Ground) (lib : Library) : Prop where
  /-- The function. -/
  self : Linked G.p G.I G.start (verify, btcdRV64VerifyWitnessProgram)
  /-- getStack. -/
  save : Loop.SaveCode G.p lib G.H G.I G.start
  /-- The write barrier is off. -/
  barrier : Span G.I btcdRV64Barrier 4 ∧ DataAccess G.p.readable btcdRV64Barrier 4 ∧
    readLE G.start btcdRV64Barrier 4 = 0
  /-- The comparison of byte ranges. -/
  equal : Linked G.p G.I G.start (btcdRV64MemEqualBase, btcdRV64MemEqual)
  /-- The jump to it. -/
  equalJump : Linked G.p G.I G.start (btcdRV64MemEqualTrampolineBase, btcdRV64MemEqualTrampoline)
  /-- The comparison does not use vector instructions. -/
  scalar : Span (Seen G.p G.I) Execute.vectorFlag 1 ∧ G.start Execute.vectorFlag = 0

end BtcLean.Impl.ISA.RV64.WitnessStart
