import BtcLean.Impl.ISA.RV64.HashRoutines
import BtcLean.Impl.ISA.RV64.LoopRedeemCode
import BtcLean.Impl.ISA.RV64.LoopSave
import BtcLean.Impl.ISA.RV64.ProgramScriptRun
import BtcLean.Impl.ISA.RV64.WitnessStartCode

/-!
  # The code that verifyWitnessProgram uses on RV64
-/

namespace BtcLean.Impl.ISA.RV64.WitnessStart

open BtcLean.Impl.Btcd.RiscV (readLE)
open BtcLean.Impl.ISA.Handler (Ground)
open BtcLean.Impl.ISA.Multisig (Seen)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

/-- The code of the function and of its callees. The builder of the key hash
script may use `e` bytes of stack for its calls, and the hash function `depth`
bytes. -/
structure StartCode (G : Ground) (lib : Library) (e depth fee : Nat) : Prop where
  /-- The function. -/
  self : Linked G.p G.I G.start (verify, btcdRV64VerifyWitnessProgram)
  /-- The parser, setStack and growslice. -/
  redeem : Loop.RedeemCode G lib
  /-- getStack. -/
  save : Loop.SaveCode G.p lib G.H G.I G.start
  /-- The builder of the key hash script. -/
  pay : WitnessKeyHash.PayTools G.p lib G.H G.I G.start e
  /-- SHA-256. -/
  sha : ShaCalls G.p lib G.H depth fee
  /-- Its code. -/
  shaCode : Linked G.p G.I G.start (btcdRV64Sha256Base, btcdRV64Sha256)
  /-- The jump to it. -/
  shaJump : Linked G.p G.I G.start (btcdRV64Sha256TrampolineBase, btcdRV64Sha256Trampoline)
  /-- The comparison of byte ranges. -/
  equal : Linked G.p G.I G.start (btcdRV64MemEqualBase, btcdRV64MemEqual)
  /-- The jump to it. -/
  equalJump : Linked G.p G.I G.start (btcdRV64MemEqualTrampolineBase, btcdRV64MemEqualTrampoline)
  /-- The comparison does not use vector instructions. -/
  scalar : Span (Seen G.p G.I) Execute.vectorFlag 1 ∧ G.start Execute.vectorFlag = 0

end BtcLean.Impl.ISA.RV64.WitnessStart
