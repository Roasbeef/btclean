import BtcLean.Impl.ISA.X86.KeyHashRun
import BtcLean.Impl.ISA.X86.LoopErrorCode
import BtcLean.Impl.ISA.X86.PayToHashCalls
import BtcLean.Impl.ISA.X86.PayToHashImage
import BtcLean.Impl.ISA.X86.ShaCalls
import BtcLean.Impl.ISA.X86.StackNeeds

/-!
  # The code that verifyWitnessProgram uses on x86-64
-/

namespace BtcLean.Impl.ISA.X86.WitnessStart

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

/-- The code of the function and of its callees. The runtime calls may use `d` bytes
of stack, and SHA-256 `e` bytes. -/
structure Tools (p : Permissions) (lib : Library) (H : GoHeap) (d fee e turn : Nat)
    (I : Word → Prop) (start : Memory) : Prop where
  /-- The code that Step also uses, and the constants. -/
  image : PayToHash.Image p I start
  /-- The function. -/
  code : Linked p I start (btcdAMD64VerifyWitnessProgramBase, btcdAMD64VerifyWitnessProgram)
  /-- The runtime calls. -/
  calls : PayToHash.Calls p lib H d fee
  /-- The errors. -/
  error : Loop.ErrorCode p lib H d I start
  /-- The calls of SetStack. -/
  needs : StackNeeds p lib H d I start
  /-- The function that builds the P2PKH script. -/
  pay : KeyHash.Tools p lib H d I start
  /-- SHA-256. -/
  sha : ShaCalls p lib H e turn
  /-- Its code. -/
  shaCode : Linked p I start (btcdAMD64Sha256Base, btcdAMD64Sha256)

end BtcLean.Impl.ISA.X86.WitnessStart
