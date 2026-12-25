import BtcLean.Impl.ISA.RV64.CoreNestedStage
import BtcLean.Impl.ISA.RV64.CorePushEnter

/-!
  # The call that pushes the redeem script on RV64

  Checked claims:
  * The definitions name the registers, the variables and the blocks of
    VerifyScript when it calls the push.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend hiding Linked

/-- The variables at the push. -/
abbrev pushedCells (cp : Word) (l : Nat) : List (Word × Nat × Word) :=
  [(136#64, 8, cp + word l), (128#64, 8, cp), (144#64, 8, cp + word l), (208#64, 8, 0)]

/-- The state at the call of the push. The vector is in the frame and its block
`cp` holds the redeem script. -/
structure Pushing (p : Permissions) (H : Heap (Data p)) (S : Word × Nat)
    (base start : Memory) (R : VerifyCall) (mine : List (Word × Nat)) (k : Nat)
    (code program : List UInt8) (dst new : Word) (version : Nat) (out : Word) (cap : Nat)
    (rows : List StackRow) (out' : Word) (cap' : Nat) (rows' : List StackRow) (cp : Word)
    (c : State) : Prop where
  /-- The registers. -/
  site : VerifySite (R.nesting out' rows'.length cap') push c
  /-- The return address. -/
  link : c.regs 1 = verifyEntry + 1772
  /-- The register that keeps the vector. -/
  keep : c.regs 25 = R.sp + 128#64
  /-- The object. -/
  object : c.regs 10 = R.sp + 184#64
  /-- The vector. -/
  vector : c.regs 11 = R.sp + 128#64
  /-- The block is not null. -/
  some : cp ≠ 0
  /-- It holds the redeem script. -/
  redeem : ShaReply.argument c.mem cp (word code.length) = code
  /-- The program. -/
  bytes : ShaReply.argument c.mem new (word program.length) = program
  /-- The storage and the variables. -/
  stage : VerifyStage H S base start R mine k c.mem (pushedCells cp code.length ++
    nestCells R dst code.length version new program.length) out cap rows out' cap' rows'
    ((cp, code.length) :: (new, program.length) :: heldBlocks dst code.length)

end BtcLean.Impl.ISA.RV64.CoreScriptHash
