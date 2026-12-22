import BtcLean.Impl.ISA.RV64.VerifyKeyHashHandler
import BtcLean.Impl.ISA.RV64.EvalVectorStorage

/-!
  # Inputs to HASH160 for stack vectors with optional allocations
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open Verify
open VerifyWitness (sp)
open VerifySequencePool (permissions)
open VerifySequenceFixture (regs live)

set_option maxRecDepth 65536

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The exact registers, code, stack and unread program needed
from the handler entry until the SHA-256 constructor. -/
structure VectorInput (hash signature key : List UInt8) (ptr address array fresh : Word)
    (t : State) : Prop where
  /-- The table selected the measured handler. -/
  pc : t.pc = coreRV64EvalScriptBase + 1630
  /-- The opcode argument is HASH160. -/
  arg : t.regs 11 = 169
  /-- The reader advanced past the first two instructions. -/
  cursor : readLE t.mem (child sp + 208) 8 = 0x10000 + 2
  /-- Both instructions were charged. -/
  count : readLE t.mem (child sp + 72) 8 = 2
  /-- The remaining locking script begins with the commitment push. -/
  rest : Core.ScriptRange t.mem (0x10000 + 2) (0x10000 + 25) (20 :: (hash ++ [136, 172]))
  /-- The allocation stub is mapped. -/
  code : Text.Mapped coreRV64OperatorNewBase coreRV64OperatorNew t.mem
  /-- Every instruction of the allocation stub is executable. -/
  exec : TextAccess permissions coreRV64OperatorNewBase coreRV64OperatorNew.size
  /-- The stored opcode agrees with the argument. -/
  opcode : readLE t.mem (child sp + 204) 4 = 169
  /-- The fill stub has a resolved target. -/
  lib : Import permissions t.mem 0 sp (regs 15) VerifyWitness.fill
  /-- The original call supplies the current loop, saved frame and three distinct entries. -/
  frame : ∃ r saved, r 10 = sp + 56 ∧
    Eval.Payload.Sequence.Registers r (child sp) (0x10000 + 25) 1 t.regs ∧
    Eval.ExitFrame permissions saved t.mem coreRV64EvalScriptBase (child sp)
      0x6028 0xc0ffee r ∧
    Eval.Payload.Sequence.Incoming permissions live t.mem r
      [(ptr, signature), (address, key), (fresh, key)] array 4
  /-- Every helper loaded outside the scriptSig area still has its original bytes. -/
  maps : ∀ {a code}, LoadedText permissions live
    (VerifySequenceFixture.memory (118 :: 169 :: 20 :: (hash ++ [136, 172])))
    sp (regs 15) a code → DisjointRead 0x2000 4096 a code.size → Text.Mapped a code t.mem

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
