import BtcLean.Impl.ISA.RV64.VerifyKeyHashEnter

/-!
  # The RV64 OP_HASH160 handler inputs

  The hash instructions read the live stack, script, link and imports.
  They can leave the verifier's choice of flags and stack backup to
  the proof of the caller. Keeping the actual starting state lets us
  recover these objects after the hash calls.

  Checked claims:
  * The checked clear-flag entry supplies every required handler input.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open Verify
open VerifyWitness (sp allocate)
open VerifySequencePool (permissions respond)
open VerifySequenceFixture (regs live readable writable bounded)
open Core.SequencePool (reader)
open Eval.Payload.Sequence (protect)

set_option maxRecDepth 65536

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The exact registers, code, stack and unread program needed
from the handler entry until the SHA-256 constructor. -/
structure DigestInput (hash signature key : List UInt8) (ptr address array fresh : Word)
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
    Eval.Payload.Sequence.Inherited permissions live t.mem r
      [(ptr, signature), (address, key), (fresh, key)] array 4
  /-- Every helper loaded outside the scriptSig area still has its original bytes. -/
  maps : ∀ {a code}, LoadedText permissions live
    (VerifySequenceFixture.memory (118 :: 169 :: 20 :: (hash ++ [136, 172])))
    sp (regs 15) a code → DisjointRead 0x2000 4096 a code.size → Text.Mapped a code t.mem

variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
  {t call out back u v : State} {start : State → Prop}

/-- The original two-push entry provides all inputs of the shared hash path. -/
theorem AtHashAt.inputs (h : AtHashAt sig hash signature key ptr address array fresh t) :
    DigestInput hash signature key ptr address array fresh t := by
  obtain ⟨_, _, _, _, _, _, pc, arg, _, _, cursor, count, rest, _, _, _, _, _, code, exec,
    opcode, lib, r, saved, dst, state, exit, stack, _, _, _, maps⟩ := h
  exact ⟨pc, arg, cursor, count, rest, code, exec, opcode, lib,
    ⟨r, saved, dst, state, exit, stack⟩, maps⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
