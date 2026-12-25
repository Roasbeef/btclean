import BtcLean.Impl.ISA.X86.InterpreterHash
import BtcLean.Impl.ISA.X86.InterpreterShort
import BtcLean.Impl.ISA.X86.InterpreterStackOpcode

/-!
  # The five hash opcodes as opcodes of any script on x86-64

  Each opcode has the contract that the loop asks for. It makes at most two
  requests for storage.

  Checked claims:
  * `ripemd160Runs`, `sha1Runs`, `sha256Runs`, `hashRuns`, `hash256Runs`: the
    handler has the result of the reference on every stack that passed the
    size check.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script (Opcode)

set_option maxRecDepth 65536

/-- The handler replaces the top element by its digest. -/
theorem hashKindRuns (c : HashKind) : StackRuns 2 (.ofNat c.byte) := by
  intro p H lib S base start fs E table tx cache ctx d encode pair mine k old room data out cap
    rows next s u post around at_ _ done
  have h := at_.stage
  have byte : (UInt8.ofNat c.byte).toNat = c.byte := by cases c <;> rfl
  have place : target (.ofNat c.byte) = evalEntry + 2564 := by cases c <;> decide
  have site : EvalSite fs E (evalEntry + 2564) u := place ▸ at_.site
  have code := at_.code
  have opcode := at_.opcode
  rw [byte] at code opcode
  have reference : Script.Interpreter.execute d data next (Opcode.ofByte (.ofNat c.byte)) s =
      Script.Interpreter.hashTop c.digest s := by cases c <;> rfl
  rw [reference, Script.Interpreter.hashTop, ← at_.items] at done
  rcases List.eq_nil_or_concat' rows with rfl | ⟨front, row, rfl⟩
  · exact missingOne (o := 2564) around.fixed h (by decide) site done
  · rw [stackItems_snoc] at done
    exact hashOpcode c around.services.hashes around.fixed h site code opcode
      (Checking.going around.fixed done)

/-- OP_RIPEMD160. -/
theorem ripemd160Runs : StackRuns 2 0xa6 := hashKindRuns .ripemd160

/-- OP_SHA1. -/
theorem sha1Runs : StackRuns 2 0xa7 := hashKindRuns .sha1

/-- OP_SHA256. -/
theorem sha256Runs : StackRuns 2 0xa8 := hashKindRuns .sha256

/-- OP_HASH160. -/
theorem hashRuns : StackRuns 2 0xa9 := hashKindRuns .hash160

/-- OP_HASH256. -/
theorem hash256Runs : StackRuns 2 0xaa := hashKindRuns .hash256

end BtcLean.Impl.ISA.X86.Interpreter
