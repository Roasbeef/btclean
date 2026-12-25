import BtcLean.Impl.ISA.Dispatch
import BtcLean.Impl.ISA.X86.InterpreterSite

/-!
  # The handler of each opcode on x86-64

  EvalScript handles pushes and OP_CODESEPARATOR at fixed places. For the
  other opcodes it looks up an offset in a jump table. This module lists the
  places by opcode.

  Checked claims:
  * `target_table`: the list agrees with the pinned jump table.
  * `handlerPlace_push`: all pushes have the same handler.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.EvalImages

/-- The place of the handler of an opcode in the code of EvalScript. An
opcode without a handler leads to the error for a bad opcode at 1269. -/
def handlerPlace (op : Nat) : Nat :=
  if op ≤ 0x4e then 1754
  else if op = 0x4f ∨ 0x51 ≤ op ∧ op ≤ 0x60 then 2232
  else match op with
    | 0x61 => 638
    | 0x63 | 0x64 => 3754
    | 0x67 => 7294
    | 0x68 => 7103
    | 0x69 => 5049
    | 0x6a => 5266
    | 0x6b => 4261
    | 0x6c => 4480
    | 0x6d => 3838
    | 0x6e => 4015
    | 0x6f => 4097
    | 0x70 => 4179
    | 0x71 => 5310
    | 0x72 => 5392
    | 0x73 => 4755
    | 0x74 => 5648
    | 0x75 => 5578
    | 0x76 => 6656
    | 0x77 => 6914
    | 0x78 => 5858
    | 0x79 | 0x7a => 3098
    | 0x7b => 7203
    | 0x7c => 7399
    | 0x7d => 5940
    | 0x82 => 5742
    | 0x87 | 0x88 => 3342
    | 0x8b | 0x8c | 0x8f | 0x90 | 0x91 | 0x92 => 2456
    | 0x93 | 0x94 | 0x9a | 0x9b | 0x9c | 0x9d | 0x9e | 0x9f | 0xa0 | 0xa1 | 0xa2 | 0xa3 | 0xa4 =>
      2304
    | 0xa5 => 6197
    | 0xa6 | 0xa7 | 0xa8 | 0xa9 | 0xaa => 2564
    | 0xab => 1136
    | 0xac | 0xad => 3420
    | 0xae | 0xaf => 3502
    | 0xb0 | 0xb3 | 0xb4 | 0xb5 | 0xb6 | 0xb7 | 0xb8 | 0xb9 => 2393
    | 0xb1 => 6286
    | 0xb2 => 6464
    | 0xba => 5483
    | _ => 1269

/-- The address of the handler of an opcode. -/
def target (op : UInt8) : Word := evalEntry + BitVec.ofNat 64 (handlerPlace op.toNat)

/-- All pushes have the same handler. -/
theorem handlerPlace_push {op : Nat} (push : op ≤ 0x4e) : handlerPlace op = 1754 :=
  ite_eq_left push

/-- The displacement stored in the jump table for the opcode `79 + i`. -/
def tableOffset (i : Nat) : Word :=
  readLE (Btcd.RiscV.Text.text 0#64 coreAMD64EvalDispatch) (BitVec.ofNat 64 (4 * i)) 4

/-- The jump table leads to the listed places. OP_CODESEPARATOR never gets
there. -/
theorem target_table : ∀ i < 108, i ≠ 92 →
    ((tableOffset i).truncate 32).signExtend 64 + coreAMD64EvalDispatchBase =
      evalEntry + BitVec.ofNat 64 (handlerPlace (79 + i)) := by
  decide +kernel

end BtcLean.Impl.ISA.X86.Interpreter
