import BtcLean.Impl.ISA.RV64.CoreEvalSite

/-!
  # The handler of each opcode on RV64

  EvalScript handles pushes and OP_CODESEPARATOR at fixed places. For the
  other opcodes it looks up an offset in a jump table. This module lists the
  places by opcode.

  Checked claims:
  * `handlerPlace_push`: all pushes have the same handler.
  * `target_table`: the list agrees with the pinned jump table.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.EvalImages

/-- The place of the handler of an opcode in the code of EvalScript. An
opcode without a handler leads to the error for a bad opcode at 840. -/
def handlerPlace (op : Nat) : Nat :=
  if op ≤ 0x4e then 1164
  else if op = 0x4f ∨ 0x51 ≤ op ∧ op ≤ 0x60 then 1420
  else match op with
    | 0x61 => 460
    | 0x63 | 0x64 => 2304
    | 0x67 => 2516
    | 0x68 => 4416
    | 0x69 => 4282
    | 0x6a => 5164
    | 0x6b => 4960
    | 0x6c => 3140
    | 0x6d => 3040
    | 0x6e => 4226
    | 0x6f => 4168
    | 0x70 => 4902
    | 0x71 => 4110
    | 0x72 => 2920
    | 0x73 => 2708
    | 0x74 => 4842
    | 0x75 => 2640
    | 0x76 => 4600
    | 0x77 => 4464
    | 0x78 => 4786
    | 0x79 | 0x7a => 2350
    | 0x7b => 3960
    | 0x7c => 3904
    | 0x7d => 3512
    | 0x82 => 3438
    | 0x87 | 0x88 => 1994
    | 0x8b | 0x8c | 0x8f | 0x90 | 0x91 | 0x92 => 1554
    | 0x93 | 0x94 | 0x9a | 0x9b | 0x9c | 0x9d | 0x9e | 0x9f | 0xa0 | 0xa1 | 0xa2 | 0xa3 | 0xa4 =>
      1460
    | 0xa5 => 2978
    | 0xa6 | 0xa7 | 0xa8 | 0xa9 | 0xaa => 1630
    | 0xab => 5188
    | 0xac | 0xad => 2240
    | 0xae | 0xaf => 2060
    | 0xb0 | 0xb3 | 0xb4 | 0xb5 | 0xb6 | 0xb7 | 0xb8 | 0xb9 => 1520
    | 0xb1 => 4018
    | 0xb2 => 3338
    | 0xba => 2572
    | _ => 840

/-- All pushes have the same handler. -/
theorem handlerPlace_push {op : Nat} (push : op ≤ 0x4e) : handlerPlace op = 1164 :=
  ite_eq_left push

/-- The address of the handler of an opcode. -/
def target (op : UInt8) : Word := evalEntry + BitVec.ofNat 64 (handlerPlace op.toNat)

/-- The displacement stored in the jump table for the opcode `79 + i`. -/
def tableOffset (i : Nat) : Word :=
  readLE (Btcd.RiscV.Text.text 0#64 coreRV64EvalDispatch) (BitVec.ofNat 64 (4 * i)) 4

/-- The jump table leads to the listed places. -/
theorem target_table : ∀ i < 108,
    ((tableOffset i).truncate 32).signExtend 64 + coreRV64EvalDispatchBase =
      evalEntry + BitVec.ofNat 64 (handlerPlace (79 + i)) := by
  decide +kernel

end BtcLean.Impl.ISA.RV64.CoreEval
