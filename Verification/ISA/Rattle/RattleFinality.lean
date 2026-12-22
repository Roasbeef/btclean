import BtcLean.Impl.ISA.X86.Boundaries
import Tests.AxiomCommand
import X86.Decode.Encodable
import X86.Encode.Portable

/-!
  # Reading the linked finality functions with Rattle

  The btclean sweep supplies the byte intervals. Rattle has to consume
  each entire slice and produce the same instruction after conversion.
  The comparison identifies DS and SS in our flat model and keeps FS
  separate. It checks syntax and operands, including branch offsets.

  Checked claims:
  * The btcd image contains 41 instructions and both dialects agree.
  * The Core image contains 35 instructions and both dialects agree.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.ISA.FinalityImages
open _root_.X86.Decode (Dialect)

/-- The baseline 64-bit decoder configuration for the Intel case. -/
def intel := Encode.baseline .long64 [.sse, .sse2, .cmov, .longMode, .cetIbt]

/-- The same long-mode features with the AMD vendor selected. -/
def amd := { intel with cpu.vendor := .amd }

private def address (a : Address) : Option Operand := do
  guard (a.addressSize == .b64)
  let fs ← match a.seg with
    | .ds | .ss => some false
    | .fs => some true
    | _ => none
  match a.origin with
  | .rip =>
    guard (!fs)
    return .rip a.disp
  | .regs base idx =>
    return .mem fs (base.map Gpr.number) (idx.map (·.reg.number))
      ((idx.map (·.scale.shift)).getD 0) a.disp

private def low {sz : Size} : Reg sz → Option Operand
  | .low r => some (.reg r.number)
  | .high _ => none

private def rm {sz : Size} : RegMem sz → Option Operand
  | .reg r => low r
  | .mem a => address a

private def ri {sz : Size} : RegImm sz → Option Operand
  | .reg r => low r
  | .imm x => some (.imm (x.signExtend 64))

private def rmi {sz : Size} : RegMemImm sz → Option Operand
  | .reg r => low r
  | .mem a => address a
  | .imm x => some (.imm (x.signExtend 64))

private def width : Size → Option Bool
  | .b32 => some false
  | .b64 => some true
  | _ => none

private def binary {sz : Size} (op : Bool → Operand → Operand → Instruction)
    (args : TwoOperands sz) : Option Instruction := do
  let wide ← width sz
  match args with
  | .reg r src => return op wide (← low r) (← rmi src)
  | .mem a src => return op wide (← address a) (← ri src)

/-- Map the supported 64-bit execution forms to btclean operands and operations. -/
def convert : Instr → Option Instruction
  | .move .nop => some .nop
  | .cet .endbr64 => some .endbr64
  | .move (.mov _ args) => binary .mov args
  | .move (.lea sz r a) => do return .lea (← width sz.size) r.number (← address a)
  | .move (.extend .signed .b64 dst .b32 src) => do return .movsxd dst.number (← rm src)
  | .move (.cmovcc c .b64 (.inPlace r) src) =>
    do return .cmov (Encode.condCode c) r.number (← rm src)
  | .arithmetic (.cmp _ args) => binary .cmp args
  | .arithmetic (.test sz left right) => do return .test (← width sz) (← rm left) (← ri right)
  | .arithmetic (.alu op sz (.inPlace (.reg r src)) .set) => do
    let wide ← width sz
    let dst ← low r
    let arg ← rmi src
    match op with
    | .add => return .add wide dst arg
    | .sub => return .sub wide dst arg
    | .xor => return .xor wide dst arg
    | _ => none
  | .arithmetic (.unary .inc sz (.inPlace (.reg r)) .set) =>
    do return .inc (← width sz) (← low r)
  | .shift (.shift .shr .b64 (.inPlace dst) (.imm count) .set) =>
    do return .shr (← rm dst) count.toNat
  | .bitOps (.bt .b64 (.reg (.low r)) (.imm bit)) => some (.bt r.number (bit.toNat % 64))
  | .branch (.jcc c .b64 disp) => some (.jcc (Encode.condCode c) disp.toInt)
  | .branch (.jmp .b64 disp) => some (.jmp disp.toInt)
  | .branch (.call .b64 disp) => some (.call disp.toInt)
  | .branch (.ret .b64 0) => some .ret
  | _ => none

/-- The exact bytes at these boundaries give the expected operation. -/
def matchesOp (code : Array (BitVec 8)) (d : Dialect)
    (i j : Nat) (op : Instruction) : Bool :=
  ((decodeBytes d (code.extract i j).toList).bind convert) == some op

/-- The sweep covers the function with the specified instruction count.
Rattle decodes every slice to the same operation under both dialects. -/
def agrees (code : Array (BitVec 8)) (count : Nat) : Bool :=
  match sweep code 0 code.size with
  | none => false
  | some ops => ops.length == count && ops.all fun (i, j, op) =>
    matchesOp code intel i j op && matchesOp code amd i j op

set_option maxHeartbeats 3000000
set_option maxRecDepth 131072

/-- Both dialects agree on every instruction of the linked btcd finality function. -/
theorem btcd_agree : agrees btcdAMD64 41 = true := by decide +kernel

/-- Both dialects agree on every instruction of the linked Core finality function. -/
theorem core_agree : agrees coreAMD64 35 = true := by decide +kernel

-- A truncated immediate and an extra byte both invalidate the exact slice.
example : decodeBytes intel [0x48, 0x83, 0xf9] = none := by decide +kernel
example : decodeBytes amd [0x48, 0x83, 0xf9, 8, 0x90] = none := by decide +kernel

#assert_axioms btcd_agree
#assert_axioms core_agree

end BtcLean.Impl.ISA.X86.Rattle
