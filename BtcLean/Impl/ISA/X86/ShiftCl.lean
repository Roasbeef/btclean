import BtcLean.Impl.ISA.StackImages
import BtcLean.Impl.ISA.X86.Access

/-!
  # Variable shifts in the linked short byte comparison

  After subtracting the two loaded words, the equality helper
  shifts away bytes above the requested width. The next SETE
  reads ZF. The count can also be zero after masking, in which
  case the processor leaves all the incoming flags unchanged.

  Checked claims:
  * The linked register shift precedes SETE AL.
  * Two right shifts remove the bytes below the operands.
  * The left shift decodes in both widths and for every register. The right
    shift decodes only as 48 D3 /5.
  * The shifts use the low six bits and preserve flags for count zero.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64 (Permissions)

/-- The linked helper shifts RDI by CL and tests its zero flag. -/
theorem shlCl_decode :
    decodeAt btcdAMD64MemEqualBody 332 = some (.shlCl 7, 3) ∧
    decodeAt btcdAMD64MemEqualBody 335 = some (.setcc 4 (.reg 0), 3) :=
  by decide +kernel

/-- The helper shifts RSI and RDI right by CL if the operands end a block. -/
theorem shrCl_decode :
    decodeAt btcdAMD64MemEqualBody 307 = some (.shrCl 6, 3) ∧
    decodeAt btcdAMD64MemEqualBody 326 = some (.shrCl 7, 3) :=
  by decide +kernel

/-- Both ends of the register range decode. Memory operands,
other shifts, unsupported prefixes and truncation fail closed.
The earlier immediate left shift still decodes. -/
theorem shlCl_forms :
    decodeExact [0x48, 0xd3, 0xe0] = some (.shlCl 0) ∧
    decodeExact [0x48, 0xd3, 0xe7] = some (.shlCl 7) ∧
    decodeExact [0x48, 0xd3, 0x27] = none ∧
    decodeExact [0x48, 0xd3, 0xef] = some (.shrCl 7) ∧
    decodeExact [0x48, 0xd3, 0x2f] = none ∧
    decodeExact [0x48, 0xd3, 0xff] = none ∧
    decodeExact [0x48, 0xd3] = none ∧
    decodeExact [0xd3, 0xe7] = some (.shl32Cl 7) ∧
    decodeExact [0xd3, 0xef] = none ∧
    decodeExact [0x49, 0xd3, 0xe7] = some (.shlCl 15) ∧
    decodeExact [0x49, 0xd3, 0xef] = none ∧
    decodeExact [0x66, 0x48, 0xd3, 0xe7] = none ∧
    decodeExact [0x48, 0xc1, 0xe7, 1] = some (.shl (.reg 7) 1) :=
  by decide +kernel

/-- CL contributes its low six bits. A nonzero shift records ZF
and leaves carry untracked. All operands are registers. -/
theorem shlCl_step (p : Permissions) (s : State) (d : Nat) :
    let k := (s.regs 1).toNat % 64
    let result := s.regs d <<< k
    Allowed p s 3 (.shlCl d) ∧
    execute (.shlCl d) 3 s = some { s with
      pc := s.pc + 3
      regs := put s.regs d result
      flags := if k = 0 then s.flags else Flags.shift result } ∧
    (Flags.shift result).test 4 = some (result == 0) ∧
    (Flags.shift result).test 2 = none :=
  ⟨trivial, rfl, rfl, rfl⟩

/-- A zero effective count preserves every register and flag. -/
theorem shlCl_zero (s : State) (d : Nat) (zero : (s.regs 1).toNat % 64 = 0) :
    execute (.shlCl d) 3 s = some { s with pc := s.pc + 3 } := by
  have same : put s.regs d (s.regs d) = s.regs := by
    funext i
    simp [put]
    grind
  simp [execute, zero, same]

/-- The right shift reads CL in the same way. -/
theorem shrCl_step (p : Permissions) (s : State) (d : Nat) :
    let k := (s.regs 1).toNat % 64
    let result := s.regs d >>> k
    Allowed p s 3 (.shrCl d) ∧
    execute (.shrCl d) 3 s = some { s with
      pc := s.pc + 3
      regs := put s.regs d result
      flags := if k = 0 then s.flags else Flags.shift result } :=
  ⟨trivial, rfl⟩

/-- A zero effective count preserves every register and flag here too. -/
theorem shrCl_zero (s : State) (d : Nat) (zero : (s.regs 1).toNat % 64 = 0) :
    execute (.shrCl d) 3 s = some { s with pc := s.pc + 3 } := by
  have same : put s.regs d (s.regs d) = s.regs := by
    funext i
    simp [put]
    grind
  simp [execute, zero, same]

end BtcLean.Impl.ISA.X86
