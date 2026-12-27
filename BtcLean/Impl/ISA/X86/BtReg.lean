import BtcLean.Impl.ISA.X86.Access
import BtcLean.Impl.ISA.EvalImages

/-!
  # Register-indexed BT in the x86-64 opcode mask

  EvalScript tests a bit in a 64-bit register before dispatching
  OP_EQUALVERIFY. The following SETB consumes CF. Register indexing
  wraps modulo 64 and never selects memory outside the register.

  Checked claims:
  * EvalScript +608 tests RDX at the index in RAX.
  * REX.R and REX.B select the index and base independently.
    Other widths, memory operands and unsupported prefixes fail.
  * BT sets CF and retains known ZF. Undefined flags cannot select
    a branch. The data registers and memory remain unchanged.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 65536 in
/-- The bit test feeding SETB in the linked interpreter is exactly
four bytes with RDX as the base and RAX as the index. -/
theorem btReg_decode :
    decodeAt coreAMD64EvalScript 608 = some (.btReg 2 0, 4) ∧
    decodeAt coreAMD64EvalScript 612 = some (.setcc 2 (.reg 14), 4) :=
  by decide +kernel

/-- Both high-register selections and a shared operand decode. Without a prefix
the operands have 32 bits. Memory operands and unsupported prefixes fail
closed. -/
theorem btReg_forms :
    decodeExact [0x4c, 0x0f, 0xa3, 0xc2] = some (.btReg 2 8) ∧
    decodeExact [0x49, 0x0f, 0xa3, 0xc2] = some (.btReg 10 0) ∧
    decodeExact [0x4d, 0x0f, 0xa3, 0xff] = some (.btReg 15 15) ∧
    decodeExact [0x48, 0x0f, 0xa3, 0x02] = none ∧
    decodeExact [0x48, 0x0f, 0xa3, 0x05, 0, 0, 0, 0] = none ∧
    decodeExact [0x0f, 0xa3, 0xc2] = some (.btReg32 2 0) ∧
    decodeExact [0x45, 0x0f, 0xa3, 0xc2] = none ∧
    decodeExact [0x66, 0x0f, 0xa3, 0xc2] = none ∧
    decodeExact [0xf0, 0x48, 0x0f, 0xa3, 0xc2] = none ∧
    decodeExact [0x64, 0x48, 0x0f, 0xa3, 0xc2] = none ∧
    decodeExact [0x48, 0x0f, 0xa3] = none :=
  by decide +kernel

/-- The low six bits of the index select the new carry from the
original base, including when the registers coincide. Only flags
and the program counter change. No data permission is needed. -/
theorem btReg_step (p : Permissions) (s : State) (n base index : Nat) :
    let cf := (s.regs base).getLsbD ((s.regs index).toNat % 64)
    Allowed p s n (.btReg base index) ∧
    execute (.btReg base index) n s =
      some { s with pc := s.pc + BitVec.ofNat 64 n, flags := .tested cf s.flags.zero } :=
  ⟨trivial, rfl⟩

/-- SETB sees the selected bit and SETE sees the previous zero flag
when known. Sign, overflow, parity and signed tests are unavailable. -/
theorem btReg_flags (c : Bool) (z : Option Bool) :
    (Flags.tested c z).test 2 = some c ∧ (Flags.tested c z).test 4 = z ∧
    (∀ cc : Nat, cc < 2 ∨ 8 ≤ cc → (Flags.tested c z).test cc = none) := by
  refine ⟨rfl, rfl, ?_⟩
  intro cc other
  unfold Flags.test
  split <;> first | rfl | omega

/-- Indices 63, 64 and the all-ones word select the last, first
and last bit of the original operand, respectively. -/
theorem btReg_wrap :
    let probe := fun (i : BitVec 64) =>
      let s : State := ⟨0, fun r => if r = 0 then i else 1, .unknown, fun _ => 0, 0⟩
      (execute (.btReg 2 0) 4 s).bind fun t => t.flags.test 2
    probe 63 = some false ∧ probe 64 = some true ∧ probe (-1) = some false :=
  by decide +kernel

end BtcLean.Impl.ISA.X86
