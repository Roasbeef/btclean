import BtcLean.Impl.ISA.X86.Direction
import BtcLean.Impl.ISA.EvalImages

/-!
  # The two x86-64 frame pushes before EvalChecksig

  The caller pushes the script error pointer and the checker object
  from RBP-relative addresses. Each push reads the original memory
  before storing below the current stack pointer.

  Checked claims:
  * Both linked encodings have six bytes and signed displacements.
  * The decoder rejects the tested unsupported FF /6 operands and prefixes.
  * The two access checks and the memory update use the original
    addresses. Registers other than RSP and all flags survive.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word readLE storeLE readLE_store64)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 65536 in
/-- The two linked pushes select the error and checker slots respectively. -/
theorem pushFrame_decode :
    decodeAt coreAMD64EvalScript 13679 = some (.pushFrame (-0x698), 6) ∧
    decodeAt coreAMD64EvalScript 13693 = some (.pushFrame (-0x6e8), 6) :=
  by decide +kernel

/-- The RBP disp32 and disp8 are signed. The tested prefixes, RAX base,
register, SIB, RIP-relative and truncated forms fail to decode. -/
theorem pushFrame_forms :
    decodeExact [0xff, 0xb5, 0, 0, 0, 0x80] = some (.pushFrame 0xffffffff80000000) ∧
    decodeExact [0xff, 0xb5, 0xff, 0xff, 0xff, 0x7f] = some (.pushFrame 0x7fffffff) ∧
    decodeExact [0x66, 0xff, 0xb5, 0, 0, 0, 0] = none ∧
    decodeExact [0x64, 0xff, 0xb5, 0, 0, 0, 0] = none ∧
    decodeExact [0x48, 0xff, 0xb5, 0, 0, 0, 0] = none ∧
    decodeExact [0x41, 0xff, 0xb5, 0, 0, 0, 0] = none ∧
    decodeExact [0xff, 0xb0, 0, 0, 0, 0] = none ∧
    decodeExact [0xff, 0x75, 0x80] = some (.pushFrame (-0x80)) ∧
    decodeExact [0xff, 0xf0] = none ∧
    decodeExact [0xff, 0xb4, 0x24, 0, 0, 0, 0] = none ∧
    decodeExact [0xff, 0x35, 0, 0, 0, 0] = none ∧
    decodeExact [0xff, 0xb5, 0, 0, 0] = none ∧
    decodeExact [0xff, 0xb5, 0, 0, 0, 0, 0] = none := by decide +kernel

/-- A frame push requires an eight-byte read at RBP plus displacement
and an eight-byte write immediately below the incoming RSP. -/
theorem pushFrame_allowed (p : Permissions) (s : State) (d : Word) :
    Allowed p s 6 (.pushFrame d) ↔
      UserSpan p.readable (s.regs 5 + d) 8 ∧ UserSpan p.writable (s.regs 4 - 8) 8 :=
  Iff.rfl

/-- The stack receives the old source bytes even when the ranges overlap.
The operation leaves flags and every other register unchanged. -/
theorem pushFrame_execute (s : State) (d : Word) :
    ∃ t, execute (.pushFrame d) 6 s = some t ∧ t.pc = s.pc + 6 ∧ t.fsBase = s.fsBase ∧
      t.regs 4 = s.regs 4 - 8 ∧ (∀ i, i ≠ 4 → t.regs i = s.regs i) ∧
      t.flags = s.flags ∧ t.directionFlag = s.directionFlag ∧
      t.mem = storeLE 8 s.mem (s.regs 4 - 8) (readLE s.mem (s.regs 5 + d) 8) ∧
      readLE t.mem (t.regs 4) 8 = readLE s.mem (s.regs 5 + d) 8 := by
  refine ⟨_, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, readLE_store64 ..⟩
  intro i hi
  simp only [put_apply, ite_eq_right hi]

end BtcLean.Impl.ISA.X86
