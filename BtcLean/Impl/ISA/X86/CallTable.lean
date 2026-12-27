import BtcLean.Impl.ISA.X86.Direction
import BtcLean.Impl.ISA.CoreSignatureImages

/-!
  # The virtual checker call through the first method slot

  The linked caller uses FF 10 without a prefix. It reads a 64-bit
  target at RAX and pushes the next instruction address. The read
  uses the original memory even when the stack write overlaps it.

  Checked claims:
  * The two bytes at EvalChecksig +714 select this exact form.
  * The decoder rejects the tested prefixes, incomplete operands and nearby modes.
  * Both memory permissions are required and only RSP and the link change
    in addition to the control transfer.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word readLE storeLE readLE_store64)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 65536 in
/-- The linked indirect call is exactly the two-byte FF 10 form. -/
theorem callTable_decode :
    decodeAt coreAMD64EvalCheckSig 714 = some (.callTable, 2) := by decide +kernel

/-- The unprefixed memory operand at RAX decodes. The tested truncated and
extended encodings, alternate base, CALL RAX, SIB, displacement and RIP-relative
forms are excluded. The old indirect jump remains distinct. -/
theorem callTable_forms :
    decodeExact [0xff, 0x10] = some .callTable ∧
    decodeExact [0xff] = none ∧ decodeExact [0xff, 0x10, 0] = none ∧
    decodeExact [0x66, 0xff, 0x10] = none ∧ decodeExact [0x64, 0xff, 0x10] = none ∧
    decodeExact [0x48, 0xff, 0x10] = none ∧ decodeExact [0x41, 0xff, 0x10] = none ∧
    decodeExact [0x3e, 0xff, 0x10] = none ∧ decodeExact [0xff, 0x11] = none ∧
    decodeExact [0xff, 0xd0] = some (.callReg 0) ∧ decodeExact [0xff, 0x14, 0x24] = none ∧
    decodeExact [0xff, 0x50, 0] = none ∧ decodeExact [0xff, 0x90, 0, 0, 0, 0] = none ∧
    decodeExact [0xff, 0x15, 0, 0, 0, 0] = none ∧
    decodeExact [0xff, 0x20] = some (.jmpMem (.mem false (some 0) none 0 0)) :=
  by decide +kernel

/-- A checked indirect call needs both a readable target word at RAX
and a writable eight-byte slot below the old stack pointer. -/
theorem callTable_allowed (p : Permissions) (s : State) :
    Allowed p s 2 .callTable ↔
      UserSpan p.readable (s.regs 0) 8 ∧ UserSpan p.writable (s.regs 4 - 8) 8 :=
  Iff.rfl

/-- The transfer uses the pre-call target word and pushes the two-byte
continuation, preserving all flags and every non-stack register. -/
theorem callTable_execute (s : State) :
    ∃ t, execute .callTable 2 s = some t ∧
      t.pc = readLE s.mem (s.regs 0) 8 ∧ t.fsBase = s.fsBase ∧
      t.regs 4 = s.regs 4 - 8 ∧ (∀ i, i ≠ 4 → t.regs i = s.regs i) ∧
      t.flags = s.flags ∧ t.directionFlag = s.directionFlag ∧
      t.mem = storeLE 8 s.mem (s.regs 4 - 8) (s.pc + 2) ∧
      readLE t.mem (t.regs 4) 8 = s.pc + 2 := by
  refine ⟨_, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, readLE_store64 ..⟩
  intro i hi
  simp only [put_apply, ite_eq_right hi]

end BtcLean.Impl.ISA.X86
