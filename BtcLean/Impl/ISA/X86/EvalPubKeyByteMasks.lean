import BtcLean.Impl.ISA.X86.Direction
import BtcLean.Impl.ISA.CoreSignatureImages
import Std.Tactic.BVDecide

/-!
  # The x86-64 byte tests for short INTEGER copies

  The count in DL or SIL selects the four-byte stores. AL still
  has the original length when the parser tests the two-byte bit.
  The receiver registers retain all bits above their low bytes.

  Checked claims:
  * The four measured sites select exactly the required operations.
  * The restrictions distinguish SIL from the high legacy byte.
  * Only the selected byte and logical flags change at either AND.
  * The two tests update only flags. None of these sites accesses data.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 65536

/-- The left and right copies each mask their own low count byte
and test the preserved low byte of the original length. -/
theorem derMask_decode :
    decodeAt coreAMD64ParseDerLax 723 = some (.andByte4 false, 3) ∧
    decodeAt coreAMD64ParseDerLax 820 = some (.andByte4 true, 4) ∧
    decodeAt coreAMD64ParseDerLax 742 = some (.testRegMask 0 false 2, 2) ∧
    decodeAt coreAMD64ParseDerLax 840 = some (.testRegMask 0 false 2, 2) := by
  decide +kernel

/-- The decoder requires DL or REX-prefixed SIL with immediate four,
or AL with immediate two or four. The high-byte, memory, other immediate and
incomplete or trailing forms are excluded. -/
theorem derMask_forms :
    decodeExact [0x80, 0xe2, 4] = some (.andByte4 false) ∧
    decodeExact [0x40, 0x80, 0xe6, 4] = some (.andByte4 true) ∧
    decodeExact [0xa8, 2] = some (.testRegMask 0 false 2) ∧
    decodeExact [0xa8, 4] = some (.testRegMask 0 false 4) ∧
    decodeExact [0x80, 0xe6, 4] = none ∧
    decodeExact [0x40, 0x80, 0xe2, 4] = none ∧
    decodeExact [0x41, 0x80, 0xe6, 4] = none ∧
    decodeExact [0x80, 0x22, 4] = none ∧
    decodeExact [0x80, 0xe2, 2] = none ∧
    decodeExact [0x40, 0x80, 0xe6, 8] = none ∧
    decodeExact [0xa8, 8] = none ∧
    decodeExact [0x80, 0xe2] = none ∧
    decodeExact [0x40, 0x80, 0xe6] = none ∧
    decodeExact [0xa8] = none ∧
    decodeExact [0x80, 0xe2, 4, 0] = none ∧
    decodeExact [0x40, 0x80, 0xe6, 4, 0] = none ∧
    decodeExact [0xa8, 2, 0] = none := by
  decide +kernel

/-- The byte mask preserves all 56 high bits and keeps exactly bit
two in the low byte. Its flag operand has the same signed byte value. -/
theorem derMask_bytes (v : Word) :
    let next := (v &&& -256) ||| (v &&& 4)
    next >>> 8 = v >>> 8 ∧ next.truncate 8 = (v.truncate 8 &&& 4) ∧
      v &&& 4 = (v.truncate 8 &&& 4).signExtend 64 := by
  bv_decide

/-- Both immediate AND forms write a single low register byte and
produce the flags of that masked byte. The accumulator test leaves
the full register file unchanged. -/
theorem derMask_execute (s : State) :
    execute (.andByte4 false) 3 s = some {s with
      pc := s.pc + 3
      regs := put s.regs 2 ((s.regs 2 &&& -256) ||| (s.regs 2 &&& 4))
      flags := .logic false (s.regs 2 &&& 4)} ∧
    execute (.andByte4 true) 4 s = some {s with
      pc := s.pc + 4
      regs := put s.regs 6 ((s.regs 6 &&& -256) ||| (s.regs 6 &&& 4))
      flags := .logic false (s.regs 6 &&& 4)} ∧
    execute (.testRegMask 0 false 2) 2 s = some {s with
      pc := s.pc + 2
      flags := .logic false (((s.regs 0).truncate 8 &&& 2).signExtend 64)} :=
  ⟨rfl, rfl, rfl⟩

/-- Each measured mask and test advances to its actual branch, with
no data permission beyond the executable mapping. -/
theorem derMask_checked {p : Permissions} {m : Memory} (r : Nat → Word) (f : Flags) (fs : Word)
    (code : Mapped coreAMD64ParseDerLaxBase coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable coreAMD64ParseDerLaxBase coreAMD64ParseDerLax.size) :
    let b := coreAMD64ParseDerLaxBase
    let test := Flags.logic false (((r 0).truncate 8 &&& 2).signExtend 64)
    CheckedStep p ⟨b + 723, r, f, m, fs⟩
      ⟨b + 726, put r 2 ((r 2 &&& -256) ||| (r 2 &&& 4)), .logic false (r 2 &&& 4), m, fs⟩ ∧
    CheckedStep p ⟨b + 820, r, f, m, fs⟩
      ⟨b + 824, put r 6 ((r 6 &&& -256) ||| (r 6 &&& 4)), .logic false (r 6 &&& 4), m, fs⟩ ∧
    CheckedStep p ⟨b + 742, r, f, m, fs⟩ ⟨b + 744, r, test, m, fs⟩ ∧
    CheckedStep p ⟨b + 840, r, f, m, fs⟩ ⟨b + 842, r, test, m, fs⟩ := by
  obtain ⟨left, right, low, high⟩ := derMask_decode
  refine ⟨checked_of_decodeAt code ex left True.intro (derMask_execute _).1 ?_,
    checked_of_decodeAt code ex right True.intro (derMask_execute _).2.1 ?_,
    checked_of_decodeAt code ex low True.intro (derMask_execute _).2.2 ?_,
    checked_of_decodeAt code ex high True.intro (derMask_execute _).2.2 ?_⟩
  all_goals (dsimp only; decide)

end BtcLean.Impl.ISA.X86
