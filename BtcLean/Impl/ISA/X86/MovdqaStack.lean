import BtcLean.Impl.ISA.X86.Access
import BtcLean.Impl.ISA.CoreSignatureImages

/-!
  # Aligned stack MOVDQA in FindAndDelete

  The deletion routine reads the first 16 bytes of its inline result
  with an aligned load. The following unaligned load starts at byte 12
  of the same object and uses the existing MOVDQU rule.

  Checked claims:
  * The pinned MOVDQA loads XMM1 from RSP + 80.
  * Only a plain stack base without an index or scale is added.
  * The entire source needs read permission. Misalignment blocks
    both the access check and execution.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)

/-- The first result load is aligned and the second load starts twelve
bytes later with the unaligned opcode. -/
theorem movdqaStack_decode :
    decodeAt coreAMD64FindAndDelete 1030 = some (.movdqaStack 1 80, 6) ∧
    decodeAt coreAMD64FindAndDelete 1036 =
      some (.movdqu 2 (.mem false (some 4) none 0 92), 6) :=
  by decide +kernel

/-- The stack form accepts RSP with a signed displacement. A base of RBP is
an instruction of its own. An index, nonzero scale, REX, CS and missing bytes
are rejected. -/
theorem movdqaStack_forms :
    decodeExact [0x66, 0x0f, 0x6f, 0x04, 0x24] = some (.movdqaStack 0 0) ∧
    decodeExact [0x66, 0x0f, 0x6f, 0x7c, 0x24, 0xf0] = some (.movdqaStack 7 (-16)) ∧
    decodeExact [0x66, 0x0f, 0x6f, 0x4c, 0x04, 80] = none ∧
    decodeExact [0x66, 0x0f, 0x6f, 0x4c, 0x64, 80] = none ∧
    decodeExact [0x66, 0x0f, 0x6f, 0x4c, 0x25, 80] = some (.movdqaFrame 1 80) ∧
    decodeExact [0x66, 0x44, 0x0f, 0x6f, 0x4c, 0x24, 80] = none ∧
    decodeExact [0x66, 0x2e, 0x0f, 0x6f, 0x4c, 0x24, 80] = none ∧
    decodeExact [0x66, 0x0f, 0x6f, 0x4c, 0x24] = none :=
  by decide +kernel

/-- The computed source must be aligned and readable for 16 bytes. -/
theorem movdqaStack_access (p : Permissions) (s : State) (n d : Nat) (disp : Word) :
    Allowed p s n (.movdqaStack d disp) ↔
      let src := s.regs 4 + disp
      src.toNat % 16 = 0 ∧ UserSpan p.readable src 16 :=
  Iff.rfl

/-- At an aligned address the instruction reads both halves and
advances the PC. No other register, flag or memory changes. At an
unaligned address it has no successor. -/
theorem movdqaStack_step (s : State) (n d : Nat) (disp : Word) :
    let src := s.regs 4 + disp
    let low := put s.regs (16 + 2 * d) (readLE s.mem src 8)
    execute (.movdqaStack d disp) n s =
      if src.toNat % 16 = 0 then
        some { s with
          pc := s.pc + BitVec.ofNat 64 n
          regs := put low (17 + 2 * d) (readLE s.mem (src + 8) 8) }
      else none :=
  rfl

end BtcLean.Impl.ISA.X86
