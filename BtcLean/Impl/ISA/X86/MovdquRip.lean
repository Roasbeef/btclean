import BtcLean.Impl.ISA.X86.Direction
import BtcLean.Impl.ISA.CoreHashImages
import BtcLean.Impl.ISA.CoreSignatureImages

/-!
  # RIP-relative MOVDQU in the x86-64 missing-output handler

  The two unaligned loads address adjacent halves of uint256::ONE.
  Each displacement is relative to the end of its own instruction.
  The existing aligned MOVDQA opcode still checks alignment.

  Checked claims:
  * Both unaligned loads decode with an instruction length of eight bytes.
  * The effective addresses select the two halves of the pinned constant.
  * Each transfer needs all sixteen readable bytes and leaves memory unchanged.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 65536 in
/-- The two linked loads select XMM5 and XMM6 and their respective displacements. -/
theorem movdquRip_decode :
    decodeAt coreAMD64SignatureHash 2148 = some (.movdqu 5 (.rip 0x455294), 8) ∧
    decodeAt coreAMD64SignatureHash 2156 = some (.movdqu 6 (.rip 0x45529c), 8) :=
  by decide +kernel

/-- The two post-instruction addresses and their displacements point
to consecutive halves of the pinned 32-byte integer one. -/
theorem movdquRip_targets :
    coreAMD64SignatureHashBase + 2148 + 8 + 0x455294 = coreAMD64LegacyOneBase ∧
    coreAMD64SignatureHashBase + 2156 + 8 + 0x45529c = coreAMD64LegacyOneBase + 16 ∧
    coreAMD64LegacyOne.size = 32 :=
  by decide +kernel

/-- RIP displacements are signed and require four bytes. A register
source, truncated operand and extra byte fail. Aligned and based
loads retain their distinct interpretations. -/
theorem movdquRip_forms :
    decodeExact [0xf3, 0x0f, 0x6f, 0x2d, 0x94, 0x52, 0x45, 0] =
      some (.movdqu 5 (.rip 0x455294)) ∧
    decodeExact [0xf3, 0x44, 0x0f, 0x6f, 0x35, 0xff, 0xff, 0xff, 0xff] =
      some (.movdqu 14 (.rip 0xffffffffffffffff)) ∧
    decodeExact [0xf3, 0x0f, 0x6f, 0x05, 0, 0, 0, 0x80] =
      some (.movdqu 0 (.rip 0xffffffff80000000)) ∧
    decodeExact [0xf3, 0x0f, 0x6f, 0xc0] = none ∧
    decodeExact [0xf3, 0x0f, 0x6f, 0x2d, 0, 0, 0] = none ∧
    decodeExact [0xf3, 0x0f, 0x6f, 0x2d, 0, 0, 0, 0, 0] = none ∧
    decodeExact [0x66, 0x0f, 0x6f, 0x2d, 0, 0, 0, 0] = some (.movdqaRip 5 0) ∧
    decodeExact [0xf3, 0x0f, 0x6f, 0x5d, 0] =
      some (.movdqu 3 (.mem false (some 5) none 0 0)) :=
  by decide +kernel

/-- The complete sixteen-byte unaligned access starts at the
next instruction address plus the signed displacement. -/
theorem movdquRip_allowed (p : Permissions) (s : State) (n d : Nat) (disp : Word) :
    Allowed p s n (.movdqu d (.rip disp)) ↔
      UserSpan p.readable (s.pc + BitVec.ofNat 64 n + disp) 16 :=
  Iff.rfl

/-- The low and high halves receive two consecutive words. No other
register slot, memory byte or arithmetic flag changes. -/
theorem movdquRip_step (s : State) (n d : Nat) (disp : Word) :
    let next := s.pc + BitVec.ofNat 64 n
    let src := next + disp
    let low := put s.regs (16 + 2 * d) (readLE s.mem src 8)
    execute (.movdqu d (.rip disp)) n s =
      some { s with pc := next, regs := put low (17 + 2 * d) (readLE s.mem (src + 8) 8) } :=
  rfl

end BtcLean.Impl.ISA.X86
