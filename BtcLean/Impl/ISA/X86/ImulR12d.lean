import BtcLean.Impl.ISA.X86.Direction
import BtcLean.Impl.ISA.CoreSignatureImages

/-!
  # Immediate multiplication in Core's output count

  The 40-byte output stride has factors eight and five. Once the shift
  removes the factor eight, the low 32 bits of a product recover the
  count. The next flag consumer follows a separate test of R12D.

  Checked claims:
  * The measured instruction multiplies R12D by the decoded immediate.
  * The decoder requires the selected registers, width and four immediate bytes.
  * The result clears the high half of R12 and leaves every other register intact.
  * The linked step needs execute permission and no data access.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 65536 in
/-- The seven bytes at SignatureHash +1911 multiply R12D by the
inverse of five modulo 2^32. -/
theorem imulR12d_decode :
    decodeAt coreAMD64SignatureHash 1911 = some (.imulR12d 0xcccccccd, 7) := by
  decide +kernel

/-- Changing the immediate changes the product operand. A different
register, memory form, width, missing byte or trailing byte fails to decode. -/
theorem imulR12d_forms :
    decodeExact [0x45, 0x69, 0xe4, 0xcd, 0xcc, 0xcc, 0xcc] = some (.imulR12d 0xcccccccd) ∧
    decodeExact [0x45, 0x69, 0xe4, 1, 2, 3, 4] = some (.imulR12d 0x04030201) ∧
    decodeExact [0x45, 0x69, 0xe5, 1, 2, 3, 4] = none ∧
    decodeExact [0x45, 0x69, 0xec, 1, 2, 3, 4] = none ∧
    decodeExact [0x45, 0x69, 0x20, 1, 2, 3, 4] = none ∧
    decodeExact [0x4d, 0x69, 0xe4, 1, 2, 3, 4] = none ∧
    decodeExact [0x45, 0x69, 0xe4, 1, 2, 3] = none ∧
    decodeExact [0x45, 0x69, 0xe4, 1, 2, 3, 4, 5] = none := by decide +kernel

/-- The register update takes the low 32 bits of the product and
zero-extends them. The model discards the arithmetic flags. -/
theorem imulR12d_execute (s : State) (imm : BitVec 32) :
    execute (.imulR12d imm) 7 s = some {s with
      pc := s.pc + 7
      regs := put s.regs 12 (((s.regs 12).truncate 32 * imm).zeroExtend 64)
      flags := .unknown} := rfl

/-- The linked multiplication advances directly to +1918 without a data access. -/
theorem imulR12d_checked {p : Permissions} {m : Memory} (r : Nat → Word) (f : Flags) (fs : Word)
    (code : Mapped coreAMD64SignatureHashBase coreAMD64SignatureHash m)
    (ex : UserSpan p.executable coreAMD64SignatureHashBase coreAMD64SignatureHash.size) :
    CheckedStep p ⟨coreAMD64SignatureHashBase + 1911, r, f, m, fs⟩
      ⟨coreAMD64SignatureHashBase + 1918,
        put r 12 (((r 12).truncate 32 * 0xcccccccd).zeroExtend 64), .unknown, m, fs⟩ :=
  checked_of_decodeAt code ex imulR12d_decode True.intro
    (imulR12d_execute _ _) (show (coreAMD64SignatureHashBase + 1918).toNat < 2 ^ 47 by decide)

end BtcLean.Impl.ISA.X86
