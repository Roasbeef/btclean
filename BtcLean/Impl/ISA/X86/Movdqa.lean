import BtcLean.Impl.ISA.CoreHashImages
import BtcLean.Impl.ISA.X86.Access

/-!
  # Aligned RIP-relative MOVDQA loads on x86-64

  The two hash constructors load initial state words from read-only
  memory. Their legacy SSE form has a signed four-byte displacement
  measured from the end of the instruction. These claims cover
  RIP-relative loads without REX.

  Checked claims:
  * The three linked instructions address the pinned initial words.
  * Register and RAX sources, extra prefixes and truncated loads fail.
  * An aligned source with sixteen readable bytes supplies both XMM
    words. An unaligned load has no modeled successor.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 65536 in
/-- The two SHA-256 loads and the first RIPEMD-160 load address
eight SHA-256 words and the first four RIPEMD-160 words. -/
theorem movdqa_decode :
    decodeAt coreAMD64Sha256Ctor 8 = some (.movdqaRip 0 0x43ec50, 8) ∧
    decodeAt coreAMD64Sha256Ctor 43 = some (.movdqaRip 0 0x43ec3d, 8) ∧
    decodeAt coreAMD64Ripemd160Ctor 8 = some (.movdqaRip 0 0x4495e0, 8) ∧
    coreAMD64Sha256CtorBase + 8 + 8 + 0x43ec50 = coreAMD64Sha256IVBase ∧
    coreAMD64Sha256CtorBase + 43 + 8 + 0x43ec3d = coreAMD64Sha256IVBase + 16 ∧
    coreAMD64Ripemd160CtorBase + 8 + 8 + 0x4495e0 = coreAMD64Ripemd160IVBase :=
  by decide +kernel

/-- A negative displacement and destination XMM7 are supported. A register
source is an instruction of its own. RAX-base, duplicate-prefix, CS, REX and
truncated forms fail. -/
theorem movdqa_forms :
    decodeExact [0x66, 0x0f, 0x6f, 0x3d, 0xf0, 0xff, 0xff, 0xff] =
      some (.movdqaRip 7 (-16)) ∧
    decodeExact [0x66, 0x0f, 0x6f, 0xc0] = some (.movdqaReg 0 0) ∧
    decodeExact [0x66, 0x0f, 0x6f, 0x00] = none ∧
    decodeExact [0x66, 0x66, 0x0f, 0x6f, 0x05, 0, 0, 0, 0] = none ∧
    decodeExact [0x66, 0x2e, 0x0f, 0x6f, 0x05, 0, 0, 0, 0] = none ∧
    decodeExact [0x66, 0x44, 0x0f, 0x6f, 0x05, 0, 0, 0, 0] = none ∧
    decodeExact [0x66, 0x0f, 0x6f, 0x05, 0, 0, 0] = none :=
  by decide +kernel

variable {s : State} {p : Permissions} {n d : Nat} {disp : Word}

/-- Alignment and read permission cover the complete 16-byte operand. -/
theorem movdqa_access :
    Allowed p s n (.movdqaRip d disp) ↔
      let src := s.pc + BitVec.ofNat 64 n + disp
      src.toNat % 16 = 0 ∧ UserSpan p.readable src 16 := by
  rfl

/-- A misaligned MOVDQA cannot reach an architectural successor. -/
theorem movdqa_unaligned (d : Nat)
    (bad : (s.pc + BitVec.ofNat 64 n + disp).toNat % 16 ≠ 0) :
    execute (.movdqaRip d disp) n s = none := by
  simp only [execute, ite_eq_right bad]

/-- The two halves of the aligned XMM load are the little-endian
memory words in order. Every other register and all flags survive. -/
theorem movdqa_load (reg : d < 8) (ok : Allowed p s n (.movdqaRip d disp)) :
    let next := s.pc + BitVec.ofNat 64 n
    let src := next + disp
    ∃ t, execute (.movdqaRip d disp) n s = some t ∧ t.pc = next ∧
      t.regs (16 + 2 * d) = readLE s.mem src 8 ∧
      t.regs (17 + 2 * d) = readLE s.mem (src + 8) 8 ∧
      (∀ i, i ≠ 16 + 2 * d → i ≠ 17 + 2 * d → t.regs i = s.regs i) ∧
      t.mem = s.mem ∧ t.flags = s.flags ∧ t.directionFlag = s.directionFlag ∧
      t.fsBase = s.fsBase := by
  have aligned := (movdqa_access.mp ok).1
  simp only [execute, ite_eq_left aligned]
  refine ⟨_, rfl, rfl, ?_, ?_, ?_, rfl, rfl, ?_, rfl⟩
  · simp [put]
  · simp [put]
  · intro i lo hi
    simp [put, lo, hi]
  have lo : dfSlot ≠ 16 + 2 * d := by unfold dfSlot; omega
  have hi : dfSlot ≠ 17 + 2 * d := by unfold dfSlot; omega
  simp only [State.directionFlag, put, ite_eq_right hi, ite_eq_right lo]

end BtcLean.Impl.ISA.X86
