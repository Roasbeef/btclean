import BtcLean.Impl.ISA.X86.Direction
import BtcLean.Impl.ISA.CoreSignatureImages
import Std.Tactic.BVDecide

/-!
  # The last padding check in strict x86-64 signature encoding

  The second INTEGER may start with zero. If it has another byte,
  that byte must have its high bit set to justify the leading zero.
  SHR DL,7 computes this bit while keeping the rest of RDX intact.

  Checked claims:
  * The strict encoding helper uses the three-byte shift at +225.
  * The decoder excludes adjacent forms and incomplete or extended slices.
  * The checked instruction preserves memory and all high register bits.
  * As for the other shifts, only the zero flag is tracked.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 65536

/-- The pinned DER helper extracts the most significant bit of DL at +225. -/
theorem shrDl7_decode :
    decodeAt coreAMD64IsValidSignatureEncoding 225 = some (.shrDl7, 3) := by
  decide +kernel

/-- Only the measured byte shift is added. The EDX shift stays distinct.
Other immediate counts, registers, a memory operand, prefixed forms,
truncation and trailing bytes fail the exact decoder. -/
theorem shrDl7_forms :
    decodeExact [0xc0, 0xea, 7] = some .shrDl7 ∧
    decodeExact [0xc1, 0xea, 0x13] = some .shrEdx19 ∧
    decodeExact [0xc0, 0xea, 6] = none ∧
    decodeExact [0xc0, 0xea, 8] = none ∧
    decodeExact [0xc0, 0xe9, 7] = none ∧
    decodeExact [0xc0, 0xee, 7] = none ∧
    decodeExact [0xc0, 0x2a, 7] = none ∧
    decodeExact [0x40, 0xc0, 0xea, 7] = none ∧
    decodeExact [0x41, 0xc0, 0xea, 7] = none ∧
    decodeExact [0xc0, 0xea] = none ∧
    decodeExact [0xc0, 0xea, 7, 0] = none := by
  decide +kernel

/-- The low byte becomes the high bit of DL and all 56 higher bits stay intact. -/
theorem shrDl7_byte (v : Word) :
    let bit := (v.truncate 8 >>> 7).zeroExtend 64
    let next := (v &&& -256) ||| bit
    next >>> 8 = v >>> 8 ∧ next.truncate 8 = if v.getLsbD 7 then 1 else 0 := by
  bv_decide

/-- A byte shift changes only DL, the instruction pointer and condition codes.
Only the zero test is available from the shifted low byte. -/
theorem shrDl7_execute (s : State) :
    let bit := ((s.regs 2).truncate 8 >>> 7).zeroExtend 64
    execute .shrDl7 3 s = some {s with
      pc := s.pc + 3
      regs := put s.regs 2 ((s.regs 2 &&& -256) ||| bit)
      flags := .shift bit} ∧
    (Flags.shift bit).test 4 = some (bit == 0) ∧
    (Flags.shift bit).test 8 = none ∧ (Flags.shift bit).test 2 = none :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The mapped instruction takes a checked step to the actual jump at +228. -/
theorem shrDl7_checked {p : Permissions} {m : Memory} (r : Nat → Word) (f : Flags) (fs : Word)
    (code : Mapped coreAMD64IsValidSignatureEncodingBase coreAMD64IsValidSignatureEncoding m)
    (ex : UserSpan p.executable coreAMD64IsValidSignatureEncodingBase
      coreAMD64IsValidSignatureEncoding.size) :
    let b := coreAMD64IsValidSignatureEncodingBase
    let bit := ((r 2).truncate 8 >>> 7).zeroExtend 64
    CheckedStep p ⟨b + 225, r, f, m, fs⟩
      ⟨b + 228, put r 2 ((r 2 &&& -256) ||| bit), .shift bit, m, fs⟩ := by
  refine checked_of_decodeAt code ex shrDl7_decode True.intro (shrDl7_execute _).1 ?_
  dsimp only
  decide

end BtcLean.Impl.ISA.X86
