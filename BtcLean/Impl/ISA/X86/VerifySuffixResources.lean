import BtcLean.Impl.ISA.X86.VerifyFullUnlock
import BtcLean.Impl.ISA.X86.VerifySuffixRuntime

/-!
  # Allocations for a full-length unlocking script

  The script overlay changes the argument header and the read-only
  bytes at 0x14000. The initial pool counter, copy and allocation
  helpers, caller frame and destructor code lie outside that overlay.

  Checked claims:
  * Both interpreter and caller retain the loaded code and live regions.
  * The allocation counter starts at zero with the copy import resolved.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.Full

open BtcLean.Impl.Btcd.RiscV (Word)
open Core.FullUnlock (keep span)
open VerifyWitness (sp low)
open KeyHash (flagRegisters)
open SpendImages EvalImages

set_option maxRecDepth 65536

variable [supplied : Core.CallerMemory (BitVec 64)] {sig pk : List UInt8}
  (short : sig.length ≤ 10000) (small : pk.length ≤ 10000)

include short small

/-- The loaded helpers, caller frame and release routine remain available
after the full script is installed, for any consensus flag word. -/
theorem resources (flags : Script.Flags) :
    Zero permissions live live (memory sig pk) 0 sp low 0x6000 0xc0ffee (flagRegisters flags) := by
  have h := (Split.caller (sig := []) small).1
  have same := keep (Split.memory [] pk) short
  have c := h.copy
  have copy : Eval.Copy.Resources permissions live (memory sig pk)
      (coreAMD64EvalScriptBase + 1094) sp low (sp + 1984) 0x6000 0xc0ffee :=
    { c with
      code := ⟨c.code.span, c.code.apart, same.mapped (span (by decide +kernel)) c.code.mapped⟩
      alloc := ⟨c.alloc.span, c.alloc.apart, same.mapped (span (by decide +kernel)) c.alloc.mapped⟩
      key := ⟨c.key.1, c.key.2.1, (same.read (span (by decide))).trans c.key.2.2.1, c.key.2.2.2⟩ }
  exact ⟨copy, h.image, ⟨same.mapped (span (by decide +kernel)) h.text.1, h.text.2⟩,
    h.subset, ⟨same.mapped (span (by decide +kernel)) h.release.1, h.release.2⟩,
    h.frame, h.active, h.key, h.status⟩

/-- The full script preserves the initial allocation count and import slot. -/
theorem supply : Supply (memory sig pk) 0 := by
  obtain ⟨idx, mapped, exec, access, slot, canonical⟩ := Split.supply (sig := []) small
  have same := keep (Split.memory [] pk) short
  refine ⟨?_, same.mapped (span (by decide +kernel)) mapped, exec, access,
    (same.read (span (by decide))).trans slot, canonical⟩
  rw [issued, memory, same.read (span (by decide))]
  exact idx

end BtcLean.Impl.ISA.X86.Verify.SequencePool.Full
