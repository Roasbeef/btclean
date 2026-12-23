import BtcLean.Impl.ISA.RV64.VerifyFullUnlock
import BtcLean.Impl.ISA.RV64.VerifyUnlockFlagSetup

/-!
  # RV64 payload helpers with the full unlocking script

  Checked claims:
  * Installing the external script preserves the loaded copy helper,
    allocator, deletion service and growth table.
  * Bulk transfers use the original resolved memmove slot.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Full

open BtcLean.Impl.Btcd.RiscV
open SpendImages EvalImages Verify
open Core.FullUnlock (src install keep span)
open VerifyWitness (sp low fill away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (regs live frames access readable kept)
open Flagged (registers)
open BtcLean.Script (Flags)
open Tokenizer (word)

set_option maxRecDepth 65536

variable [supplied : Core.CallerMemory (BitVec 64)] {sig pk : List UInt8}
variable (short : sig.length ≤ 10000) (small : pk.length ≤ 10000)
include short small

/-- The first insertion has the whole stack helper, allocator,
guard pointer, size constants and initialized canary. -/
theorem suffixResources (flags : Flags) :
    Zero permissions live live (memory sig pk) 0 sp 0x6028 0xc0ffee (registers flags) := by
  have h := Flagged.resources flags [] small
  have c := h.copy
  have same := keep (VerifySplitFixture.memory [] pk) short
  exact { h with
    release := ⟨same.mapped (span (by decide +kernel)) h.release.1, h.release.2⟩
    copy := { c with
      code := { c.code with mapped := same.mapped (span (by decide +kernel)) c.code.mapped }
      alloc := { c.alloc with mapped := same.mapped (span (by decide +kernel)) c.alloc.mapped }
      cell := ⟨c.cell.1, (same.read (span (by decide))).trans c.cell.2.1, c.cell.2.2⟩
      inv := ⟨same.mapped (span (by decide +kernel)) c.inv.1, c.inv.2⟩
      maximum := ⟨same.mapped (span (by decide +kernel)) c.maximum.1, c.maximum.2⟩
      key := ⟨c.key.1, c.key.2.1, (same.read (span (by decide))).trans c.key.2.2.1,
        c.key.2.2.2⟩ } }

/-- The table needed to grow the occupied array is still mapped. -/
theorem suffixTables : PairTables permissions live (memory sig pk) 0 sp (regs 15) := by
  have h := VerifySplitFixture.tables (sig := []) small
  have same := keep (VerifySplitFixture.memory [] pk) short
  exact ⟨{ h.1 with mapped := same.mapped (span (by decide +kernel)) h.1.mapped }, h.2⟩

/-- Multi-byte stack growth may use the original resolved memmove import. -/
theorem suffixLibrary (n : Nat) :
    PairLibrary permissions live 0 0x5300 sp (regs 15) (memory sig pk) n := by
  intro big
  obtain ⟨⟨image, ex, slot, target, bit⟩, more⟩ :=
    VerifySplitFixture.library (sig := []) small n big
  have same := keep (VerifySplitFixture.memory [] pk) short
  exact ⟨⟨same.mapped (span (by decide +kernel)) image, ex, slot,
    (same.read (span (by decide))).trans target, bit⟩, more⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Full
