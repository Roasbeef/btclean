import BtcLean.Impl.ISA.RV64.VerifySplitFixtureScripts
import BtcLean.Impl.ISA.RV64.VerifySequenceFixtureStack
import BtcLean.Impl.ISA.RV64.VerifyLegacy

/-!
  # RV64 copy, growth and release services for two scripts

  The caller retains both stack reservations, the initialized
  guard records and the library slots. Both interpreter calls
  use the same resolved memmove target for multi-byte payloads.

  Checked claims:
  * Both template predicates and sized delete remain mapped.
  * The first insertion and later growth have their original
    helper images, size checks and live heap regions.
  * A multi-byte unlocking copy receives the pool's real response.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open Core.SplitScript (src install apart)
open Verify
open VerifyWitness (sp low fill away)
open VerifySequencePool (permissions respond)
open VerifySequenceFixture (regs live kept outside readable access)
open Tokenizer (word)

set_option maxRecDepth 32768

variable {sig pk : List UInt8}

variable (small : pk.length ≤ 10000)
include small

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The flags remain clear. The linked predicates and sized delete
survive the unlocking page replacement for any selected witness. -/
theorem suffix (witness : List (List UInt8)) :
    Suffix permissions live live (memory sig pk) 0 sp low 0x6028 regs .none witness := by
  have h := VerifySequenceFixture.suffix small witness
  have same := Core.SplitScript.frame (VerifySequenceFixture.memory pk) sig
  exact { h with
    p2sh := ⟨same.mapped (apart (by decide +kernel)) h.p2sh.1, h.p2sh.2⟩
    program := ⟨same.mapped (apart (by decide +kernel)) h.program.1, h.program.2⟩
    release := ⟨same.mapped (apart (by decide +kernel)) h.release.1, h.release.2⟩
    vector := fun on => by cases on }

/-- The two verifier calls retain their original fill stub and
slot, static guards, canary, live caller fields and delete target. -/
theorem legacy : Legacy permissions live live (memory sig pk) 0 sp low 0x6028 regs := by
  have h := suffix (sig := sig) small []
  refine ⟨h.subset, kept (by decide +kernel), stub.1,
    ⟨kept (by decide), away (by decide), outside (by decide)⟩, kept (by decide +kernel),
    ?_, h.cell, h.key.1, h.length, h.frame.1, h.frame.2, h.release⟩
  intro off member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl <;>
    exact ⟨kept (by decide), away (by decide), outside (by decide)⟩

/-- The first insertion has the whole stack helper, allocator,
guard pointer, size constants and initialized canary. -/
theorem copy : Zero permissions live live (memory sig pk) 0 sp 0x6028 0xc0ffee regs := by
  have h := VerifySequenceFixture.copy small
  have c := h.copy
  have same := Core.SplitScript.frame (VerifySequenceFixture.memory pk) sig
  exact { h with
    release := (suffix small []).release
    copy := { c with
      code := { c.code with mapped := same.mapped (apart (by decide +kernel)) c.code.mapped }
      alloc := { c.alloc with mapped := same.mapped (apart (by decide +kernel)) c.alloc.mapped }
      cell := ⟨c.cell.1, (same _ _ (apart (by decide))).trans c.cell.2.1, c.cell.2.2⟩
      inv := ⟨same.mapped (apart (by decide +kernel)) c.inv.1, c.inv.2⟩
      maximum := ⟨same.mapped (apart (by decide +kernel)) c.maximum.1, c.maximum.2⟩
      key := ⟨c.key.1, c.key.2.1, (same _ _ (apart (by decide))).trans c.key.2.2.1,
        c.key.2.2.2⟩ } }

/-- The table needed to grow the occupied array is still mapped. -/
theorem tables : PairTables permissions live (memory sig pk) 0 sp (regs 15) := by
  have h := VerifySequenceFixture.tables small
  have same := Core.SplitScript.frame (VerifySequenceFixture.memory pk) sig
  exact ⟨{ h.1 with mapped := same.mapped (apart (by decide +kernel)) h.1.mapped }, h.2⟩

/-- Multi-byte stack growth may use the original resolved memmove import. -/
theorem library (n : Nat) :
    PairLibrary permissions live 0 0x5300 sp (regs 15) (memory sig pk) n := by
  intro big
  obtain ⟨⟨image, ex, slot, target, bit⟩, more⟩ := VerifySequenceFixture.library small n big
  have same := Core.SplitScript.frame (VerifySequenceFixture.memory pk) sig
  exact ⟨⟨same.mapped (apart (by decide +kernel)) image, ex, slot,
    (same _ _ (apart (by decide))).trans target, bit⟩, more⟩

/-- The same stub and service handle multi-byte unlocking copies
with both the fresh reader and the header protected. -/
theorem pushLibrary (n : Nat) :
    PushLibrary permissions live respond 0 0x5300 sp (regs 15) (memory sig pk) n := by
  intro big
  obtain ⟨resolved, text, clear, slot, outside, gap⟩ := library (sig := sig) small n big
  exact ⟨resolved, text, clear, slot, outside, gap, fun _ _ _ _ => VerifySequencePool.moves _⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture
