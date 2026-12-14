import BtcLean.Impl.ISA.RV64.VerifySequenceFixtureWitnessMemory

/-!
  # The RV64 witness check and stack resources

  The selected witness supplies a protected pair of cursors. All
  other caller resources survive by separation from the header.

  Checked claims:
  * The cursor test recovers emptiness and the flag bits agree.
  * Both insertion paths and the resolved memmove target remain available.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySequenceFixture.Witness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open Core.SequenceWitness (install cursors flags apart)
open Verify
open VerifyWitness (sp low fill away)
open VerifySequencePool (permissions respond fills)
open Tokenizer (word)

set_option maxRecDepth 32768

variable {bytes : List UInt8} {empty : Bool}

/-- The two protected pointers read by the verifier agree exactly
when the selected witness is empty. -/
theorem vector : Protected live sp low (regs 15) (selected 0 regs) 16 ∧
    WitnessView permissions (memory bytes empty) (selected 0 regs) empty := by
  change Protected live sp low (regs 15) 0x4900 16 ∧
    WitnessView permissions (memory bytes empty) 0x4900 empty
  exact ⟨⟨kept (by decide), away (by decide), outside (by decide)⟩,
    readable (by decide), by decide, (cursors _ _).1⟩

variable (small : bytes.length ≤ 10000)
include small

/-- Both templates and the delete entry remain available with
P2SH and WITNESS enabled and CLEANSTACK disabled. -/
theorem suffix (witness : List (List UInt8)) :
    Suffix permissions live live (memory bytes witness.isEmpty) 0 sp low 0x6028 regs
      flags witness := by
  have h := VerifySequenceFixture.suffix small witness
  have same := Core.SequenceWitness.frame (VerifySequenceFixture.memory bytes) witness.isEmpty
  exact { h with
    p2sh := ⟨same.mapped (apart (by decide +kernel)) h.p2sh.1, h.p2sh.2⟩
    program := ⟨same.mapped (apart (by decide +kernel)) h.program.1, h.program.2⟩
    release := ⟨same.mapped (apart (by decide +kernel)) h.release.1, h.release.2⟩
    vector := fun _ => vector
    flag := rfl
    bit := rfl
    valid := fun _ => rfl
    off := rfl }

/-- The first insertion keeps its guard, helper and size constants. -/
theorem copy : Zero permissions live live (memory bytes empty) 0 sp 0x6028 0xc0ffee regs := by
  have h := VerifySequenceFixture.copy small
  have c := h.copy
  have same := Core.SequenceWitness.frame (VerifySequenceFixture.memory bytes) empty
  exact { h with
    release := ⟨same.mapped (apart (by decide +kernel)) h.release.1, h.release.2⟩
    copy := { c with
      code := { c.code with mapped := same.mapped (apart (by decide +kernel)) c.code.mapped }
      alloc := { c.alloc with mapped := same.mapped (apart (by decide +kernel)) c.alloc.mapped }
      cell := ⟨c.cell.1, (same _ _ (apart (by decide))).trans c.cell.2.1, c.cell.2.2⟩
      inv := ⟨same.mapped (apart (by decide +kernel)) c.inv.1, c.inv.2⟩
      maximum := ⟨same.mapped (apart (by decide +kernel)) c.maximum.1, c.maximum.2⟩
      key := ⟨c.key.1, c.key.2.1, (same _ _ (apart (by decide))).trans c.key.2.2.1,
        c.key.2.2.2⟩ } }

/-- The reciprocal used on growth stays mapped outside the helper frame. -/
theorem tables : PairTables permissions live (memory bytes empty) 0 sp (regs 15) := by
  have h := VerifySequenceFixture.tables small
  have same := Core.SequenceWitness.frame (VerifySequenceFixture.memory bytes) empty
  exact ⟨{ h.1 with mapped := same.mapped (apart (by decide +kernel)) h.1.mapped }, h.2⟩

/-- Bulk moves still have the original resolved stub and target. -/
theorem library (n : Nat) :
    PairLibrary permissions live 0 0x5300 sp (regs 15) (memory bytes empty) n := by
  intro big
  obtain ⟨⟨image, ex, slot, target, bit⟩, more⟩ := VerifySequenceFixture.library small n big
  have same := Core.SequenceWitness.frame (VerifySequenceFixture.memory bytes) empty
  exact ⟨⟨same.mapped (apart (by decide +kernel)) image, ex, slot,
    (same _ _ (apart (by decide))).trans target, bit⟩, more⟩

end BtcLean.Impl.ISA.RV64.VerifySequenceFixture.Witness
