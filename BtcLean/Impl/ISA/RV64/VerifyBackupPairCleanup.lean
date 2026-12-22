import BtcLean.Impl.ISA.RV64.VerifyBackupUnwind
import BtcLean.Impl.ISA.RV64.VerifyStackFinish
import BtcLean.Impl.ISA.RV64.VerifySequenceFixtureRelease

/-!
  # Releasing both operands after a failed RV64 signature operation

  The operation failed before consuming either operand. The caller frees
  both payloads and the four-slot backing array, including when a saved
  P2SH copy has already been released.

  Checked claims:
  * The active stack release includes both operands and the allocated capacity.
  * The checked return preserves the caller's bytes and reports zero.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.SpendImages
open VerifyWitness (sp away)
open VerifySequencePool (permissions respond)
open VerifySequenceFixture (live)
open Verify
open BtcLean.Script (Flags)

set_option maxRecDepth 65536

variable {s t u v w z out call reply result : State}
  {sig hash left right : List UInt8} {flags : Flags}
  {array ptr address fresh : Word}

open KeyHash (HandlerHistory Decided AfterPair)
open Core.SequencePool (headers)
open VerifySequenceFixture (kept releases)
open Tokenizer (Keeps)

open Eval.Payload.Sequence (Store)
open Core.SequencePool (reader)
open Core.StackItems (withRegion restrictFresh regionSpan)

/-- An intact two-item stack can be released at either destructor entry.
The return restores the original registers and reports failure. -/
theorem finishPair
    (env : Cleanup permissions live coreRV64VerifyScriptBase sp 0x6028 0xc0ffee
      (registers flags) s.mem)
    (entry : MainEntry coreRV64VerifyScriptBase s)
    (leave : Leaving (registers flags) sp 0x6028 0 s.regs)
    (stack : Store permissions live s.mem (sp + 56) [(ptr, left), (address, right)]
      array 4 (reader 20) 20) :
    ∃ back, StackDeleted permissions live respond coreRV64VerifyScriptBase sp array 4
        [(ptr, left), (address, right)] s back ∧
      Returns permissions back (fun t => t.pc = registers flags 1 ∧
        GetOp.Restored (registers flags) t.regs ∧ t.regs 10 = 0 ∧ Keeps live s.mem t.mem) := by
  obtain ⟨items, owned, slots⟩ := stack.contents
  have fit := slots.2.2.2.1
  have pending : Pending permissions (withRegion live array (24 * 4)) s.mem
      array [(ptr, left), (address, right)] :=
    ⟨owned.extended slots, items, by have := slots.2.2.1; omega,
      by simp; omega, by simpa using slots.1.2.1.field 0 48 (by decide),
      by simpa using (regionSpan live fit.le).field 0 48 (by decide)⟩
  have head := stack.header
  have cap := head.2.2
  rw [BitVec.add_assoc] at cap
  exact pending.finish env ⟨head.1, cap⟩ (restrictFresh slots (fun _ hx => .inl hx))
    (pending.firstFrom env entry leave head pending.access.2.2) (releases _ _ _ _)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
