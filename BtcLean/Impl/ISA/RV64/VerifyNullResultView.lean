import BtcLean.Impl.ISA.RV64.VerifyBackupResultView
import BtcLean.Impl.ISA.RV64.VerifyNullResultExit

/-!
  # Reading the final empty vector

  Checked claims:
  * The verifier sees exactly one null item and retains the original four-slot allocation.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open Verify
open BtcLean.Script (Flags)

set_option maxRecDepth 65536

variable {s v z out : State} {hash right : List UInt8} {flags : Flags}
open BtcLean.Impl.ISA.EvalImages
variable {x : State} {empty : Bool}
open Core.SequencePool (headers)
open BtcLean.Impl.ISA.SpendImages
open VerifySequenceFixture (live)
open KeyHash (falseStack_header)
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- When the verifier sees a false result, the only element has no payload. -/
theorem NullResultExit.falseHeader
    (h : NullResultExit flags hash right s v out empty) :
    Core.Output.Header out.mem (sp + 56) (headers 4) ((headers 4) + 24) ((headers 4) + 96) ∧
    Core.Output.Header out.mem (headers 4) 0 0 0 ∧
    Core.Heap.Fresh live permissions.readable permissions.writable 0 0 (headers 4) 96 := by
  obtain ⟨z, _, _, depth, _⟩ := h.path
  obtain ⟨head, slot⟩ := falseStack_header depth.start.active.store.header
  have frame : DisjointRead 0x4000 4 (sp + 56) 24 := away (by decide)
  have buffer : DisjointRead 0x4000 4 (headers 4) 24 := away (by decide)
  rw [h.mem, resultStack, ite_eq_right (by decide)]
  exact ⟨head.after fun i hi => (frame.field i 8 hi).read_store ..,
    slot.after fun i hi => (buffer.field i 8 hi).read_store ..,
    Eval.Payload.freshPrior depth.start.active.store.contents.2.2
      fun x old => .inl (moreLive x old)⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
