import BtcLean.Impl.ISA.RV64.VerifyKeyHashNullDepth
import BtcLean.Impl.ISA.RV64.VerifyNullResult
import BtcLean.Impl.ISA.RV64.VerifyNullResultStack

/-!
  # Consuming the helper result with a null signature

  Checked claims:
  * The caller releases only the key and resumes with a single null item and the saved caller.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open VerifySequencePool (permissions)
open Verify
open BtcLean.Script (Flags)

set_option maxRecDepth 65536

variable {s v w z : State} {hash right : List UInt8} {flags : Flags}
open BtcLean.Impl.ISA.EvalImages
variable {x : State} {empty : Bool}
open Core.SequencePool (headers payload)
open BtcLean.Impl.ISA.SpendImages
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The continuation retains the false decision and the actual checked path
that consumes both operands and publishes a single empty item. -/
structure NullResultDepth (flags : Flags) (hash right : List UInt8)
    (s v z : State) (empty : Bool) : Prop where
  /-- This continuation starts at the helper return. -/
  start : KeyHash.VectorFramedResult hash [] right 0 (payload 1) (headers 4) false v
    (lockingFrame flags s v)
  /-- The checked path deletes the key, skips the null buffer and checks the depth. -/
  depth : KeyHash.NullFalseDepth hash right v z
  /-- The caller and optional backup survive the stores. -/
  caller : NullReturnState flags right s z.mem
  /-- The original witness length is still observable. -/
  view : WitnessView permissions z.mem 0x4900 empty

/-- Removing both inputs leaves the false item and the original witness
record at the checked return to the interpreter loop. -/
theorem NullResult.depth
    (h : NullResult flags hash right (headers 4) s w x v empty)
    (size : hash.length = 20) (pos : 0 < right.length) (bound : right.length ≤ 520) :
    ∃ z, NullResultDepth flags hash right s v z empty := by
  obtain ⟨z, depth⟩ := h.state.nullDepth size pos bound
  have mem : z.mem = resultStack false v.mem := depth.mem
  exact ⟨z, h.state, depth, mem.symm ▸ h.caller.publish bound,
    mem.symm ▸ resultStack_view false h.view⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
