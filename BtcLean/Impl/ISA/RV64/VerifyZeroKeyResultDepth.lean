import BtcLean.Impl.ISA.RV64.VerifyBothNullFrame
import BtcLean.Impl.ISA.RV64.VerifyBothNullDepth
import BtcLean.Impl.ISA.RV64.VerifyNullResultDepth

/-!
  # The RV64 caller after publishing false for an empty key

  Both operands have been consumed. Only a nonempty signature could
  have owned a payload. The new stack consists of a single null item.

  Checked claims:
  * The false stack has the original caller, optional saved copy
    and selected witness.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp away)
open Verify
open VerifySequencePool (permissions)
open BtcLean.Script (Flags)

set_option maxRecDepth 65536

variable {m : Memory} {s : State} {right : List UInt8} {flags : Flags}
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.SpendImages

/-- The registers saved by both callers, the P2SH bit, the optional
backup and the guard survive publication of false. -/
theorem ZeroKeyReturnState.publish (caller : ZeroKeyReturnState flags right s m)
    (bound : right.length ≤ 520) :
    ZeroKeyReturnState flags right s (resultStack false m) := by
  have keep : KeyHash.PreservesCaller m (resultStack false m) := by
    exact KeyHash.falseStack_caller _
  apply caller.after bound
  · intro off lo hi
    apply keep <;> rw [BitVec.toNat_add, show (child sp).toNat = 0x7660 by decide] <;> omega
  · intro off lo hi
    apply keep <;> rw [BitVec.toNat_add, show sp.toNat = 0x7d30 by decide] <;> omega
  · exact keep _ (by decide) (by decide) (by decide)
  · exact resultStack_region _ _ (away (by decide)) (away (by decide)) (away (by decide))
      (away (by decide))
  · exact resultStack_region _ _ (away (by decide)) (away (by decide)) (away (by decide))
      (away (by decide))
  all_goals exact keep _ (by decide) (by decide) (by decide)

variable {v w z : State} {hash : List UInt8}
variable {x : State} {empty : Bool}
open Core.SequencePool (headers)
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The continuation retains the false decision and the actual checked path
that consumes both operands and publishes a single empty item. -/
structure ZeroKeyResultDepth (flags : Flags) (hash right : List UInt8)
    (s v z : State) (empty : Bool) : Prop where
  /-- This continuation starts at the helper return. -/
  start : KeyHash.VectorFramedResult hash right [] (firstPtr right) 0 (headers 4) false v
    (lockingFrame flags s v)
  /-- The checked path consumes the operands and checks the depth. -/
  depth : KeyHash.ZeroKeyFalseDepth hash right v z
  /-- The caller and optional backup survive the stores. -/
  caller : ZeroKeyReturnState flags right s z.mem
  /-- The original witness length is still observable. -/
  view : WitnessView permissions z.mem 0x4900 empty

/-- Removing the operands, selecting false and checking stack depth
retain the original caller's saved frames and witness view. -/
theorem ZeroKeyResultDepth.of_selected
    (start : KeyHash.VectorFramedResult hash right [] (firstPtr right) 0 (headers 4) false v
      (lockingFrame flags s v))
    (caller : ZeroKeyReturnState flags right s v.mem)
    (view : WitnessView permissions v.mem 0x4900 empty)
    (size : hash.length = 20) (bound : right.length ≤ 520)
    (selected : KeyHash.ZeroKeySelectedFalse right v x w) :
    ∃ z, ZeroKeyResultDepth flags hash right s v z empty := by
  obtain ⟨z, depth⟩ := start.zeroKeyDepth size selected
  have mem : z.mem = resultStack false v.mem := depth.mem
  exact ⟨z, start, depth, mem.symm ▸ caller.publish bound,
    mem.symm ▸ resultStack_view false view⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
