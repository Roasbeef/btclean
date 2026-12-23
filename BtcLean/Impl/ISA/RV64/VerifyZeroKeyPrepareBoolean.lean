import BtcLean.Impl.ISA.RV64.VerifyZeroKeyCompare
import BtcLean.Impl.ISA.RV64.VerifyVectorBooleanDecision

/-!
  # Preparing the comparison bit after a null key

  Checked claims:
  * The released digest buffer lies outside every surviving item.
  * Only a successful comparison allocates the one-byte Boolean.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

set_option maxRecDepth 65536

section

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)

variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
open BtcLean.Impl.ISA.TokenizerImages
variable {out : State}
open Core.SequencePool (headers payload)
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Twenty bytes in the third payload slot are separate from all
surviving items after dropping the null key. -/
theorem EmptyHistory.reuse
    (origin : EmptyHistory sig hash signature key ptr address array fresh out)
    (sa : signature.length ≤ 520) (kb : key.length ≤ 520) :
    array = headers 4 ∧ fresh = 0 ∧
    Core.Heap.Fresh (retained ptr address array signature key)
      permissions.readable permissions.writable 0 0 (payload 2) 20 := by
  obtain ⟨arr, addr, _, _, space⟩ := origin.reserve sa kb
  exact ⟨arr, addr, space.payloadFresh VerifySequencePool.access (by simp) (by simp)⟩

end

section

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifyWitness (away)
open VerifySequencePool (permissions)

variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
open BtcLean.Impl.ISA.TokenizerImages
variable {out : State}
open Core.SequencePool (payload)
open BtcLean.Impl.ISA.SpendImages
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The one-byte result allocation is separate from the reader,
array, caller and the two original unlocking items. -/
theorem EmptyHistory.booleanSpace
    (origin : EmptyHistory sig hash signature key ptr address array fresh out)
    (sa : signature.length ≤ 520) (kb : key.length ≤ 520) :
    Core.Heap.Fresh (retained ptr address array signature key)
      permissions.readable permissions.writable 0 0 (payload 2) 1 := by
  obtain ⟨_, _, space⟩ := origin.reuse sa kb
  have small {p : Word → Prop} (h : Span p (payload 2) 20) : Span p (payload 2) 1 := by
    simpa using h.field 0 1 (by decide)
  exact ⟨⟨space.1.1, small space.1.2.1, small space.1.2.2⟩, small space.2.1,
    by decide, by decide, away (by decide)⟩

end

section

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages

variable {sig hash signature key : List UInt8} {ptr address array fresh : Word} {u t : State}
open BtcLean.Impl.ISA.TokenizerImages
variable {s out : State}
open BtcLean.Impl.ISA.SpendImages
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The run chooses the initialized source and, only for a match,
obtains a fresh one-byte result buffer. It reaches the linked header
stores with the comparison still in s0. -/
theorem VectorAfterPair.prepareEmptyFrom {ctx : LoopFrame}
    (pair : VectorAfterPair hash signature key ptr address array s ctx)
    (origin : EmptyHistory sig hash signature key ptr address array fresh out)
    (size : hash.length = 20) (sa : signature.length ≤ 520) (kb : key.length ≤ 520) :
    ∃ u, PreparedBoolean hash signature key ptr address array s u := by
  have arr := (origin.reuse sa kb).1
  have state := pair.2.2.2.2.2
  obtain ⟨_, _, _, regs⟩ := state.regs
  obtain ⟨t, choice⟩ := pair.choose size arr
  obtain ⟨u, ready⟩ := choice.provide state.image size regs.1.1 (origin.booleanSpace sa kb)
  have ⟨path, _, _, _, _, _, saved, heap, value⟩ := choice
  have ⟨_, _, _, _, _, keep, mem⟩ := ready
  refine ⟨u, arr, ⟨t, choice, ready⟩, ?_, saved.trans keep,
    mem.trans heap, ?_⟩
  · rw [mem]
    exact state.image.trace path
  rw [mem, value]

end

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
