import BtcLean.Impl.ISA.RV64.VerifyZeroKeyHashThrough
import BtcLean.Impl.ISA.RV64.VerifyVectorSupply

/-!
  # Allocation history for a duplicated null key

  Checked claims:
  * The only allocation in DUP records two occupied entries before growth.
  * The checked HASH160 call preserves that index through the fourth response.
  * A positive key takes the extra allocation and reaches index three.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifyWitness (away)
open VerifySequencePool (tag unchanged deleted)
open Core.SequencePool (headers)
open BtcLean.Script (Flags)

set_option maxRecDepth 65536

variable {sig hash : List UInt8} {signature : Script.Token} {flags : Flags} {s t out : State}

/-- A null duplicate grows the header array and releases the old
array without making a subsequent payload request. -/
theorem ZeroKeyDuplicated.index (h : ZeroKeyDuplicated s hash signature t) :
    VerifySequencePool.index t.mem = 2 := by
  obtain ⟨_, _, _, _, _, calls, tail⟩ := h.path
  obtain ⟨_, _, _, ⟨_, header, relocated, _⟩, ⟨_, drop, ret, _⟩, run, _, jump⟩ := calls
  obtain ⟨_, mark⟩ := VerifySequencePool.largerAddress header (by decide)
  have first := (unchanged (relocated.trans drop.1)).trans mark
  exact (unchanged ((run.tail jump).trans tail)).trans ((deleted drop.2.1 ret).trans first)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The private allocation count after the digest still records
two for the null key, including every hash scratch choice. -/
theorem ZeroKeyHashEntry.index (h : ZeroKeyHashEntry flags sig hash signature s t)
    (done : NullDigestReturn flags signature.data [] (firstPtr signature.data) 0
      (headers 4) 0 t out) :
    VerifySequencePool.index out.mem = 2 := by
  obtain ⟨_, dup, after⟩ := h.path
  have entry := (unchanged after).trans dup.index
  exact (congrArg BitVec.toNat (done.frame tag 8 (away (by decide)) (away (by decide)))).trans
    entry

/-- DUP on a nonempty vector allocates its third payload. Its
existing service index and the null-key index are consecutive. -/
theorem ZeroKeyHashEntry.nextIndex {prior xs ys : List UInt8} {ptr addr array fresh : Word}
    {other : State} (h : ZeroKeyHashEntry flags sig hash signature s t)
    (done : NullDigestReturn flags signature.data [] (firstPtr signature.data) 0
      (headers 4) 0 t out)
    (positive : KeyHash.VectorHandlerHistory prior hash xs ys ptr addr array fresh other) :
    VerifySequencePool.index other.mem = VerifySequencePool.index out.mem + 1 := by
  rw [positive.index, h.index done]

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
