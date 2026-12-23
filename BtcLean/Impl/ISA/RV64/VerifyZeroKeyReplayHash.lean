import BtcLean.Impl.ISA.RV64.VerifyZeroKeyReplayLock

/-!
  # Replaying the HASH160 allocation and fill under the same RV64 pool

  The only two library responses before the hash constructors are
  the request for a local twenty-byte vector and its nineteen-byte
  tail fill. The four hash method responses remain independent.

  Checked claims:
  * Both library replies refer to the actual states preceding SHA-256 Write.
  * Neither response uses the digest publication site.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.SpendImages
open VerifySequencePool (permissions)
open VerifyWitness (fill)
open SequencePool (reader)
open Flagged (zeroKeyReply zeroKeyReply_of_link zeroKeyReply_of_pc)

set_option maxRecDepth 65536

variable [supplied : Core.CallerMemory (BitVec 64)]
  {sig hash signature key : List UInt8} {ptr address array fresh : Word}
  {x : State} {start : State → Prop}

/-- The linked constructor and Write call use exactly the original
buffer allocation and fill, answered by the common verifier service. -/
theorem EmptyWriting.replay
    (entry : EmptyWriting sig hash signature key ptr address array fresh x start) :
    ∃ t call out stub fillCall back u v w,
      VectorConstructorAt sig hash signature key ptr address array fresh t call out back u v start ∧
      zeroKeyReply call = some out ∧
      CheckedTrace permissions out stub ∧ stub.pc = coreRV64MemsetPLTBase ∧
      CheckedTrace permissions stub fillCall ∧ fillCall.pc = fill ∧
      fillCall.regs 1 = coreRV64EvalScriptBase + 1746 ∧ fillCall.regs 10 = reader 20 + 1 ∧
      fillCall.regs 11 = 0 ∧ fillCall.regs 12 = 19 ∧
      zeroKeyReply fillCall = some back ∧ Initialized v w ∧ CheckedTrace permissions w x := by
  obtain ⟨t, call, out, back, u, v, w, origin, initialized, trace, _⟩ := entry.prior
  obtain ⟨_, _, _, _, _, _, link, alloc, _⟩ := origin.1.1
  obtain ⟨stub, fillCall, before, pc, run, site, ra, dst, zero, len, _, _, reply, _⟩ :=
    origin.1.2.1
  exact ⟨t, call, out, stub, fillCall, back, u, v, w, origin,
    zeroKeyReply_of_link (by rw [link]; decide) alloc, before, pc, run, site, ra,
    dst, zero, len, zeroKeyReply_of_pc (by rw [site]; decide) reply, initialized, trace⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
