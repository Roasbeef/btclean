import BtcLean.Impl.ISA.RV64.VerifyZeroKeyIndex

/-!
  # The RV64 digest allocator with no preceding DUP payload

  At the digest copy site an index of two means slot two was never
  allocated by DUP. The allocation must record its use before the
  next literal can request another buffer. Every other call keeps
  the established sequence service.

  Checked claims:
  * Only the measured digest allocation at index two changes.
  * The index-three case and every other caller keep the original response.
  * The new reply allocates fresh storage and protects all reserved bytes.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySequencePool

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open SequencePool (payload Reserved)

set_option maxRecDepth 65536

variable {s : State} {live : Word → Prop}

/-- Only the twenty-byte digest allocation after a payload-free
DUP advances the sequence service's private index. -/
def respondZeroKey (s : State) : Option State :=
  if s.pc = coreRV64OperatorNewBase ∧ s.regs 1 = coreRV64EvalScriptBase + 1912 ∧
      s.regs 10 = 20 ∧ index s.mem = 2 then
    some (give s (payload 2) 3)
  else respond s

/-- Off the exact digest request all responses are unchanged. -/
theorem respondZeroKey_other
    (other : ¬(s.pc = coreRV64OperatorNewBase ∧ s.regs 1 = coreRV64EvalScriptBase + 1912 ∧
      s.regs 10 = 20 ∧ index s.mem = 2)) :
    respondZeroKey s = respond s :=
  ite_eq_right other

/-- Every non-allocation service retains the original response. -/
theorem respondZeroKey_notNew (pc : s.pc ≠ coreRV64OperatorNewBase) :
    respondZeroKey s = respond s :=
  respondZeroKey_other (fun h => pc h.1)

/-- Every other allocation site retains the original response. -/
theorem respondZeroKey_otherLink (link : s.regs 1 ≠ coreRV64EvalScriptBase + 1912) :
    respondZeroKey s = respond s :=
  respondZeroKey_other (fun h => link h.2.1)

/-- With three occupied payload positions the existing service
already points past the returned digest allocation. -/
theorem respondZeroKey_three (mark : index s.mem = 3) :
    respondZeroKey s = respond s :=
  respondZeroKey_other (fun h => by have := h.2.2.2; omega)

/-- The previous response leaves slot two as the next indexed
allocation when the digest request starts at index two. -/
theorem original_digest_two (pc : s.pc = coreRV64OperatorNewBase)
    (link : s.regs 1 = coreRV64EvalScriptBase + 1912) (arg : s.regs 10 = 20)
    (mark : index s.mem = 2) :
    ∃ t, respond s = some t ∧ t.regs 10 = payload 2 ∧ index t.mem = 2 :=
  ⟨_, VerifySplitFixture.KeyHash.reuseReply pc link arg, rfl, mark⟩

/-- At index two the digest receives the same fresh pointer. Only
the private tag changes and the next indexed allocation is slot three. -/
theorem respondZeroKey_digest (pc : s.pc = coreRV64OperatorNewBase)
    (link : s.regs 1 = coreRV64EvalScriptBase + 1912) (arg : s.regs 10 = 20)
    (mark : index s.mem = 2) (reserve : Reserved 2 live) :
    respondZeroKey s = some (give s (payload 2) 3) ∧
      GetOp.Resumes live s (give s (payload 2) 3) ∧
      Heap.Fresh live permissions.readable permissions.writable 0 0 (payload 2) 20 ∧
      index (give s (payload 2) 3).mem = 3 := by
  rw [respondZeroKey, ite_eq_left (show _ ∧ _ ∧ _ ∧ _ from ⟨pc, link, arg, mark⟩)]
  exact ⟨rfl, given_abi reserve (by decide) ..,
    reserve.payloadFresh access (by decide) (by decide), given _ _ (by decide)⟩

end BtcLean.Impl.ISA.RV64.VerifySequencePool
