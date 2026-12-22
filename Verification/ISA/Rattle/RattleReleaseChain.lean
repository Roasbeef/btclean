import RattleReleaseRequest
import BtcLean.Impl.ISA.X86.VerifyStackLoop

/-!
  # The array request after the last payload release

  Core releases each allocated payload before the array itself.
  A null slot may leave additional checked steps between the last
  payload and the array. Keep that prefix and the actual request.

  Checked claims:
  * Erasing the final processor run recovers the original stack destructor.
  * The run starts on the same state that requested the service.
-/

namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open Verify Verify.SequencePool Verify.SequencePool.KeyHash
open Verify.SequencePool.KeyHash.Backup
open BtcLean.Impl.ISA.SpendImages
open VerifyWitness (sp resume)
open Core.StackItems (Items withItems withRegion)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {ok : Bool} {array : Word} {items : Items} {s pre call back : State}

/-- A concrete last iteration with the linked allocation bound, both
machine executions through CALL and the actual external response. The
arithmetic flags may vary because the first ADD replaces them. -/
structure ArrayCall (ok : Bool) (array : Word) (pre call back : State) : Prop where
  /-- The final iteration resumes at the increment of the current slot. -/
  pc : pre.pc = coreAMD64VerifyScriptBase + 798
  /-- The guard lives at the ordinary thread base. -/
  tls : pre.fsBase = 0x6000
  /-- The linked verifier is still mapped at the request. -/
  mapped : Mapped coreAMD64VerifyScriptBase part pre.mem
  /-- The end pointer lies 96 bytes after the allocated array. -/
  limit : readLE pre.mem (sp + 2000#64) 8 = array + 96
  /-- The original array pointer is live in R13. -/
  start : pre.regs 13 = array
  /-- The live stack owns the full four-slot allocation. -/
  allocation : StackCopy.DataAllocation live permissions array 96
  /-- The checked call carries the allocation size and the return word. -/
  request : Request permissions coreAMD64VerifyScriptBase sp 836 array 96 pre call
  /-- Eleven cycles reach the same request for all initial flags. -/
  cycles : Runs false { pre with flags := .unknown } call 11
  /-- CALL writes just the eight-byte response link. -/
  memory : call.mem =
    storeLE 8 pre.mem (sp + 1864#64) (coreAMD64VerifyScriptBase + 836)
  /-- The call preserves the selected answer in R12. -/
  verdict : call.regs 12 = Verify.answer ok
  /-- The installed runtime service supplies the measured response. -/
  reply : respond call = some back
  /-- The reply follows the original external ABI. -/
  abi : GetOp.Resumes live call back

/-- The sized delete returns to the link on the stack, sets RAX to
zero and advances RSP by eight without changing the byte memory. -/
theorem ArrayCall.resumed (h : ArrayCall ok array pre call back) : back = resume call 0 := by
  exact Option.some.inj (h.reply.symm.trans (deleteAt h.request.2.1.1))

/-- After each nonempty payload release, the final checked request
runs for eleven cycles. Null entries preserve the pending request. -/
def Released (ok : Bool) (array : Word) : Items → State → State → Prop
  | [], s, back => ∃ pre call, CheckedTrace permissions s pre ∧ pre.mem = s.mem ∧
      ArrayCall ok array pre call back
  | (ptr, bytes) :: rest, s, back =>
    ∃ t, ViaDelete permissions (withItems (withRegion live array 96) rest)
      respond coreAMD64VerifyScriptBase sp 798 ptr (word bytes.length) s t ∧
      Released ok array rest t back

/-- The same checked stack destructor reaches the same service result. -/
theorem Released.checked (h : Released ok array items s back) :
    StackDeleted permissions live respond coreAMD64VerifyScriptBase sp array 4 items s back := by
  induction items generalizing s with
  | nil =>
    rw [Released] at h
    obtain ⟨pre, call, path, mem, issued⟩ := h
    have req := issued.request
    rw [StackDeleted]
    refine ⟨call, ⟨path.trans req.1, ?_, req.2.2⟩, issued.reply, issued.abi⟩
    rw [← path.fsBase, ← mem]
    exact req.2.1
  | cons head rest ih =>
    obtain ⟨ptr, bytes⟩ := head
    rw [Released] at h
    obtain ⟨t, drop, tail⟩ := h
    rw [StackDeleted]
    exact ⟨t, drop, ih tail⟩

/-- The final service in the destructor carries the actual array
and returns the very same state consumed by the epilogue. -/
theorem Released.request (h : Released ok array items s back) :
    ∃ pre call, ArrayCall ok array pre call back := by
  induction items generalizing s with
  | nil =>
    rw [Released] at h
    obtain ⟨pre, call, _, _, issued⟩ := h
    exact ⟨pre, call, issued⟩
  | cons head rest ih =>
    obtain ⟨ptr, bytes⟩ := head
    rw [Released] at h
    obtain ⟨_, _, tail⟩ := h
    exact ih tail

#assert_axioms ArrayCall
#assert_axioms ArrayCall.resumed
#assert_axioms Released
#assert_axioms Released.checked
#assert_axioms Released.request

end BtcLean.Impl.ISA.X86.Rattle
