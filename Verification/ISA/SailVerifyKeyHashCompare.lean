import SailVerifyKeyHashStack

/-!
  # Paired RV64 EQUALVERIFY operands and comparison

  The resolved comparison service receives both actual pointers
  and the count from the call. Its response may vary over the full
  admitted ABI. Both sized releases occur after the result test.

  Checked claims:
  * The measured arguments read back as HASH160 and the commitment.
  * Every admitted reply preserves the loaded images through both
    releases and the interpreter's register records equality.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.SpendImages
open VerifySequencePool (Images permissions respond)
open VerifySequenceFixture (live regs)
open VerifyWitness (fill sp)
open VerifySplitFixture (memory)
open VerifySplitFixture.KeyHash
open CoreSequence (Across PairedPath PairedRun checked paired)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array fresh : Word}
  {out z call reply last : State}

/-- A checked release with a concrete pool response is an allowed
client path between the two reached states. -/
theorem deleteAt {dst link : Word} {n : Nat} (run : DeleteAt dst n link reply last) :
    Across reply last := by
  obtain ⟨_, trace, target, _, _, _, _, _, _, _, _, _, response, _⟩ := run
  exact CoreSequence.release trace target response

variable [Core.CallerMemory (BitVec 64)]

/-- The measured comparison inputs are the actual digest and
commitment. The paired interpreter reaches this service with both. -/
theorem compareAt (images : Loaded permissions Images out.mem)
    (push : PushedCommitment hash signature key ptr address array fresh out z)
    (trace : CheckedTrace permissions z call)
    (request : AtCompare hash signature key ptr address array call) (size : hash.length = 20) :
    PairedPath out call ∧ Loaded permissions Images call.mem ∧
    ShaReply.argument call.mem (call.regs 10) (call.regs 12) = Hash160.hash160 key ∧
    ShaReply.argument call.mem (call.regs 11) (call.regs 12) = hash := by
  obtain ⟨req, _, left, right, _, _, _, _, _, state⟩ := request
  obtain ⟨digest, literal⟩ := state.pair size
  obtain ⟨kept, path⟩ := paired images ((operands push).trans (checked trace))
  have width := req.2.2.2.2.1
  refine ⟨path (by rw [req.1]; decide), kept, ?_, ?_⟩
  · rw [left]
    exact ShaReply.reads (by rw [Hash160.hash160_length]; exact width)
      (by rw [Hash160.hash160_length]; decide) digest.2
  rw [right]
  exact ShaReply.reads (by rw [size]; exact width) (by rw [size]; decide) literal.2

/-- The response reaches the two releases and leaves the equality
bit in the original interpreter register with all images loaded. -/
theorem remove (images : Loaded permissions Images call.mem)
    (response : Memcmp.Reply 20 call reply)
    (run : Removed hash signature key ptr address array reply last) :
    PairedPath reply last ∧ Loaded permissions Images last.mem ∧
    last.regs 8 = (if Hash160.hash160 key = hash then 1 else 0) := by
  obtain ⟨_, path, _, releases⟩ := run.1
  obtain ⟨_, upper, lower⟩ := releases.1
  have trace := ((checked path).trans (deleteAt upper)).trans (deleteAt lower)
  have restored : Loaded permissions Images reply.mem := response.2.1.symm ▸ images
  obtain ⟨kept, pairs⟩ := paired restored trace
  exact ⟨pairs (by rw [releases.2.1]; decide), kept, run.2.1.2.1⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.deleteAt
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.compareAt
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.remove

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash
