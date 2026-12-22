import BtcLean.Impl.ISA.RV64.VerifyKeyHashReturned
import BtcLean.Impl.ISA.RV64.VerifyVectorRipemdFrame

/-!
  # Returning to the interpreter with the digest

  Checked claims:
  * The checked return leaves the twenty-byte digest and three original slots available.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp)
open VerifySequencePool (permissions)

set_option maxRecDepth 65536

variable {r : Nat → Word}
open VerifySequenceFixture (live)
open Core.SequencePool (reader)
variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
  {x z v w u t : State} {one two three : Memory}

/-- The interpreter resumes after Finalize with the local result vector,
all original stack items and the same executable text. -/
def VectorHashed (signature key : List UInt8) (ptr address array fresh : Word) (out : State)
  : Prop :=
  out.pc = coreRV64EvalScriptBase + 13070 ∧ out.regs 2 = child sp ∧
  Core.Output.Holds out.mem (child sp + 816) (reader 20) (reader 20 + 20)
    (Hash160.hash160 key) ∧
  Core.Heap.Fresh (Eval.Payload.Sequence.protect live
    [(ptr, signature), (address, key), (fresh, key)] array 4)
    permissions.readable permissions.writable 0 0 (reader 20) 20 ∧
  Text.Mapped coreRV64EvalScriptBase coreRV64EvalScript out.mem ∧
  TextAccess permissions coreRV64EvalScriptBase coreRV64EvalScript.size ∧
  ∃ r, r 10 = sp + 56 ∧ Eval.Payload.Sequence.Incoming permissions live out.mem r
    [(ptr, signature), (address, key), (fresh, key)] array 4

variable [supplied : Core.CallerMemory (BitVec 64)] {start : State → Prop}

/-- For every fourth response the caller receives the expected
20-byte digest and can continue at the linked return site. -/
theorem VectorRipemdFinalizing.hashed
    (entry : VectorRipemdFinalizing sig hash signature key ptr address
    array fresh one two three x z v w u t start) (fourth : Memory) :
    VectorHashed signature key ptr address array fresh (ripemdFinalized fourth t) := by
  have start := entry.1.1.1.writing
  have facts := entry
  obtain ⟨_, _, _, _, _, link, top, _⟩ := facts
  exact ⟨link, top, entry.holds fourth, start.destination, entry.image fourth, start.exec,
    entry.stack fourth⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
