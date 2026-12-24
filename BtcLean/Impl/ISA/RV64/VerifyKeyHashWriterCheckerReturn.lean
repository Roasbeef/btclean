import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterResumed

/-!
  # Return from the RV64 checker after ordinary hashing

  The full caller read proof uses the projection only for its
  frame condition. The verifier invocation, cleanup and final
  CHECKSIG result all use the original linked machine states.

  Checked claims:
  * The signature copy is released after the verdict is produced.
  * The checker and helper retire their returns with that same bit.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access readable writable executable imageIndex)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)
open Core.Legacy (transaction HeaderAt caller)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {s t u v w : State}
variable {hash signature key : List UInt8} {ptr address array : Word}
  {method : UInt8} {digest : Hash256} {a b c x y z out : State}
open Core.SequencePool (signatureBuffer headers payload)


variable [supplied : Core.CallerMemory (BitVec 64)]

/-- After verification of the measured ordinary hash, the actual
checker releases the signature copy and returns through the helper
to the interpreter with the verifier's Boolean. -/
theorem finishChecker {method : UInt8} {p : State} (h : AtPubParse key x v p)
    (checker : AtChecker hash signature key ptr address array s t w)
    (grant : CheckerAllocated hash signature key ptr address array t.regs w a)
    (copy : CheckerTransferred hash signature key ptr address array t.regs w.regs a b)
    (call : AtSignatureHash hash signature key ptr address array t.regs w.regs method b c)
    (post : MessagePost c x digest)
    (start : CheckerResumed hash signature key ptr address array t.regs w.regs digest x)
    (size : hash.length = 20) (pos : 0 < signature.length) (bound : signature.length ≤ 520)
    (pc : y.pc = coreRV64CheckECDSASignatureBase + 342)
    (restored : GetOp.Restored v.regs y.regs) (frame : PubWrites x.mem y.mem)
    (result : Bool) (value : y.regs 10 = if result then 1 else 0) :
    ∃ u z, CheckerRelease signature.length w.regs y u ∧ HelperReturned result t u z ∧
      AtResult hash signature key ptr address array result z := by
  obtain ⟨link, _, _, _, _, _, one, live⟩ := checker.args
  obtain ⟨u, release⟩ := h.release start.after size pos bound live.1 (by rw [link]; decide)
    pc restored frame
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, loc, keep, bit, mem⟩ :=
    release
  obtain ⟨projected, scratch⟩ := post.project
  have both := below_trans scratch frame
  obtain ⟨origin, reads, fixed⟩ :=
    checker.fullReads grant copy call projected both mem keep bound
  have slot : u.regs 24 = w.regs 24 := keep.2.2.2.2.2.2.2.2.2.2.2.2.1
  have inputs := frame.inputs start.memory.inputs size
  rw [← mem] at inputs
  obtain ⟨z, ret⟩ := finishHelper result origin size (loc.trans link) (live.restored keep)
    (slot.trans one) (bit.trans value) fixed inputs
  exact ⟨u, z, release, ret, ret.resumeFull origin grant.keyed reads inputs⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
