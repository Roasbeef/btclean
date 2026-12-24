import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubReads

/-!
  # Passing the RV64 verifier result through CHECKSIG

  The checker and the interpreter receive different return values.
  The checker passes on the signature result. The helper stores that
  bit in the caller frame, reports successful execution and returns.

  Checked claims:
  * Both possible decisions survive sized delete and the checker return.
  * EvalScript receives a successful operation with the exact decision byte.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {ptr address array : Word}
  {hash signature key : List UInt8} {s t u v w : State} {digest : Hash256}

open Core.SequencePool (signatureBuffer headers reader)
open VerifySequenceFixture (imageIndex executable)
open VerifySequencePool (respond)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp)
open Verify (child)

variable {a b c out x y z : State} {n : Nat}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The outcome of this verification call reaches the interpreter
after releasing the signature copy and retiring both return instructions.
The earlier checker and hash calls all refer to the same state chain. -/
theorem AtPubParse.result {method : UInt8} {p : State} (h : AtPubParse key x v p)
    (checker : AtChecker hash signature key ptr address array s t w)
    (grant : CheckerAllocated hash signature key ptr address array t.regs w a)
    (copy : CheckerTransferred hash signature key ptr address array t.regs w.regs a b)
    (call : AtSignatureHash hash signature key ptr address array t.regs w.regs method b c)
    (post : HashPost c x digest)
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
  obtain ⟨origin, reads, fixed⟩ := checker.fullReads grant copy call post frame mem keep bound
  have slot : u.regs 24 = w.regs 24 := keep.2.2.2.2.2.2.2.2.2.2.2.2.1
  have inputs := frame.inputs start.memory.inputs size
  rw [← mem] at inputs
  obtain ⟨z, ret⟩ := finishHelper result origin size (loc.trans link) (live.restored keep)
    (slot.trans one) (bit.trans value) fixed inputs
  exact ⟨u, z, release, ret, ret.resumeFull origin grant.keyed reads inputs⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
