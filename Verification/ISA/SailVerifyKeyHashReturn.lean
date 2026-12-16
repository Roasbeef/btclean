import SailVerifyKeyHashDecision

/-!
  # Paired returns from a mismatching RV64 key commitment

  At mismatch, the locking EvalScript writes EQUALVERIFY, frees
  the reader and returns to VerifyScript. The verifier releases
  the two unlocking items and the array before returning.

  Checked claims:
  * Both actual return instructions retire on the paired path.
  * The public result restores its caller, returns zero and
    reports the original error eleven.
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

variable {hash signature key : List UInt8} {ptr address array : Word}
  {s t stop : State}

/-- The checked error path pairs through the reader release and
the interpreter return to the exact verifier state. -/
theorem failure [Core.CallerMemory (BitVec 64)] (images : Loaded permissions Images t.mem)
    (failed : EqualFailure hash t stop) :
    PairedRun t (· = stop) ∧ Loaded permissions Images stop.mem := by
  obtain ⟨_, _, trace, _, freed, returned⟩ := failed.1
  have run := (checked trace).trans (deleteAt freed)
  refine ⟨CoreSequence.finish images run returned, ?_⟩
  obtain ⟨_, after, path, _, step, eq⟩ := returned
  subst after
  exact (paired images (run.trans (checked (path.tail step)))).1

/-- The paired verifier receives the failed interpreter's result
and returns from stack cleanup with the actual status and ABI. -/
def RejectedAt (hash signature key : List UInt8) (ptr address array : Word)
    (s out : State) : Prop :=
  ∃ t stop, Decided hash signature key ptr address array s t ∧
    PairedPath s t ∧ EqualFailure hash t stop ∧ PairedRun t (· = stop) ∧
    Verify.ThroughStack permissions live respond coreRV64VerifyScriptBase sp array 4
      [(ptr, signature), (address, key)] stop (· = out) ∧
    PairedRun stop (· = out) ∧ out.pc = 0x6200 ∧ GetOp.Restored regs out.regs ∧
    out.regs 10 = 0 ∧ (readLE out.mem 0x4000 4).truncate 32 = 11 ∧
    Tokenizer.Keeps live stop.mem out.mem

/-- Both paired returns witness the original mismatch exit and
its measured public result, including register restoration. -/
theorem RejectedAt.exit {out : State} (h : RejectedAt hash signature key ptr address array s out) :
    MismatchExit hash signature key out ∧ out.pc = 0x6200 ∧
    GetOp.Restored regs out.regs ∧ out.regs 10 = 0 ∧
    (readLE out.mem 0x4000 4).truncate 32 = 11 := by
  obtain ⟨t, stop, decided, _, failed, _, cleanup, _, pc, regs, bit, code, kept⟩ := h
  obtain ⟨start, back, trace, entered, gone, ret⟩ := cleanup
  exact ⟨⟨ptr, address, array, s, t, stop, start, back, decided, failed, trace, entered,
    gone, ret, pc, regs, bit, code, kept⟩, pc, regs, bit, code⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.failure
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.RejectedAt.exit

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash
