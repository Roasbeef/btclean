import SailVerifyKeyHashDepth

/-!
  # The paired RV64 public signature result

  Checked claims:
  * The interpreter and VerifyScript returns preserve the
    original cleanup, restored registers, Boolean and status word.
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

open Core.SequencePool (headers payload)
open Verify (templateLow)

variable {hash signature key : List UInt8} {ptr address array : Word}
  {s t v z out final : State} {ok : Bool}
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- EvalScript and VerifyScript each retire a paired return.
The same measured Boolean vector selects the public result,
including the original frame and script status. -/
def PublicExit (hash signature key : List UInt8) (ptr address array : Word)
    (ok : Bool) (z final : State) : Prop :=
  (∃ out, (if ok then TrueOutput hash signature key ptr address array z out
           else FalseOutput hash signature key ptr address array z out) ∧
    PairedRun z (· = out) ∧
    Verify.ThroughStack permissions live respond coreRV64VerifyScriptBase sp array 4
      (if ok then [(Core.SequencePool.payload 2, [1])] else []) out (· = final) ∧
    PairedRun out (· = final) ∧
    (if ok then ∃ heap, Verify.Routed sp (templateLow sp) out.mem heap ∧
        Tokenizer.Keeps live (storeLE 4 heap 0x4000 0) final.mem
     else Tokenizer.Keeps live (storeLE 4 out.mem 0x4000 2) final.mem)) ∧
  final.pc = 0x6200 ∧ GetOp.Restored regs final.regs ∧
  final.regs 10 = (if ok then 1 else 0) ∧
  (readLE final.mem 0x4000 4).truncate 32 = (if ok then 0 else 2)

/-- The original cleanup pairs from the actual published decision
through the exact caller return without changing either result. -/
theorem pairedExit (images : Loaded permissions Images z.mem)
    (exit : PairExit hash signature key ptr address array ok z final) :
    PublicExit hash signature key ptr address array ok z final := by
  obtain ⟨⟨out, branch, stack, frame⟩, result⟩ := exit
  obtain ⟨locking, ready⟩ := returnedBoolean images branch
  exact ⟨⟨out, branch, locking, stack, CoreSequence.cleanup ready .refl stack, frame⟩, result⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.pairedExit

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash
