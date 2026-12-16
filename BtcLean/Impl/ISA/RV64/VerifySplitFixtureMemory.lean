import BtcLean.Impl.ISA.Core.SplitScript
import BtcLean.Impl.ISA.RV64.VerifySequenceFixtureScripts

/-!
  # The RV64 caller for a split spend

  Replacing the empty scriptSig page leaves all linked images and
  the original caller stack in place. The memset import still
  resolves to the same concrete fill routine.

  Checked claims:
  * The verifier, interpreter and memset stub retain their mappings.
  * The original guard pointer, canary and initialization bits remain intact.
  * The verifier prefix and fill stub remain protected across the
    unlocking interpreter and its allocations.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open Core.SplitScript (src install apart)
open Verify
open VerifyWitness (sp low fill away)
open VerifySequencePool (permissions respond)
open VerifySequenceFixture (regs live kept outside readable access)
open Tokenizer (word)

set_option maxRecDepth 32768

variable {sig pk : List UInt8}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The original RV64 register arguments select the newly installed
scriptSig and the unchanged locking prevector. -/
def memory (sig pk : List UInt8) : Memory :=
  install (VerifySequenceFixture.memory pk) sig

private theorem guard {a : Word} (gap : DisjointRead 0x2000 4096 a 1)
    (h : Eval.Initialized permissions (VerifySequenceFixture.memory pk) (child sp) a) :
    Eval.Initialized permissions (memory sig pk) (child sp) a := by
  refine ⟨h.1, h.2.1, ?_⟩
  rw [memory, Core.SplitScript.frame _ _ _ _ gap]
  exact h.2.2

omit supplied in
/-- The verifier prefix stays live outside the interpreter and helper frames. -/
theorem body : Protected live sp low (regs 15) (0 + coreRV64VerifyScriptBase) part.size :=
  ⟨kept (by decide +kernel), away (by decide +kernel), outside (by decide +kernel)⟩

omit supplied in
/-- The memset stub survives the first interpretation for the second pair of fills. -/
theorem stub : Protected live sp low (regs 15) (0 + coreRV64MemsetPLTBase)
    coreRV64MemsetPLT.size :=
  ⟨kept (by decide +kernel), away (by decide +kernel), outside (by decide +kernel)⟩

variable (small : pk.length ≤ 10000)
include small

/-- The caller retains the original linked verifier and resolved memset target. -/
theorem loaded : Loaded permissions (memory sig pk) 0 sp (regs 15) fill := by
  obtain ⟨verify, ex, safe, stub, exec, clear, slot, value, gap, even⟩ :=
    VerifySequenceFixture.loaded small
  have same := Core.SplitScript.frame (VerifySequenceFixture.memory pk) sig
  exact ⟨same.mapped (apart (by decide +kernel)) verify, ex, safe,
    same.mapped (apart (by decide +kernel)) stub, exec, clear, slot,
    (same _ _ (apart (by decide))).trans value, gap, even⟩

/-- The interpreter images and all initialized guard bytes survive
the scriptSig installation along with the original canary. -/
theorem environment :
    Environment permissions (memory sig pk) coreRV64EvalScriptBase sp (regs 15)
      0x6028 0xc0ffee := by
  have h := VerifySequenceFixture.environment small
  have same := Core.SplitScript.frame (VerifySequenceFixture.memory pk) sig
  exact { h with
    warm := { h.warm with
      text := same.mapped (apart (by decide +kernel)) h.warm.text
      guard := same.mapped (apart (by decide +kernel)) h.warm.guard
      zero := guard (apart (by decide)) h.warm.zero
      one := guard (apart (by decide)) h.warm.one
      no := guard (apart (by decide)) h.warm.no
      yes := guard (apart (by decide)) h.warm.yes }
    ptr := ⟨h.ptr.1, (same _ _ (apart (by decide))).trans h.ptr.2.1, h.ptr.2.2⟩
    value := ⟨h.value.1, (same _ _ (apart (by decide))).trans h.value.2.1, h.value.2.2⟩ }

/-- The original static witness guard remains initialized. -/
theorem ready : WitnessReady permissions (memory sig pk) 0 sp := by
  have h := VerifySequenceFixture.ready small
  refine ⟨h.1, ?_, h.2.2⟩
  rw [memory, Core.SplitScript.frame _ _ _ _ (apart (by decide))]
  exact h.2.1

end BtcLean.Impl.ISA.RV64.VerifySplitFixture
