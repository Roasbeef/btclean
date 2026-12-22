import BtcLean.Impl.ISA.RV64.VerifyKeyHashNullMemory
import BtcLean.Impl.ISA.RV64.VerifyKeyHashBip66Dispatch

/-!
  # The RV64 empty signature reaches encoding checks

  The actual deletion count is zero and the one-byte pattern remains
  inline. Core's cleanup therefore reaches the encoding call without
  releasing any allocated pattern object.

  Checked claims:
  * The linked signature path retains both zero-count moves, the
    deletion search and all three checked returns.
  * The encoder receives the original consensus flag argument.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (live kept access imageIndex executable)
open Core.SequencePool (reader)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {hash key : List UInt8} {address array bits : Word}
  {r q : Nat → Word} {m heap : Memory} {s t u v w b y z out : State}

open BtcLean.Script (Flags)

variable {flags : Flags}

/-- The builder and deletion scan return along their actual links
with zero deletions and no abstract scanner response. -/
def NullDeletePath (t done : State) : Prop :=
  ∃ out start ready, NullBuildPath t out ∧ CheckedTrace permissions out start ∧
    start.pc = coreRV64FindAndDeleteBase ∧ DeleteSteps start ready ∧
    Returns permissions ready (· = done) ∧ done.pc = coreRV64EvalCheckSigBase + 396 ∧
    done.regs 10 = 0

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- EvalChecksig resumes from the inline deletion result with its
original input vectors, checker arguments, version and flags. -/
theorem NullSigCall.encodingSite
    (h : NullSigCall hash key address array s t (Bip66.argument flags))
    (size : hash.length = 20) :
    ∃ done u, NullDeletePath t done ∧ CheckedTrace permissions done u ∧
      u.pc = coreRV64EvalCheckSigBase + 484 ∧ Bip66.Arguments flags array u.regs ∧
      GlobalRegs t.regs u.regs ∧ NullMemory hash t u.mem := by
  obtain ⟨out, built⟩ := h.build size
  obtain ⟨a, invoked⟩ := built.invoke size
  obtain ⟨done, del⟩ := built.deleted invoked size
  obtain ⟨zero, memory⟩ := built.memory invoked del size
  have inputs : DeleteInputs hash [] pushObject a.mem := invoked.mem.symm ▸ built.inputs
  obtain ⟨u, clean⟩ := del.cleanupWith invoked (Bip66.policies flags).2.2 inputs.size size
    (by decide)
  obtain ⟨ready, steps, ret⟩ := del.path
  have run := clean.path
  rw [ite_eq_left (by decide)] at run
  have globals := ((built.globals.trans invoked.globals).trans
    (GlobalRegs.of_restored del.restored)).trans clean.globals
  exact ⟨done, u, ⟨out, a, ready, built.path, invoked.trace, invoked.pc, steps, ret, del.pc,
    zero⟩, run.2, clean.pc, clean.live, globals, clean.mem.symm ▸ memory⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
