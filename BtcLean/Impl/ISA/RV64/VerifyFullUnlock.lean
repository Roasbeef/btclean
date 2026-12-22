import BtcLean.Impl.ISA.Core.FullUnlockEntry
import BtcLean.Impl.ISA.RV64.VerifyTruncatedOutcome

/-!
  # The full external scriptSig at the RV64 Core entry

  The stored bytes move above the stack. The verifier reads the
  header through the original register, then gives the linked token
  reader the external pointer. The status word, caller and resolved
  fill target remain at their original addresses.

  Checked claims:
  * The linked verifier, interpreter, guards and dispatch table remain loaded.
  * The first interpreter call receives every unlocking byte through the size bound.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Full

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open SpendImages EvalImages Verify
open Core.FullUnlock (src install keep span)
open VerifyWitness (sp low fill away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (regs live outside access readable)
open Tokenizer (word)

set_option maxRecDepth 65536

variable [supplied : Core.CallerMemory (BitVec 64)] {sig pk : List UInt8}

/-- Replace the empty scriptSig in the original caller memory. -/
def memory (sig pk : List UInt8) : Memory :=
  install (VerifySplitFixture.memory [] pk) sig

variable (short : sig.length ≤ 10000) (small : pk.length ≤ 10000)

include short in
private theorem guard {a : Word} (safe : Span Core.FullUnlock.outside a 1)
    (h : Eval.Initialized permissions (VerifySplitFixture.memory [] pk) (child sp) a) :
    Eval.Initialized permissions (memory sig pk) (child sp) a := by
  refine ⟨h.1, h.2.1, ?_⟩
  rw [memory, (keep _ short).read safe]
  exact h.2.2

include short small

/-- The verifier prefix and the resolved fill target remain loaded. -/
theorem loaded : Loaded permissions (memory sig pk) 0 sp (regs 15) fill := by
  obtain ⟨verify, ex, safe, stub, exec, clear, slot, value, gap, even⟩ :=
    VerifySplitFixture.loaded (sig := []) small
  have same := keep (VerifySplitFixture.memory [] pk) short
  exact ⟨same.mapped (span (by decide +kernel)) verify, ex, safe,
    same.mapped (span (by decide +kernel)) stub, exec, clear, slot,
    (same.read (span (by decide))).trans value, gap, even⟩

/-- The verifier retains its interpreter text, warm guards and canary. -/
theorem environment :
    Environment permissions (memory sig pk) coreRV64EvalScriptBase sp (regs 15)
      0x6028 0xc0ffee := by
  have h := VerifySplitFixture.environment (sig := []) small
  have same := keep (VerifySplitFixture.memory [] pk) short
  exact { h with
    warm := { h.warm with
      text := same.mapped (span (by decide +kernel)) h.warm.text
      guard := same.mapped (span (by decide +kernel)) h.warm.guard
      zero := guard short (span (by decide)) h.warm.zero
      one := guard short (span (by decide)) h.warm.one
      no := guard short (span (by decide)) h.warm.no
      yes := guard short (span (by decide)) h.warm.yes }
    ptr := ⟨h.ptr.1, (same.read (span (by decide))).trans h.ptr.2.1, h.ptr.2.2⟩
    value := ⟨h.value.1, (same.read (span (by decide))).trans h.value.2.1, h.value.2.2⟩ }

/-- The witness guard stays initialized in the new caller. -/
theorem ready : WitnessReady permissions (memory sig pk) 0 sp := by
  have h := VerifySplitFixture.ready (sig := []) small
  refine ⟨h.1, ?_, h.2.2⟩
  rw [memory, (keep _ short).read (span (by decide))]
  exact h.2.1

/-- The linked dispatch table remains mapped at its protected address. -/
theorem dispatch : DupTable permissions live (memory sig pk) 0 sp low (regs 15) := by
  have h := VerifySplitFixture.dispatch (sig := []) small
  exact ⟨(keep _ short).mapped (span (by decide +kernel)) h.1, h.2⟩

/-- The first interpreter call receives the original external bytes,
disjoint from the local frame and its reader scratch area. -/
theorem unlocking :
    Locking permissions (memory sig pk) coreRV64EvalScriptBase sp (regs 15)
      0x6028 (regs 10) src (src + word sig.length) sig := by
  have same := keep (VerifySplitFixture.memory [] pk) short
  obtain ⟨storage, view⟩ := Core.FullUnlock.scripts (VerifySplitFixture.memory [] pk) short
  have h := VerifySplitFixture.locking (sig := []) small
  have loc : src.toNat = 0x14000 := rfl
  have clear : (Eval.slots (child sp)).Clear 112 src sig.length := by
    have t : (child sp).toNat = 0x7660 := by decide
    unfold Eval.slots
    exact ⟨away (by dsimp; omega), away (by dsimp; omega), away (by dsimp; omega)⟩
  exact ⟨storage, view, access (by decide), access (by decide),
    outside (by decide), outside (by omega),
    { h.reader with
      script := clear
      byte := access (by decide)
      code := same.mapped (span (by decide +kernel)) h.reader.code
      cell := ⟨h.reader.cell.1, (same.read (span (by decide))).trans h.reader.cell.2.1,
        h.reader.cell.2.2⟩ }, h.text⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Full
