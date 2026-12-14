import BtcLean.Impl.ISA.Core.SequenceWitness
import BtcLean.Impl.ISA.RV64.VerifySequenceFixtureEntry

/-!
  # A represented witness header in the RV64 Core caller

  Set a3 to 0x801. The existing a2 points to the supplied witness
  projection. The header stores are disjoint from the original code,
  guards, user stack and two script objects.

  Checked claims:
  * The linked verifier, interpreter and memset import remain available.
  * The reader, canary and initialized guards retain their values.
  * Both script ranges survive unchanged.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySequenceFixture.Witness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open Core.SequenceWitness (install cursors flags apart)
open Verify
open VerifyWitness (sp low fill away)
open VerifySequencePool (permissions respond fills)
open Tokenizer (word)

set_option maxRecDepth 32768

variable {bytes : List UInt8} {empty : Bool}

/-- Only the WITNESS and P2SH flags are enabled. -/
def regs (j : Nat) : Word := if j = 13 then 0x801 else VerifySequenceFixture.regs j

/-- The selected witness contributes only its emptiness bit. -/
def memory (bytes : List UInt8) (empty : Bool) : Memory :=
  install (VerifySequenceFixture.memory bytes) empty

private theorem guard {a : Word} (gap : DisjointRead Core.SequenceWitness.address 24 a 1)
    (h : Eval.Initialized permissions (VerifySequenceFixture.memory bytes) (child sp) a) :
    Eval.Initialized permissions (memory bytes empty) (child sp) a := by
  refine ⟨h.1, h.2.1, ?_⟩
  rw [memory, Core.SequenceWitness.frame _ _ _ _ gap]
  exact h.2.2

variable (small : bytes.length ≤ 10000)
include small

/-- The original VerifyScript and memset stub remain loaded,
with the same resolved fill target. -/
theorem loaded : Loaded permissions (memory bytes empty) 0 sp (regs 15) fill := by
  obtain ⟨verify, ex, safe, stub, exec, clear, slot, value, gap, even⟩ :=
    VerifySequenceFixture.loaded small
  have same := Core.SequenceWitness.frame (VerifySequenceFixture.memory bytes) empty
  exact ⟨same.mapped (apart (by decide +kernel)) verify, ex, safe,
    same.mapped (apart (by decide +kernel)) stub, exec, clear, slot,
    (same _ _ (apart (by decide))).trans value, gap, even⟩

/-- The interpreter images, TLS indirection, canary and guard bytes survive. -/
theorem environment :
    Environment permissions (memory bytes empty) coreRV64EvalScriptBase sp (regs 15)
      0x6028 0xc0ffee := by
  have h := VerifySequenceFixture.environment small
  have same := Core.SequenceWitness.frame (VerifySequenceFixture.memory bytes) empty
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

/-- The static witness guard and the empty unlocking script still read back. -/
theorem original :
    WitnessReady permissions (memory bytes empty) 0 sp ∧
    EmptyScript permissions (memory bytes empty) sp (regs 15) (regs 10) := by
  have same := Core.SequenceWitness.frame (VerifySequenceFixture.memory bytes) empty
  have init := VerifySequenceFixture.ready small
  have sig := VerifySequenceFixture.unlocking small
  refine ⟨⟨init.1, ?_, init.2.2⟩, ⟨sig.1.1, sig.1.2.1, ?_⟩, sig.2⟩
  · rw [memory, same _ _ (apart (by decide))]
    exact init.2.1
  rw [memory, same _ _ (apart (by decide))]
  exact sig.1.2.2

/-- The biased size, external data and GetScriptOp mapping still
represent the same locking script at the call. -/
theorem locking : Locking permissions (memory bytes empty) coreRV64EvalScriptBase
    sp (regs 15) 0x6028 (regs 11) 0x10000 (0x10000 + word bytes.length) bytes := by
  have h := VerifySequenceFixture.locking small
  have same := Core.SequenceWitness.frame (VerifySequenceFixture.memory bytes) empty
  have loc : (0x10000 : Word).toNat = 0x10000 := rfl
  have safe : DisjointRead Core.SequenceWitness.address 24 0x10000 bytes.length :=
    apart (by omega)
  exact { h with
    storage := h.storage.after same (apart (by decide))
    view := h.view.after fun _ i => same.byte safe i
    reader := { h.reader with
      code := same.mapped (apart (by decide +kernel)) h.reader.code
      cell := ⟨h.reader.cell.1, (same _ _ (apart (by decide))).trans h.reader.cell.2.1,
        h.reader.cell.2.2⟩ } }

end BtcLean.Impl.ISA.RV64.VerifySequenceFixture.Witness
