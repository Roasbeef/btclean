import BtcLean.Impl.ISA.RV64.VerifyKeyHashStatic

/-!
  # The RV64 Core loop fields across token reads and dispatch

  Separate the cursor and output vector from the control words
  needed across repeated charged opcodes.

  Checked claims:
  * The locking signature inputs survive reads and the opcode charge.
  * A reader leaves the control words intact.
  * The dispatch store advances only the opcode count.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (readable writable access)
open Tokenizer (word)

set_option maxRecDepth 65536

variable {r : Nat → Word} {m : Memory}

open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)

variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
  {x z v w u y t : State} {one two three : Memory}
open Eval.Dup (LoopRegs)
open BtcLean.Impl.ISA.TokenizerImages

variable {s a b c out : State} {fourth : Memory}

open Core.SequencePool (headers payload)
open VerifySequencePool (respond)
open BtcLean.Impl.ISA.SpendImages
open Scan (Framed)
open Eval.Payload.Sequence (protectSpan)
open Core.StackItems (regionSpan)

open Eval.Payload.Sequence (protect retain retainedSpan Store Registers)
open Core.StackItems (prior)
open Eval.Payload (Kept)
open Eval.Payload.Sequence (during duringSpan)

variable {count : Nat} {heap : Memory}

/-- The active base-version loop retains the reader references,
enabled mask, charge, balanced conditional depth and empty alt stack. -/
def Controls (m : Memory) (count : Nat) (flags : Word := 0) : Prop :=
  Eval.References m (child sp) ∧ readLE m (child sp + 64) 8 = Eval.enabledMask ∧
    readLE m (child sp + 72) 8 = word count ∧ readLE m (child sp + 96) 8 = 0 ∧
    readLE m (child sp + 112) 8 = 0 ∧ readLE m (child sp + 336) 8 = 0 ∧
    readLE m (child sp + 344) 8 = 0 ∧ LockSlots m flags

variable {flags : Word}

/-- All control fields lie outside the three reader results. -/
theorem Controls.after (h : Controls m count flags)
    (same : ∀ i : Nat, i + 8 ≤ 352 → i + 8 ≤ 204 ∨ 336 ≤ i →
      readLE heap (child sp + word i) 8 = readLE m (child sp + word i) 8) :
    Controls heap count flags := by
  obtain ⟨⟨a, b, c⟩, mask, cost, depth, policy, first, last, slots⟩ := h
  exact ⟨⟨(same 24 (by decide) (by decide)).trans a, (same 32 (by decide) (by decide)).trans b,
      (same 40 (by decide) (by decide)).trans c⟩, (same 64 (by decide) (by decide)).trans mask,
    (same 72 (by decide) (by decide)).trans cost, (same 96 (by decide) (by decide)).trans depth,
    (same 112 (by decide) (by decide)).trans policy,
    (same 336 (by decide) (by decide)).trans first, (same 344 (by decide) (by decide)).trans last,
    slots.after ⟨same 48 (by decide) (by decide), same 56 (by decide) (by decide),
      same 80 (by decide) (by decide), same 88 (by decide) (by decide)⟩⟩

/-- Reading another token keeps all control fields intact. -/
theorem Controls.read {keep : Word → Prop} (h : Controls m count flags)
    (frame : Span keep (child sp) 1744) (run : Kept keep (child sp) m heap) :
    Controls heap count flags := by
  apply h.after
  intro i hi outside
  have small : (word i).toNat = i := by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact run.slot frame _ (by omega) (by omega) (by omega)

/-- Charging a single opcode changes only the count among
the control fields. -/
theorem Controls.charge (h : Controls m count flags) :
    Controls (Eval.charged m (child sp) count) (count + 1) flags := by
  obtain ⟨refs, mask, _, depth, policy, first, last, slots⟩ := h
  have keep : Eval.SigKept (child sp) m (Eval.charged m (child sp) count) := by
    simp (disch := decide) only [Eval.SigKept, Eval.charged, DisjointRead.read_field, true_and]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, slots.after keep⟩
  · simp (disch := decide) only [Eval.charged, Eval.References, DisjointRead.read_field]
    exact refs
  · rw [Eval.charged, DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    exact mask
  · exact readLE_store64 ..
  all_goals rwa [Eval.charged, DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
