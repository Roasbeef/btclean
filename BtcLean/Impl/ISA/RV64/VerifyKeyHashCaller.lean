import BtcLean.Impl.ISA.RV64.VerifyKeyHashCopy

/-!
  # The two live RV64 return frames

  The two prologues save different registers. We keep the original
  locking call along with both save areas and the canary reads.

  Checked claims:
  * A bounded memory effect preserves both frames.
  * A checked GetScriptOp call also retains both frames.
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
open VerifySequenceFixture (imageIndex executable ordered)
open EngineWitness (Segment)
open Core.StackItems (Items)
open Tokenizer (Keeps)

open VerifySequenceFixture (regs)
open BtcLean.Impl.ISA.SpendImages (coreRV64VerifyScriptBase)

/-- The unchanged return state for the verifier and the locking
interpreter. The call ties both frames to the same registers. -/
structure Caller (r : Nat → Word) (m : Memory) : Prop where
  /-- These registers entered the locking interpreter. -/
  call : ∃ u, Verify.EvalCall coreRV64VerifyScriptBase sp 0x6028 regs 328 (regs 11) 344 u ∧
    u.regs = r
  /-- The interpreter still has the registers saved in its prologue. -/
  inner : ∃ saved, Eval.Saved saved (child sp) 0xc0ffee r ∧
    Verify.Keeps (child sp) 1624 1744 saved m
  /-- The verifier still has the registers saved in its prologue. -/
  outer : Verify.Saved m sp 0xc0ffee regs
  /-- No allocation belongs to the optional copy of the verifier stack. -/
  copy : Verify.EmptyCopy m sp
  /-- The linked guard pointer still names the thread guard. -/
  cell : readLE m (coreRV64EvalScriptBase + 0x6bba48) 8 = 0x6028
  /-- The guard equals both saved canaries. -/
  key : readLE m 0x6028 8 = 0xc0ffee
  /-- The verifier saved the disabled P2SH branch before the locking call. -/
  plain : readLE m (sp + 8) 8 = 0

variable {heap : Memory}

/-- The save area, the routing bit and the external words suffice to
retain the verifier and interpreter frames. -/
theorem Caller.after (h : Caller r m)
    (inner : Verify.Keeps (child sp) 1624 1744 m heap)
    (bit : readLE heap (sp + 8) 8 = readLE m (sp + 8) 8)
    (ext : ∀ a : Word, a.toNat + 8 ≤ 0x1000000 →
      a.toNat + 8 ≤ 0x7000 ∨ 0x7d80 ≤ a.toNat → readLE heap a 8 = readLE m a 8) :
    Caller r heap := by
  obtain ⟨saved, store, kept⟩ := h.inner
  have hi : Verify.Keeps sp 80 720 m heap := by
    intro off lo bound
    apply ext <;> rw [BitVec.toNat_add, show sp.toNat = 0x7d30 from rfl] <;> omega
  exact ⟨h.call, ⟨saved, store, kept.trans inner⟩, h.outer.after (fun i lo => hi i (by omega)),
    ⟨(hi 80 (by decide) (by decide)).trans h.copy.1,
      (hi 88 (by decide) (by decide)).trans h.copy.2.1,
      (hi 96 (by decide) (by decide)).trans h.copy.2.2⟩,
    (ext _ (by decide) (by decide)).trans h.cell, (ext _ (by decide) (by decide)).trans h.key,
    bit.trans h.plain⟩

/-- A common frame for both returns excludes the entire scratch
region and the current stack header. -/
def PreservesCaller (m heap : Memory) : Prop :=
  ∀ a : Word, a.toNat + 8 ≤ 0x1000000 →
    (a.toNat + 8 ≤ 0x7000 ∨ 0x7cb8 ≤ a.toNat) →
    (a.toNat + 8 ≤ 0x7d68 ∨ 0x7d80 ≤ a.toNat) → readLE heap a 8 = readLE m a 8

/-- The common frame protects all information needed by both callers. -/
theorem Caller.change (h : Caller r m) (same : PreservesCaller m heap) : Caller r heap := by
  apply h.after
  · intro i lo hi
    apply same <;> rw [BitVec.toNat_add, show (child sp).toNat = 0x7660 from rfl] <;> omega
  · exact same _ (by decide) (by decide) (by decide)
  intro a bound safe
  exact same _ bound (by omega) (by omega)

/-- Reading the next token retains both frames and the static guard. -/
theorem Caller.read {keep : Word → Prop} (h : Caller r m)
    (sub : ∀ a, live a → keep a) (run : Kept keep (child sp) m heap) :
    Caller r heap := by
  apply h.after
  · intro i lo hi
    exact run.slot ((kept (by decide)).mono sub) i hi (by omega) (by omega)
  · exact run.external ((kept (by decide)).mono sub) (away (by decide)) (away (by decide))
  intro a fit outside
  exact run.external ((kept fit).mono sub)
    (away (by change 0x75f0 + 112 ≤ _ ∧ _ ∧ (0x75f0 + 112 ≤ _ ∨ _ ≤ 0x75f0); omega))
    (away (by change 0x7660 + 1744 ≤ _ ∧ _ ∧ (0x7660 + 1744 ≤ _ ∨ _ ≤ 0x7660); omega))

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
