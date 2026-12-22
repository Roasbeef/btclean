import BtcLean.Impl.ISA.RV64.VerifyBackupSpace

/-!
  # RV64 copy code and its two library entries

  The copy loop only needs the verifier, the allocator and the
  resolved move stub. Writes to the stack spills or the saved
  stack cannot change those bytes.

  Checked claims:
  * The mapped images survive writes outside their interval.
  * Both backup slot headers lie above the verifier and jump slot.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp allocate)
open VerifySequencePool (permissions respond)

set_option maxRecDepth 65536

open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open Verify

variable {r : Nat → Word} {m heap : Memory} {s t : State}
  {slot src buf a : Word} {xs : List UInt8} {n : Nat}

/-- The fetched verifier bytes and the two external entry points for
the nonempty stack backup are available at their linked addresses. -/
structure BackupCode (m : Memory) : Prop where
  /-- The loaded verifier contains the copy loop. -/
  text : Text.Mapped coreRV64VerifyScriptBase verdictCode m
  /-- Every byte in the loop is executable. -/
  ex : TextAccess permissions coreRV64VerifyScriptBase verdictCode.size
  /-- The allocator entry is mapped at the actual call target. -/
  allocator : Text.Mapped coreRV64OperatorNewBase coreRV64OperatorNew m
  /-- The loader permits execution of the allocator entry. -/
  entry : TextAccess permissions coreRV64OperatorNewBase coreRV64OperatorNew.size
  /-- The move stub resolves to the runtime's move service. -/
  library : Memmove.Resolved permissions 0 0x5300 m

/-- A write wholly outside the linked images and jump slot preserves
the inputs of the following iteration. -/
theorem BackupCode.after (code : BackupCode m) (change : Framed m heap a n)
    (apart : ∀ b : Word, ∀ k, 0x60000 ≤ b.toNat → b.toNat + k ≤ 0x1000000 →
      DisjointRead a n b k) : BackupCode heap := by
  obtain ⟨stub, ex, slot, jump, even⟩ := code.library
  exact ⟨change.mapped (apart _ _ (by decide) (by decide +kernel)) code.text, code.ex,
    change.mapped (apart _ _ (by decide) (by decide +kernel)) code.allocator, code.entry,
    change.mapped (apart _ _ (by decide) (by decide +kernel)) stub, ex, slot,
    (change _ _ (apart _ _ (by decide) (by decide))).trans jump, even⟩

/-- Writes in the 24-byte spill area leave all three images intact. -/
theorem BackupCode.spilled (code : BackupCode m) (change : Framed m heap sp 24) :
    BackupCode heap := by
  apply code.after change
  intro b k lo hi
  exact EngineWitness.separate (by decide) (hi.trans (by decide)) (.inl
    (le_trans (by decide : sp.toNat + 24 ≤ 0x60000) lo))

/-- Writes to the saved stack preserve all three images. -/
theorem BackupCode.stored (code : BackupCode m) (change : Framed m heap backup 3072) :
    BackupCode heap := by
  apply code.after change
  intro b k _ hi
  exact EngineWitness.separate (by decide) (hi.trans (by decide)) (.inr (hi.trans (by decide)))

/-- Both header writes preserve the fetched code and the move target. -/
theorem BackupSlot.safe (h : BackupSlot slot) :
    DisjointRead slot 24 coreRV64VerifyScriptBase verdictCode.size ∧
    DisjointRead slot 24 (0 + coreRV64MemmoveSlot) 8 :=
  ⟨(h.before (n := 1) (by decide) (by decide +kernel)).1,
    (h.before (n := 1) (by decide) (by decide)).1⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
