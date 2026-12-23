import BtcLean.Impl.ISA.RV64.VerifyBackupPreserved
import BtcLean.Impl.ISA.RV64.VerifyZeroKeyLock

/-!
  # Framing the saved signature and null key

  Checked claims:
  * Preserving the outer header and saved region retains the backup, including the null slot.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)

set_option maxRecDepth 65536

open BtcLean.Impl.ISA.TokenizerImages
open Verify
variable {m heap : Memory} {a : Word}
open BtcLean.Script (Flags)
variable {flags : Flags}
variable {right : List UInt8}

/-- The saved copy survives when the three header words and the
owned backup region keep their values. -/
theorem SavedZeroKey.withHeader (h : SavedZeroKey flags m right)
    (size : right.length ≤ 520)
    (header : ∀ i : Nat, i + 8 ≤ 24 →
      readLE heap (sp + 80 + word i) 8 = readLE m (sp + 80 + word i) 8)
    (store : KeepsRegion m heap backup 3072) :
    SavedZeroKey flags heap right := by
  unfold SavedZeroKey at h ⊢
  split at h
  · rename_i enabled
    rw [ite_eq_left enabled]
    refine { h with
      header := h.header.after header
      entries := h.entries.after (StackItems.headersOfReads ?_) ?_ }
    · intro i k fit
      change i + k ≤ 48 at fit
      exact store i k (by omega)
    intro a data member i hi
    simp only [savedZeroKey, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at member
    rcases member with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have pos : data.length > 0 := by omega
      have nonempty := List.ne_nil_of_length_pos pos
      rw [signaturePtr, ite_eq_right nonempty]
      have addr : buffer backup + word i = backup + word (1024 + i) := by
        rw [word, word, BitVec.ofNat_add, ← BitVec.add_assoc]
        rfl
      rw [addr]
      exact store.byte (by omega)
    · simp at hi
  · rename_i disabled
    rw [ite_eq_right disabled]
    exact ⟨(header 0 (by decide)).trans h.1, (header 8 (by decide)).trans h.2.1,
      (header 16 (by decide)).trans h.2.2⟩

/-- A preserved saved header and backup region retain both signatures
and keys in their original slots, including every one-byte case. -/
theorem SavedZeroKey.after (h : SavedZeroKey flags m right)
    (size : right.length ≤ 520)
    (header : KeepsRegion m heap (sp + 80) 24) (store : KeepsRegion m heap backup 3072) :
    SavedZeroKey flags heap right := by
  exact h.withHeader size (fun i hi => header i 8 hi) store

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
