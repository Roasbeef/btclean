import BtcLean.Impl.ISA.RV64.VerifyZeroKeyPair
import BtcLean.Impl.ISA.RV64.VerifyNullInstall

/-!
  # Installing the saved RV64 signature and empty key

  The saved array always occupies 48 bytes. If the original signature
  was empty the array contains two null headers and no allocation for
  either payload.

  Checked claims:
  * The saved stack owns its array and the exact set of live buffers.
  * Installation preserves both headers, signature bytes and caller.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Scan (Framed)
open Verify
open VerifyWitness (sp)
open VerifySequencePool (permissions)
open VerifySequenceFixture (frames)
open StackItems

set_option maxRecDepth 65536

variable {r : Nat → Word} {s t : State} {xs : List UInt8} {m : Memory}

/-- The saved vector contains a copy of the signature and a null key. -/
def savedZeroKey (xs : List UInt8) : Items :=
  [(signaturePtr (buffer backup) xs, xs), (0, [])]

/-- The saved stack owns two headers and at most one payload. -/
structure ZeroKeyBackup (m : Memory) (xs : List UInt8) : Prop where
  /-- All three vector pointers describe two occupied slots. -/
  header : Output.Header m (sp + 80) backup (backup + 48) (backup + 48)
  /-- The saved array is independent of the signature and main stack. -/
  slots : Heap.Fresh (withItems below (savedZeroKey xs)) permissions.readable
    permissions.writable 0 0 backup 48
  /-- Every nonempty item owns an independent allocation. -/
  owned : Backed below permissions.readable permissions.writable (savedZeroKey xs)
  /-- The saved entries are identical to the original two pushes. -/
  entries : Contents m backup (savedZeroKey xs)

/-- Only a nonempty signature requires a saved payload allocation.
Both saved headers lie outside every earlier allocation. -/
theorem zeroKeyBackup (bound : xs.length ≤ 520)
    (header : Output.Header m (sp + 80) backup (backup + 48) (backup + 48))
    (left : Output.Holds m backup (signaturePtr (buffer backup) xs)
      (signaturePtr (buffer backup) xs + word xs.length) xs)
    (right : Output.Header m (backup + 24) 0 0 0) :
    ZeroKeyBackup m xs := by
  have entries : Contents m backup (savedZeroKey xs) := by
    intro i hi
    change i < 2 at hi
    interval_cases i
    · exact left
    · exact ⟨right, by simp [savedZeroKey]⟩
  have one : BackupSlot backup := .inl rfl
  by_cases empty : xs = []
  · subst xs
    refine ⟨header, ?_, ⟨by simp [savedZeroKey, signaturePtr], .nil⟩, entries⟩
    rw [← withItems_buffers]
    change Heap.Fresh (withItems below []) _ _ _ _ _ _
    rw [withItems_nil]
    exact backupSpace
  have pos := List.length_pos_of_ne_nil empty
  have init : Heap.Fresh (withItems below []) permissions.readable permissions.writable
      0 0 backup 48 := by rw [withItems_nil]; exact backupSpace
  have first := one.space bound
  obtain ⟨owner, slots⟩ := Owned.appendWithArray Owned.nil pos init
    (restrictFresh first (by
      rw [withItems_nil]
      rintro x (lo | slot)
      · exact lt_of_lt_of_le lo (by decide)
      exact (SequencePool.region backupSpace.2.1.1 slot).2.trans_le (by decide)))
  have only : buffers (savedZeroKey xs) = [(buffer backup, xs)] := by
    simp [buffers, savedZeroKey, signaturePtr, empty]
  refine ⟨header, ?_, ⟨?_, only.symm ▸ owner⟩, entries⟩
  · rw [← withItems_buffers, only]
    exact slots
  intro a member
  simpa [savedZeroKey, Ne.symm empty] using member

/-- The saved header points to the copied signature and empty key.
The verifier resumes at the shared continuation with its arguments. -/
theorem publishZeroKeyBackup (code : BackupCode s.mem)
    (pc : s.pc = coreRV64VerifyScriptBase + 956) (args : Live r sp 0x6028 s.regs)
    (count : readLE s.mem sp 8 = 48) (pointer : readLE s.mem (sp + 16) 8 = backup)
    (bound : xs.length ≤ 520)
    (first : Output.Holds s.mem backup (signaturePtr (buffer backup) xs)
      (signaturePtr (buffer backup) xs + word xs.length) xs)
    (second : Output.Header s.mem (backup + 24) 0 0 0) :
    ∃ t, CheckedTrace permissions s t ∧ t.pc = coreRV64VerifyScriptBase + 254 ∧
      Live r sp 0x6028 t.regs ∧ t.regs 18 = s.regs 18 ∧ t.regs 26 = s.regs 26 ∧
      ZeroKeyBackup t.mem xs ∧ Framed s.mem t.mem (sp + 80) 24 := by
  have safe : DisjointRead sp 104 coreRV64VerifyScriptBase verdictCode.size :=
    EngineWitness.separate (by decide) (by decide +kernel) (.inl (by decide))
  obtain ⟨t, path, next, liveArgs, witness, main, header, writes⟩ :=
    installCopyBytes code.text safe frames.1 frames.2.1 (by decide) args count pointer code.ex
  rw [← pc] at path
  have one : BackupSlot backup := .inl rfl
  have two : BackupSlot (backup + 24) := .inr rfl
  have clear := (two.before (n := 0) (by decide) (a := sp + 80) (k := 24) (by decide)).1
  obtain ⟨head, data⟩ := one.before bound (a := sp + 80) (k := 24) (by decide)
  refine ⟨t, path, next, liveArgs, witness, main, zeroKeyBackup bound header
    ⟨first.1.after (fun i hi => writes _ _ (head.flip.field i 8 hi)), ?_⟩
    (second.after fun i hi => writes _ _ (clear.flip.field i 8 hi)), writes⟩
  intro i hi
  have eq : signaturePtr (buffer backup) xs = buffer backup :=
    ite_eq_right (List.ne_nil_of_length_pos (Nat.zero_lt_of_lt hi))
  exact (writes.byte (eq.symm ▸ data.flip) hi).trans (first.2 i hi)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
