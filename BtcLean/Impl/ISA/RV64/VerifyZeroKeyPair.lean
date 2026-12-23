import BtcLean.Impl.ISA.RV64.VerifyZeroKeyUnlock
import BtcLean.Impl.ISA.RV64.VerifyNullBackup

/-!
  # Copying an empty key to the RV64 verifier's saved stack

  The backup loop handles a null slot without a payload allocation.
  The signature can require a transfer, while the last slot always
  advances directly to installation.

  Checked claims:
  * The caller copies exactly two headers in their original order.
  * The only possible payload allocation is for the signature.
  * Neither iteration writes outside the backup region.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Scan (Framed)
open Verify
open VerifyWitness (sp)
open VerifySequencePool (permissions)
open SequencePool (headers payload)

set_option maxRecDepth 65536

variable {r : Nat → Word} {s t : State} {xs : List UInt8}

/-- The signature uses the indicated payload slot exactly when it
contains at least one byte. -/
def signaturePtr (ptr : Word) (xs : List UInt8) : Word :=
  if xs = [] then 0 else ptr

/-- The signature copy allocates only for a positive length. -/
def ViaSignatureCopy (xs : List UInt8) (s t : State) : Prop :=
  if xs = [] then CheckedTrace permissions s t
  else ViaBackupItem backup (payload 0) xs.length s t

/-- The first iteration copies the signature, allocating a payload
only for a nonempty input. The next PC selects the second iteration. -/
theorem backupFirstSignature (code : BackupCode s.mem)
    (pc : s.pc = coreRV64VerifyScriptBase + 834) (live : Live r sp 0x6028 s.regs)
    (dst : s.regs 21 = backup) (source : s.regs 22 = headers 2)
    (limit : s.regs 27 = headers 2 + 48)
    (read : Span permissions.readable (headers 2) 24)
    (bound : xs.length ≤ 520)
    (bytes : 0 < xs.length → Span permissions.readable (payload 0) xs.length)
    (left : Output.Holds s.mem (headers 2) (signaturePtr (payload 0) xs)
      (signaturePtr (payload 0) xs + word xs.length) xs) :
    let ptr := signaturePtr (buffer backup) xs
    ∃ u, ViaSignatureCopy xs s u ∧ u.pc = coreRV64VerifyScriptBase + 834 ∧
      Live r sp 0x6028 u.regs ∧ u.regs 18 = s.regs 18 ∧ u.regs 26 = s.regs 26 ∧
      u.regs 27 = headers 2 + 48 ∧ u.regs 21 = backup + 24 ∧ u.regs 22 = headers 2 + 24 ∧
      Output.Holds u.mem backup ptr (ptr + word xs.length) xs ∧ Framed s.mem u.mem backup 3072 := by
  have one : BackupSlot backup := .inl rfl
  by_cases empty : xs = []
  · subst xs
    obtain ⟨u, first, next, held, witness, stack, stop, dest, cursor, copied, effect⟩ :=
      copyNullElement code.text (dst.symm ▸ one.safe.1) (source.symm ▸ read)
        (by rw [source]; decide) (dst.symm ▸ one.write.1) (dst.symm ▸ one.write.2)
        live (by rw [dst, source]; exact (one.before (n := 0) (by decide) (by decide)).1)
        (by rw [source]; exact left.1.1) (by rw [source]; exact left.1.2.1) code.ex
    rw [← pc] at first
    rw [limit, source, ite_eq_right (by decide)] at next
    rw [dst] at dest copied effect
    rw [source] at cursor
    exact ⟨u, first, next, held, witness, stack, stop.trans limit, dest, cursor,
      ⟨copied, by simp⟩, one.frame (n := 0) (by decide) (fun a k gap _ => effect a k gap)⟩
  have pos := List.length_pos_of_ne_nil empty
  simp only [signaturePtr, ite_eq_right empty] at left
  have item : BackupItem s.mem (headers 2) (payload 0) xs :=
    ⟨pos, bound, read, by decide, bytes pos, by decide, by
      change 0x4000000 + xs.length ≤ 0x4300000
      omega, left⟩
  obtain ⟨u, first, next, held, witness, stack, stop, dest, cursor, copied, effect⟩ :=
    backupStep code pc live one dst source item
  rw [limit, ite_eq_right (by decide)] at next
  simp only [ViaSignatureCopy, signaturePtr, ite_eq_right empty]
  exact ⟨u, first, next, held, witness, stack, stop.trans limit, dest, cursor,
    copied, one.frame bound effect⟩

/-- The first iteration is followed by the direct empty-key copy. -/
def ViaZeroKeyPair (xs : List UInt8) (s t : State) : Prop :=
  ∃ u, ViaSignatureCopy xs s u ∧ u.pc = coreRV64VerifyScriptBase + 834 ∧
    CheckedTrace permissions u t

/-- The second iteration installs the null key and directly reaches
the installation block with the preceding signature intact. -/
theorem backupZeroKeyPair (code : BackupCode s.mem)
    (pc : s.pc = coreRV64VerifyScriptBase + 834) (live : Live r sp 0x6028 s.regs)
    (dst : s.regs 21 = backup) (source : s.regs 22 = headers 2)
    (limit : s.regs 27 = headers 2 + 48)
    (read : Span permissions.readable (headers 2) 48)
    (bound : xs.length ≤ 520)
    (bytes : 0 < xs.length → Span permissions.readable (payload 0) xs.length)
    (left : Output.Holds s.mem (headers 2) (signaturePtr (payload 0) xs)
      (signaturePtr (payload 0) xs + word xs.length) xs)
    (right : Output.Header s.mem (headers 2 + 24) 0 0 0) :
    let ptr := signaturePtr (buffer backup) xs
    ∃ t, ViaZeroKeyPair xs s t ∧ t.pc = coreRV64VerifyScriptBase + 956 ∧
      Live r sp 0x6028 t.regs ∧ t.regs 18 = s.regs 18 ∧ t.regs 26 = s.regs 26 ∧
      Output.Holds t.mem backup ptr (ptr + word xs.length) xs ∧
      Output.Header t.mem (backup + 24) 0 0 0 ∧ Framed s.mem t.mem backup 3072 := by
  obtain ⟨u, first, next, held, witness, stack, stop, dest, cursor, copied, frame⟩ :=
    backupFirstSignature code pc live dst source limit
      (by simpa using read.field 0 24 (by decide)) bound bytes left
  have two : BackupSlot (backup + 24) := .inr rfl
  have rightGap : DisjointRead backup 3072 (headers 2 + 24) 24 :=
    EngineWitness.separate (by decide) (by decide) (.inr (by decide))
  have item := right.after (fun i hi => frame _ _ (rightGap.field i 8 hi))
  have image := code.stored frame
  obtain ⟨t, second, done, regs, key, main, _, _, _, empty, change⟩ :=
    copyNullElement image.text (dest.symm ▸ two.safe.1)
      (cursor.symm ▸ read.field 24 24 (by decide)) (by rw [cursor]; decide)
      (dest.symm ▸ two.write.1) (dest.symm ▸ two.write.2) held
      (by rw [dest, cursor]; exact (two.before (n := 0) (by decide) (by decide)).1)
      (by rw [cursor]; exact item.1) (by rw [cursor]; exact item.2.1) image.ex
  rw [← next] at second
  rw [stop, cursor, ite_eq_left (by decide)] at done
  rw [dest] at empty change
  have head : DisjointRead (backup + 24) 24 backup 24 :=
    EngineWitness.separate (by decide) (by decide) (.inr (by decide))
  have data : DisjointRead (backup + 24) 24 (signaturePtr (buffer backup) xs) xs.length := by
    by_cases nil : xs = []
    · simp [nil, DisjointRead]
    rw [signaturePtr, ite_eq_right nil]
    exact EngineWitness.separate (by decide)
      (BackupSlot.space (slot := backup) (.inl rfl) bound).2.1.1 (.inl (by decide))
  have whole := two.frame (n := 0) (by decide) (fun a k gap _ => change a k gap)
  exact ⟨t, ⟨u, first, next, second⟩, done, regs, key.trans witness, main.trans stack,
    ⟨copied.1.after (fun i hi => change _ _ (head.field i 8 hi)),
      fun i hi => (change.byte data hi).trans (copied.2 i hi)⟩, empty,
    fun a k gap => (whole _ _ gap).trans (frame _ _ gap)⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
