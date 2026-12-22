import BtcLean.Impl.ISA.RV64.VerifyNullBackup
import BtcLean.Impl.ISA.RV64.VerifyBackupInstall

/-!
  # Publishing the RV64 saved stack with a null first element

  Checked claims:
  * All three saved pointers are installed without changing the saved key.
  * The verifier retains the original witness and main stack registers.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open VerifySequencePool (permissions)

set_option maxRecDepth 65536

open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open Verify
variable {r : Nat → Word} {s t : State} {a : Word} {n : Nat}
open VerifySequenceFixture (frames)
variable {right : List UInt8}

/-- Publishing the two occupied slots preserves the empty first vector
and the exact key in the second vector. -/
theorem publishNullBackup (code : BackupCode s.mem)
    (pc : s.pc = coreRV64VerifyScriptBase + 956) (args : Live r sp 0x6028 s.regs)
    (count : readLE s.mem sp 8 = 48) (pointer : readLE s.mem (sp + 16) 8 = backup)
    (nonempty : 0 < right.length) (bound : right.length ≤ 520)
    (first : Output.Header s.mem backup 0 0 0)
    (second : Output.Holds s.mem (backup + 24) (buffer (backup + 24))
      (buffer (backup + 24) + word right.length) right) :
    ∃ t, CheckedTrace permissions s t ∧ t.pc = coreRV64VerifyScriptBase + 254 ∧
      Live r sp 0x6028 t.regs ∧ t.regs 18 = s.regs 18 ∧ t.regs 26 = s.regs 26 ∧
      NullBackup t.mem right ∧ Framed s.mem t.mem (sp + 80) 24 := by
  have safe : DisjointRead sp 104 coreRV64VerifyScriptBase verdictCode.size :=
    EngineWitness.separate (by decide) (by decide +kernel) (.inl (by decide))
  obtain ⟨t, path, next, liveArgs, witness, main, header, writes⟩ :=
    installCopyBytes code.text safe frames.1 frames.2.1 (by decide) args count pointer code.ex
  rw [← pc] at path
  have one : BackupSlot backup := .inl rfl
  have two : BackupSlot (backup + 24) := .inr rfl
  have clear := (one.before (n := 0) (by decide) (a := sp + 80) (k := 24) (by decide)).1
  obtain ⟨head, data⟩ := two.before bound (a := sp + 80) (k := 24) (by decide)
  refine ⟨t, path, next, liveArgs, witness, main, nullBackup nonempty bound header
    (first.after fun i hi => writes _ _ (clear.flip.field i 8 hi)) ?_, writes⟩
  exact ⟨second.1.after (fun i hi => writes _ _ (head.flip.field i 8 hi)),
    fun i hi => (writes.byte data.flip hi).trans (second.2 i hi)⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
