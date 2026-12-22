import BtcLean.Impl.ISA.RV64.VerifyBackupOwned
import BtcLean.Impl.ISA.RV64.VerifyCopyInstall

/-!
  # Installing the RV64 stack backup

  The verifier reloads the allocated pointer and the actual byte
  count. The single header write leaves both new items untouched.

  Checked claims:
  * Both installed end pointers are the allocated base plus 48.
  * The verifier resumes at the common locking-script preparation block.
  * The saved signature and key remain owned and exact.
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
open VerifySequenceFixture (frames live bounded kept outside)
open VerifyWitness (low away fill)
open SequencePool (headers Earlier)
open StackItems (Items)
open BtcLean.Script (Flags)

variable {sig pk : List UInt8} {flags : Flags} {tokens : List Script.Token}
  {array ptr address : Word} {capacity : Nat} {items : Items}
  {signature key : Script.Token}

variable {left right : List UInt8}

private theorem retained {slot : Word}
    (h : Output.Holds m slot (buffer slot) (buffer slot + word xs.length) xs)
    (valid : BackupSlot slot) (bound : xs.length ≤ 520)
    (write : Framed m heap (sp + 80) 24) :
    Output.Holds heap slot (buffer slot) (buffer slot + word xs.length) xs := by
  obtain ⟨head, data⟩ := valid.before bound (a := sp + 80) (k := 24) (by decide)
  exact ⟨h.1.after (fun i hi => write _ _ (head.flip.field i 8 hi)),
    fun i hi => (write.byte data.flip hi).trans (h.2 i hi)⟩

/-- The two end pointers are computed from the original 48-byte
request. Both saved items survive the three stores into the outer
header and remain available at the common continuation. -/
theorem publishBackup (code : BackupCode s.mem)
    (pc : s.pc = coreRV64VerifyScriptBase + 956) (args : Live r sp 0x6028 s.regs)
    (count : readLE s.mem sp 8 = 48) (pointer : readLE s.mem (sp + 16) 8 = backup)
    (pos : 0 < left.length) (small : left.length ≤ 520)
    (nonempty : 0 < right.length) (bound : right.length ≤ 520)
    (first : Output.Holds s.mem backup (buffer backup) (buffer backup + word left.length) left)
    (second : Output.Holds s.mem (backup + 24) (buffer (backup + 24))
      (buffer (backup + 24) + word right.length) right) :
    ∃ t, CheckedTrace permissions s t ∧ t.pc = coreRV64VerifyScriptBase + 254 ∧
      Live r sp 0x6028 t.regs ∧ t.regs 18 = s.regs 18 ∧ t.regs 26 = s.regs 26 ∧
      BackupStack t.mem left right ∧ Framed s.mem t.mem (sp + 80) 24 := by
  have safe : DisjointRead sp 104 coreRV64VerifyScriptBase verdictCode.size :=
    EngineWitness.separate (by decide) (by decide +kernel) (.inl (by decide))
  obtain ⟨t, path, next, liveArgs, witness, main, header, writes⟩ :=
    installCopyBytes code.text safe frames.1 frames.2.1 (by decide) args count pointer code.ex
  rw [← pc] at path
  exact ⟨t, path, next, liveArgs, witness, main, backupStack pos small nonempty bound header
    (retained first (.inl rfl) small writes) (retained second (.inr rfl) bound writes), writes⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
