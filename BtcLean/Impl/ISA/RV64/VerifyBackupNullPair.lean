import BtcLean.Impl.ISA.RV64.VerifyCopyNullElement
import BtcLean.Impl.ISA.RV64.VerifyBackupPair

/-!
  # Copying the empty signature and key into the RV64 P2SH backup

  Checked claims:
  * The two-slot loop copies an empty vector followed by the exact key.
  * Only the nonempty vector requests a payload allocation.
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
open SequencePool (headers)
variable {address : Word} {key : List UInt8}

/-- A null signature uses the direct iteration. Only the second
slot needs a payload allocation and transfer. -/
def ViaNullPair (address : Word) (n : Nat) (s t : State) : Prop :=
  ∃ u, CheckedTrace permissions s u ∧ ViaBackupItem (backup + 24) address n u t

/-- The verifier copies the null signature and then the key. It
reaches the installation block with the saved pair in push order. -/
theorem backupNullPair (code : BackupCode s.mem)
    (pc : s.pc = coreRV64VerifyScriptBase + 834) (live : Live r sp 0x6028 s.regs)
    (dst : s.regs 21 = backup) (source : s.regs 22 = headers 2)
    (limit : s.regs 27 = headers 2 + 48)
    (read : Span permissions.readable (headers 2) 24)
    (left : Output.Header s.mem (headers 2) 0 0 0)
    (right : BackupItem s.mem (headers 2 + 24) address key) :
    ∃ t, ViaNullPair address key.length s t ∧
      t.pc = coreRV64VerifyScriptBase + 956 ∧ Live r sp 0x6028 t.regs ∧
      t.regs 18 = s.regs 18 ∧ t.regs 26 = s.regs 26 ∧
      Output.Header t.mem backup 0 0 0 ∧
      Output.Holds t.mem (backup + 24) (buffer (backup + 24))
        (buffer (backup + 24) + word key.length) key ∧ Framed s.mem t.mem backup 3072 := by
  have one : BackupSlot backup := .inl rfl
  have two : BackupSlot (backup + 24) := .inr rfl
  obtain ⟨u, first, next, held, witness, stack, stop, dest, cursor, copied, effect⟩ :=
    copyNullElement code.text (dst.symm ▸ one.safe.1) (source.symm ▸ read)
      (by rw [source]; decide) (dst.symm ▸ one.write.1) (dst.symm ▸ one.write.2)
      live (by rw [dst, source]; exact (one.before (n := 0) (by decide) (by decide)).1)
      (by rw [source]; exact left.1) (by rw [source]; exact left.2.1) code.ex
  rw [← pc] at first
  rw [limit, source, ite_eq_right (by decide)] at next
  rw [dst] at dest copied effect
  rw [source] at cursor
  have frame : Framed s.mem u.mem backup 3072 :=
    one.frame (n := 0) (by decide) (fun a k gap _ => effect a k gap)
  obtain ⟨t, second, done⟩ :=
    backupStep (code.stored frame) next held two dest cursor (right.stored frame)
  obtain ⟨endpc, regs, keyArg, main, _, _, _, copiedKey, change⟩ := done
  rw [stop, limit, ite_eq_left (by decide)] at endpc
  have head : DisjointRead (backup + 24) 24 backup 24 :=
    EngineWitness.separate (by decide) (by decide) (by decide)
  have lower : DisjointRead (buffer (backup + 24)) key.length backup 24 :=
    EngineWitness.separate (two.space right.bound).2.1.1 (by decide) (.inr (by decide))
  exact ⟨t, ⟨u, first, second⟩, endpc, regs, keyArg.trans witness, main.trans stack,
    copied.after (fun i hi => change _ _ (head.field i 8 hi) (lower.field i 8 hi)), copiedKey,
    fun a k gap => (two.frame right.bound change a k gap).trans (frame a k gap)⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
