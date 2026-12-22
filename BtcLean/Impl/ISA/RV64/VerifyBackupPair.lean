import BtcLean.Impl.ISA.RV64.VerifyBackupStep

/-!
  # Copying both RV64 P2PKH stack items

  The first end test branches back to the loop. The second reaches
  the installation block. Both consume the original two-slot array.

  Checked claims:
  * Neither the signature nor the key copy can change the original array.
  * The key allocation and transfer retain every copied signature byte.
  * Both sizes select their transfer paths independently.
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
open SequencePool (headers)
variable {ptr address : Word} {sig key : List UInt8}

/-- The signature and key transfers use consecutive destination slots. -/
def ViaBackupPair (ptr address : Word) (left right : Nat) (s t : State) : Prop :=
  ∃ u, ViaBackupItem backup ptr left s u ∧ ViaBackupItem (backup + 24) address right u t

/-- The saved signature precedes the second header and occupies
a different payload region from the saved key. -/
theorem keepFirst (first : Output.Holds s.mem backup (buffer backup)
    (buffer backup + word sig.length) sig)
    (small : sig.length ≤ 520) (size : key.length ≤ 520)
    (step : StoredItem r (backup + 24) src key s t) :
    Output.Holds t.mem backup (buffer backup) (buffer backup + word sig.length) sig := by
  have read := step.2.2.2.2.2.2.2.2
  have second : BackupSlot (backup + 24) := .inr rfl
  have head : DisjointRead (backup + 24) 24 backup 24 :=
    EngineWitness.separate (by decide) (by decide) (by decide)
  have old := (BackupSlot.space (slot := backup) (.inl rfl) small).2.1.1
  have new := (second.space size).2.1.1
  have lower : DisjointRead (buffer (backup + 24)) key.length backup 24 :=
    EngineWitness.separate new (by decide) (.inr (by decide))
  have after : DisjointRead (backup + 24) 24 (buffer backup) sig.length :=
    EngineWitness.separate (by decide) old (.inl (by decide))
  have gap : DisjointRead (buffer (backup + 24)) key.length (buffer backup) sig.length :=
    EngineWitness.separate new old (.inr (by
      change 0x4300400 + sig.length ≤ 0x4300800
      omega))
  refine ⟨first.1.after (fun i hi => read _ _ (head.field i 8 hi) (lower.field i 8 hi)), ?_⟩
  intro i hi
  have eq := read _ _ (after.field i 1 (by omega)) (gap.field i 1 (by omega))
  rw [readByte, readByte] at eq
  refine Eq.trans ?_ (first.2 i hi)
  simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

/-- At the two-slot cursor test the verifier takes exactly two
iterations. The resulting buffers contain the original signature
and key in push order. The surrounding memory stays unchanged. -/
theorem backupPair (code : BackupCode s.mem)
    (pc : s.pc = coreRV64VerifyScriptBase + 834) (live : Live r sp 0x6028 s.regs)
    (dst : s.regs 21 = backup) (source : s.regs 22 = headers 2)
    (limit : s.regs 27 = headers 2 + 48)
    (left : BackupItem s.mem (headers 2) ptr sig)
    (right : BackupItem s.mem (headers 2 + 24) address key) :
    ∃ t, ViaBackupPair ptr address sig.length key.length s t ∧
      t.pc = coreRV64VerifyScriptBase + 956 ∧ Live r sp 0x6028 t.regs ∧
      t.regs 18 = s.regs 18 ∧ t.regs 26 = s.regs 26 ∧
      Output.Holds t.mem backup (buffer backup) (buffer backup + word sig.length) sig ∧
      Output.Holds t.mem (backup + 24) (buffer (backup + 24))
        (buffer (backup + 24) + word key.length) key ∧ Framed s.mem t.mem backup 3072 := by
  have one : BackupSlot backup := .inl rfl
  have two : BackupSlot (backup + 24) := .inr rfl
  obtain ⟨u, first, next, held, witness, stack, stop, dest, cursor, copied, effect⟩ :=
    backupStep code pc live one dst source left
  rw [limit, ite_eq_right (by decide)] at next
  have frame := one.frame left.bound effect
  obtain ⟨t, second, done⟩ :=
    backupStep (code.stored frame) next held two dest cursor (right.stored frame)
  have saved := keepFirst copied left.bound right.bound done
  obtain ⟨endpc, regs, keyArg, main, _, _, _, copiedKey, effect'⟩ := done
  rw [stop, limit, ite_eq_left (by decide)] at endpc
  exact ⟨t, ⟨u, first, second⟩, endpc, regs, keyArg.trans witness, main.trans stack,
    saved, copiedKey, fun a k gap => (two.frame right.bound effect' a k gap).trans
      (frame a k gap)⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
