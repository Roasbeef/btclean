import BtcLean.Impl.ISA.RV64.VerifyZeroKeyWrites
import BtcLean.Impl.ISA.RV64.VerifyNullCopied

/-!
  # The RV64 P2SH copy branch with a null key

  The caller obtains the saved header allocation from the existing
  service. A nonempty signature receives a separate backup buffer.
  The last iteration always installs a null key.

  Checked claims:
  * The verifier returns to the fill continuation with two stacks.
  * All protected caller inputs, saved words and the selector survive.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp)
open VerifySequencePool (permissions)

set_option maxRecDepth 65536

open BtcLean.Impl.ISA.TokenizerImages
open Verify
variable {s t : State} {slot a : Word} {n : Nat}
open VerifySequenceFixture (live kept outside)
open VerifyWitness (low away)
open SequencePool (headers)
open BtcLean.Script (Flags)
variable {sig pk : List UInt8} {flags : Flags} {ptr : Word} {signature : Script.Token}
open Eval.Payload.Initial (zeroKeyItems)

/-- The saved pair follows the real array allocation and two copy
iterations, each using the original vector's exact length. -/
def ViaZeroKeyBackup (xs : List UInt8) (s t : State) : Prop :=
  ∃ u v, ViaBackupNew (coreRV64VerifyScriptBase + 748) 48 backup s u ∧
    ViaZeroKeyPair xs u v ∧ CheckedTrace permissions v t

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The common continuation keeps both stacks and the verifier
frame for a P2SH-enabled signature and empty key. -/
structure ZeroKeyCopied (flags : Flags) (sig pk : List UInt8) (signature : Script.Token)
    (t : State) : Prop where
  /-- Both items have been installed at the join. -/
  pc : t.pc = coreRV64VerifyScriptBase + 254
  /-- The original argument registers are restored. -/
  args : Live (registers flags) sp 0x6028 t.regs
  /-- The selected witness still points into the caller's memory. -/
  witness : t.regs 18 = selectedWitness coreRV64VerifyScriptBase (registers flags 12)
  /-- The main vector is the locking script's argument. -/
  main : t.regs 26 = sp + 56
  /-- The P2SH selector is still set. -/
  bit : readLE t.mem (sp + 8) 8 = 1
  /-- The verifier still owns the original stack. -/
  stack : ItemStack permissions live t.mem sp (headers 2) 2 (zeroKeyItems signature.data)
  /-- The verifier separately owns the copy. -/
  copy : ZeroKeyBackup t.mem signature.data
  /-- The verifier's saved registers and guard are intact. -/
  saved : Saved t.mem sp 0xc0ffee (registers flags)
  /-- Every protected caller input is preserved. -/
  keep : ∀ a k, Protected live sp low (registers flags 15) a k →
    readLE t.mem a k = readLE (memory sig pk) a k

/-- The original mappings and the resolved jump slot can be used
directly at the successful return of the first EvalScript call. -/
theorem ZeroKeyUnlocked.backupCode (h : ZeroKeyUnlocked flags sig pk signature t)
    (small : pk.length ≤ 10000) : BackupCode t.mem := by
  have keep := h.frame.2.2.2.2.2.2.2
  obtain ⟨mapped, ex, _⟩ := (loaded (sig := sig) small).verdictText
  have alloc := (resources flags sig small).copy
  obtain ⟨⟨stub, exec, read, jump, even⟩, _, _, _, _, _⟩ :=
    library (sig := sig) small 2 (by decide)
  have text : Protected live sp low (registers flags 15) coreRV64VerifyScriptBase
      verdictCode.size :=
    ⟨kept (by decide +kernel), away (by decide +kernel), outside (by decide +kernel)⟩
  have entry : Protected live sp low (registers flags 15) coreRV64OperatorNewBase
      coreRV64OperatorNew.size :=
    ⟨kept (by decide +kernel), away (by decide +kernel), outside (by decide +kernel)⟩
  have move : Protected live sp low (registers flags 15) (0 + coreRV64MemmovePLTBase)
      coreRV64MemmovePLT.size :=
    ⟨kept (by decide +kernel), away (by decide +kernel), outside (by decide +kernel)⟩
  have slot : Protected live sp low (registers flags 15) (0 + coreRV64MemmoveSlot) 8 :=
    ⟨kept (by decide), away (by decide), outside (by decide)⟩
  exact ⟨text.mapped keep mapped, ex, entry.mapped keep alloc.alloc.mapped, alloc.entry,
    move.mapped keep stub, exec, read, (keep _ _ slot).trans jump, even⟩

/-- When P2SH is enabled the verifier preserves the original pair
and the saved pair through the installation of the backup. -/
theorem ZeroKeyUnlocked.copied (h : ZeroKeyUnlocked flags sig pk signature s)
    (bound : signature.data.length ≤ 520) (small : pk.length ≤ 10000)
    (onFlag : registers flags 13 &&& 1 = 1) :
    ∃ t, ViaZeroKeyBackup signature.data s t ∧ ZeroKeyCopied flags sig pk signature t := by
  obtain ⟨pc, yes, main, witness, args, _, saved, keep⟩ := h.frame
  have code := h.backupCode small
  obtain ⟨u, alloc, next, active, stack, keyArg, dst, src, last, count, bit, pointer, spill⟩ :=
    backupStart code pc args onFlag main yes h.stack.header
  obtain ⟨read, bytes, left, right⟩ := zeroKeySources h.stack spill
  have image := code.spilled spill
  obtain ⟨v, both, ready, regs, selected, header, first, second, change⟩ :=
    backupZeroKeyPair image next active dst src last read bound bytes left right
  have length : readLE v.mem sp 8 = 48 :=
    (change _ _ (by simpa using backupApart.field 0 8 (by decide))).trans count
  obtain ⟨t, path, atJoin, held, chosen, original, copy, write⟩ :=
    publishZeroKeyBackup (image.stored change) ready regs length
      ((change _ _ (backupApart.field 16 8 (by decide))).trans pointer)
      bound first second
  have writes : BackupWrites s.mem t.mem := ⟨_, _, spill, change, write⟩
  have flag : readLE t.mem (sp + 8) 8 = 1 :=
    (write _ _ (DisjointRead.atOffsets _ (by decide))).trans
      ((change _ _ (backupApart.field 8 8 (by decide))).trans bit)
  exact ⟨t, ⟨u, v, alloc, both, path⟩, atJoin, held,
    chosen.trans (selected.trans (keyArg.trans witness)), original.trans (header.trans stack),
    flag, writes.zeroKeyActive h.stack bound, copy, writes.saved saved,
    fun a k safe => (writes.protected (r := registers flags) safe).trans (keep a k safe)⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
