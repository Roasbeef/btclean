import BtcLean.Impl.ISA.RV64.VerifyNullWrites
import BtcLean.Impl.ISA.RV64.VerifyBackupCopied

/-!
  # The RV64 saved pair after the empty signature copy

  Checked claims:
  * All code and service targets needed for the copy remain loaded.
  * The actual key occupies the second slot outside the backup area.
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
variable {sig pk : List UInt8} {flags : Flags} {ptr : Word} {key : Script.Token}
open SequencePool (payload)

/-- The linked path from the first interpreter return through all
two allocations and the final installation of the saved stack. -/
def ViaNullBackup (n : Nat) (s t : State) : Prop :=
  ∃ u v, ViaBackupNew (coreRV64VerifyScriptBase + 748) 48 backup s u ∧
    ViaNullPair (payload 1) n u v ∧ CheckedTrace permissions v t

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The common continuation keeps both stacks and the verifier
frame for a P2SH-enabled signature and key. -/
structure NullCopied (flags : Flags) (sig pk : List UInt8) (key : Script.Token)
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
  stack : ItemStack permissions live t.mem sp (headers 2) 2 [(0, []), (payload 1, key.data)]
  /-- The verifier separately owns the copy. -/
  copy : NullBackup t.mem key.data
  /-- The verifier's saved registers and guard are intact. -/
  saved : Saved t.mem sp 0xc0ffee (registers flags)
  /-- Every protected caller input is preserved. -/
  keep : ∀ a k, Protected live sp low (registers flags 15) a k →
    readLE t.mem a k = readLE (memory sig pk) a k

/-- The original mappings and the resolved jump slot can be used
directly at the successful return of the first EvalScript call. -/
theorem NullUnlocked.backupCode (h : NullUnlocked flags sig pk key t)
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

/-- The linked stack fixes both the key pointer and the first null header. -/
theorem NullUnlocked.sourceSlots (h : NullUnlocked flags sig pk key t)
    (seq : Spend.EmptySignaturePush sig key) :
    Span permissions.readable (headers 2) 24 ∧
    Output.Header t.mem (headers 2) 0 0 0 ∧
    BackupItem t.mem (headers 2 + 24) (payload 1) key.data := by
  obtain ⟨pos, bound⟩ := seq.bounds
  have read : Span permissions.readable (headers 2) 48 := h.stack.slots.1.2.1
  have own := h.stack.owned.fresh (ptr := payload 1) (bytes := key.data) (by simp) pos
  refine ⟨by simpa using read.field 0 24 (by decide), h.stack.entries.head.1, pos, bound,
    read.field 24 24 (by decide), by decide, own.1.2.1, by decide, ?_,
    h.stack.entries.tail.head⟩
  change 0x4000400 + key.data.length ≤ 0x4300000
  omega

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
