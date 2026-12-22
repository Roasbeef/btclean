import BtcLean.Impl.ISA.RV64.VerifyBackupStart
import BtcLean.Impl.ISA.RV64.VerifyUnlockFlagPair
import BtcLean.Impl.ISA.RV64.VerifyKeyHashServices

/-!
  # RV64 copy inputs from the first interpreter return

  The allocator history determines the exact two-slot array and
  bounds both payloads. The original proof of the call supplies
  the executable bytes, resolved move service and allocator.

  Checked claims:
  * Both payloads fit below the backup array even at maximum length.
  * Every required instruction and library input survives the unlocking call.
  * No new memory layout assumptions are needed at the return.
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

private theorem belowBackup (early : Earlier live items) (two : items.length = 2)
    (owner : StackItems.Owned live permissions.readable permissions.writable items)
    (member : (ptr, xs) ∈ items) (small : xs.length ≤ 520) (pos : 0 < xs.length) :
    ptr.toNat + xs.length ≤ backup.toNat := by
  have lo := early ptr (by simpa using (owner.span member).2 0 pos)
  rw [two] at lo
  change ptr.toNat + xs.length ≤ 0x4300000
  omega

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The original mappings and the resolved jump slot can be used
directly at the successful return of the first EvalScript call. -/
theorem Unlocked.backupCode (h : Unlocked flags sig pk tokens array capacity items t)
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

/-- The two checked pushes force the original two-slot allocation,
and supply readable items at both cursor positions. -/
theorem Unlocked.backupInputs (h : Unlocked flags sig pk [signature, key] array capacity
    [(ptr, signature.data), (address, key.data)] t)
    (seq : Spend.PushSequence sig [signature, key]) :
    array = headers 2 ∧ capacity = 2 ∧
    BackupItem t.mem (headers 2) ptr signature.data ∧
    BackupItem t.mem (headers 2 + 24) address key.data := by
  obtain ⟨_, _, _, path⟩ := h.path
  obtain ⟨pos, bound⟩ := seq.bounds signature (by simp)
  obtain ⟨pos', bound'⟩ := seq.bounds key (by simp)
  have legal : ∀ b ∈ ([(ptr, signature.data), (address, key.data)] : Items).map
      Prod.snd, b.length ≤ 520 := by simp [bound, bound']
  obtain ⟨rfl, early, rfl⟩ := VerifySequencePool.pairLayout bounded path rfl legal
  have stack := h.stack
  have read : Span permissions.readable (headers 2) 48 := stack.slots.1.2.1
  exact ⟨rfl, rfl,
    ⟨pos, bound, by simpa using read.field 0 24 (by decide), by decide,
      stack.owned.head.2.1.2.1, by decide,
      belowBackup early rfl stack.owned (by simp) bound pos, stack.entries.head⟩,
    ⟨pos', bound', read.field 24 24 (by decide), by decide, stack.owned.tail.head.2.1.2.1,
      by decide, belowBackup early rfl stack.owned (by simp) bound' pos', stack.entries.tail.head⟩⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
