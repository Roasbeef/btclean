import BtcLean.Impl.ISA.RV64.VerifySequencePoolService

/-!
  # RV64 allocations for two saved P2PKH stack entries

  The original responses take precedence. The new sites allocate
  a two-slot vector and a distinct buffer for each slot. The link
  identifies the call, and x21 identifies the destination slot.

  Checked claims:
  * Every original response is still available.
  * The two measured allocator links return the selected storage.
  * Bulk transfers retain the existing memmove contract.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp allocate)
open VerifySequencePool (permissions respond)

set_option maxRecDepth 65536

variable {s t : State} {n : Nat}

/-- The saved headers lie between the active arrays and the reader pool. -/
def backup : Word := 0x4300000

/-- The first and second backup slots use separate 1,024-byte regions. -/
def buffer (slot : Word) : Word :=
  if slot = backup then 0x4300400 else 0x4300800

/-- The original pool answers first. Only the two copy sites in the
verifier can request one of the three additional allocations. -/
def backupReply (s : State) : Option State :=
  respond s <|>
    if s.pc = coreRV64OperatorNewBase ∧ s.regs 2 = sp then
      if s.regs 1 = coreRV64VerifyScriptBase + 748 ∧ s.regs 10 = 48 then
        some (allocate s backup)
      else if s.regs 1 = coreRV64VerifyScriptBase + 772 ∧
          (s.regs 21 = backup ∨ s.regs 21 = backup + 24) ∧
          1 ≤ (s.regs 10).toNat ∧ (s.regs 10).toNat ≤ 520 then
        some (allocate s (buffer (s.regs 21)))
      else none
    else none

/-- Extending the pool retains every answer of the original service. -/
theorem reply_kept (answer : respond s = some t) : backupReply s = some t := by
  rw [backupReply, answer]
  rfl

/-- The saved header array is the answer to the 48-byte request. -/
theorem headerReply (pc : s.pc = coreRV64OperatorNewBase) (stack : s.regs 2 = sp)
    (link : s.regs 1 = coreRV64VerifyScriptBase + 748) (arg : s.regs 10 = 48) :
    backupReply s = some (allocate s backup) := by
  have blank : respond s = none := by
    rw [VerifySequencePool.atNew pc, VerifySequencePool.allocation, link]
    rfl
  rw [backupReply, blank, ite_eq_left ⟨pc, stack⟩, ite_eq_left ⟨link, arg⟩]
  rfl

/-- The second allocator link returns the buffer for the current slot
when the corresponding item has a legal nonzero payload size. -/
theorem bufferReply (pc : s.pc = coreRV64OperatorNewBase) (stack : s.regs 2 = sp)
    (link : s.regs 1 = coreRV64VerifyScriptBase + 772) (arg : s.regs 10 = word n)
    (slot : s.regs 21 = backup ∨ s.regs 21 = backup + 24) (pos : 0 < n) (size : n ≤ 520) :
    backupReply s = some (allocate s (buffer (s.regs 21))) := by
  have blank : respond s = none := by
    rw [VerifySequencePool.atNew pc, VerifySequencePool.allocation, link]
    rfl
  have len : (s.regs 10).toNat = n := by
    rw [arg, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [backupReply, blank, ite_eq_left ⟨pc, stack⟩, link, len,
    ite_eq_right (fun h => (by decide : coreRV64VerifyScriptBase + 772 ≠
      coreRV64VerifyScriptBase + 748) h.1), ite_eq_left ⟨rfl, slot, pos, size⟩]
  rfl

/-- The same resolved memmove contract holds at the backup sites. -/
theorem moves (live : Word → Prop) : Memmove.Runtime permissions live 0x5300 backupReply := by
  intro n s req
  obtain ⟨t, reply, back⟩ := VerifySequencePool.moves live n s req
  exact ⟨t, reply_kept reply, back⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
