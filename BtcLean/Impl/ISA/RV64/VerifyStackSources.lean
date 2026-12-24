import BtcLean.Impl.ISA.RV64.VerifyStackCopyLoop
import BtcLean.Impl.ISA.RV64.VerifyBackupInputs

/-!
  # The items of an unlocked stack as copy sources

  The unlocking script may leave any number of items, up to the limit of
  1,000. The original pool places their payloads and the header array in
  order, and all of them end below the saved region.

  Checked claims:
  * Every item left by a push sequence can be read by the copy loop.
  * The outer array is the pool's array for its actual capacity.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp low)
open VerifySequencePool (permissions respond)
open VerifySequenceFixture (live bounded)
open Flagged (backup BackupItem Unlocked)
open SequencePool (headers Earlier)
open StackItems (Items)
open BtcLean.Script (Flags)
open Verify

set_option maxRecDepth 65536

variable {t : State} {sig pk : List UInt8} {flags : Flags} {tokens : List Script.Token}
  {array : Word} {capacity : Nat} {items : Items} {ptr : Word} {xs : List UInt8}

/-- A payload of the original pool ends before the saved region. -/
theorem payload_early (early : Earlier live items) (small : items.length ≤ 1000)
    (owner : StackItems.Owned live permissions.readable permissions.writable items)
    (member : (ptr, xs) ∈ items) (bound : xs.length ≤ 520) (pos : 0 < xs.length) :
    ptr.toNat + xs.length ≤ backup.toNat := by
  have lo := early ptr (by simpa using (owner.span member).2 0 pos)
  change ptr.toNat + xs.length ≤ 0x4300000
  omega

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The return of the first interpreter call supplies every item to the
copy loop, at the array that its own allocations determine. -/
theorem sources (h : Unlocked flags sig pk tokens array capacity items t)
    (seq : Spend.PushSequence sig tokens) (limit : tokens.length ≤ 1000) :
    items.length = tokens.length ∧ Earlier live items ∧ array = headers capacity ∧
      capacity ≤ 2000 ∧ Sources t.mem array items := by
  have len : items.length = tokens.length := by simpa using congrArg List.length h.order
  have sizes : ∀ b ∈ items.map Prod.snd, 0 < b.length ∧ b.length ≤ 520 := by
    rw [h.order]
    intro b hb
    obtain ⟨token, member, rfl⟩ := List.mem_map.mp hb
    exact seq.bounds token member
  obtain ⟨_, _, _, ⟨_, _, ⟨_, _, _, path, _, _⟩, _⟩, _⟩ := h.path
  obtain ⟨early, slot, most, _⟩ :=
    VerifySequencePool.reached bounded path (by omega) fun b hb => (sizes b hb).2
  refine ⟨len, early, slot, most, ?_⟩
  intro j hj
  have member : (items[j].1, items[j].2) ∈ items := List.getElem_mem hj
  obtain ⟨pos, bound⟩ := sizes items[j].2 (List.mem_map_of_mem member)
  have stack := h.stack
  have fits := stack.fits
  have read := stack.slots.1.2.1.field (24 * j) 24 (by omega)
  have base := SequencePool.headers_nat most
  have place : (array + word (24 * j)).toNat = 0x4200000 + 32 * capacity + 24 * j := by
    rw [slot, word, BitVec.toNat_add, BitVec.toNat_ofNat, base]
    omega
  rw [SourceItem, ite_eq_right (List.ne_nil_of_length_pos pos)]
  refine ⟨pos, bound, read, by rw [place]; omega, (stack.owned.fresh member).1.2.1, ?_,
    payload_early early (by omega) stack.owned member bound pos, stack.entries j hj⟩
  rw [place]
  change _ ≤ 0x4300000
  omega

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup
