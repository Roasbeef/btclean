import BtcLean.Impl.ISA.SlotHeapReplies
import BtcLean.Impl.ISA.X86.SlotReply

/-!
  # The storage contract of x86-64 Core can be met

  Checked claims:
  * With the slot allocator every admitted call of a storage function has
    a reply. The contract is not vacuous.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.SlotHeap (slotHeap)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open SlotReply (respond moved moved_changes moved_read)

variable {p : Permissions} {arena : Word} {blank : Memory} {s : State} {w : Nat}

/-- Every admitted call of a storage function has a reply. -/
theorem slotLibrary_replies (own : ∀ i < 2 ^ w, Data p (arena + word i))
    (even : arena.toNat % 16 = 0) (low : 0 < arena.toNat)
    (fit : arena.toNat + 2 ^ w ≤ 2 ^ 47)
    (h : (heapLibrary (slotHeap (Data p) blank arena own)).ready s) :
    ∃ t, (heapLibrary (slotHeap (Data p) blank arena own)).reply s t := by
  obtain ⟨k, pc, -, needs⟩ := h
  suffices ∃ a m, k.effect (slotHeap (Data p) blank arena own) s (respond s a m) by
    obtain ⟨a, m, effect⟩ := this
    refine ⟨respond s a m, SlotReply.back a m, fun j at_ => ?_⟩
    obtain rfl := HeapService.base_inj (pc.symm.trans at_)
    exact effect
  have unique {b : Word} {n n' : Nat} (one : (slotHeap (Data p) blank arena own).block s.mem b n)
      (two : (slotHeap (Data p) blank arena own).block s.mem b n') : n = n' := by
    obtain ⟨i, lt, eq, -, size⟩ := one
    obtain ⟨j, lt', eq', -, size'⟩ := two
    obtain rfl := SlotHeap.slot_inj fit lt lt' (eq.symm.trans eq')
    exact size.symm.trans size'
  cases k with
  | malloc =>
    obtain ⟨pos, small, k, room⟩ := needs
    obtain ⟨heap, a, grant⟩ := SlotHeap.grants even low fit pos small room
    exact ⟨a, heap, grant⟩
  | new =>
    obtain ⟨pos, small, k, room⟩ := needs
    obtain ⟨heap, a, grant⟩ := SlotHeap.grants even low fit pos small room
    exact ⟨a, heap, grant⟩
  | realloc =>
    obtain ⟨pos, small, ⟨k, room⟩, n, block⟩ := needs
    obtain ⟨heap, a, grant⟩ := SlotHeap.regrants even low fit pos small block room
    exact ⟨a, heap, fun n' other => unique block other ▸ grant⟩
  | free =>
    obtain ⟨n, block⟩ := needs
    obtain ⟨heap, release⟩ := SlotHeap.releases block
    exact ⟨0, heap, fun n' other => unique block other ▸ release⟩
  | delete =>
    obtain ⟨heap, release⟩ := SlotHeap.releases needs
    exact ⟨0, heap, release⟩
  | move =>
    refine ⟨s.regs 7, moved s.mem (s.regs 7) (s.regs 6) (s.regs 2).toNat, ?_, ?_, rfl⟩
    · exact moved_changes _
    · exact fun i lt => moved_read (lt_trans lt (s.regs 2).isLt) lt

end BtcLean.Impl.ISA.X86
