import BtcLean.Impl.ISA.RV64.Unwritten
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

/-- Every admitted call of a storage function has a reply that changes only
writable bytes. -/
theorem slotLibrary_confined (own : ∀ i < 2 ^ w, Data p (arena + word i))
    (even : arena.toNat % 16 = 0) (low : 0 < arena.toNat)
    (fit : arena.toNat + 2 ^ w ≤ 2 ^ 47)
    (h : (heapLibrary (slotHeap (Data p) blank arena own)).ready s) :
    ∃ t, (heapLibrary (slotHeap (Data p) blank arena own)).reply s t ∧
      p.Unwritten s.mem t.mem := by
  obtain ⟨k, pc, -, needs⟩ := h
  suffices ∃ a m, k.effect (slotHeap (Data p) blank arena own) s (respond s a m) ∧
      p.Unwritten s.mem m by
    obtain ⟨a, m, effect, still⟩ := this
    refine ⟨respond s a m, ⟨SlotReply.back a m, fun j at_ => ?_⟩, still⟩
    obtain rfl := HeapService.base_inj (pc.symm.trans at_)
    exact effect
  have unique {b : Word} {n n' : Nat} (one : (slotHeap (Data p) blank arena own).block s.mem b n)
      (two : (slotHeap (Data p) blank arena own).block s.mem b n') : n = n' := by
    obtain ⟨i, lt, eq, -, size⟩ := one
    obtain ⟨j, lt', eq', -, size'⟩ := two
    obtain rfl := SlotHeap.slot_inj fit lt lt' (eq.symm.trans eq')
    exact size.symm.trans size'
  have inside {heap : Memory} (still : ∀ x, ¬Data p x → heap x = s.mem x) :
      p.Unwritten s.mem heap := fun x no => still x fun own => no own.2.2
  cases k with
  | malloc =>
    obtain ⟨pos, small, k, room⟩ := needs
    obtain ⟨heap, a, grant, still⟩ := SlotHeap.grants even low fit pos small room
    exact ⟨a, heap, grant, inside still⟩
  | new =>
    obtain ⟨pos, small, k, room⟩ := needs
    obtain ⟨heap, a, grant, still⟩ := SlotHeap.grants even low fit pos small room
    exact ⟨a, heap, grant, inside still⟩
  | realloc =>
    obtain ⟨pos, small, ⟨k, room⟩, n, block⟩ := needs
    obtain ⟨heap, a, grant, still⟩ := SlotHeap.regrants even low fit pos small block room
    exact ⟨a, heap, fun n' other => unique block other ▸ grant, inside still⟩
  | free =>
    obtain ⟨n, block⟩ := needs
    obtain ⟨heap, release, still⟩ := SlotHeap.releases block
    exact ⟨0, heap, fun n' other => unique block other ▸ release, inside still⟩
  | delete =>
    obtain ⟨heap, release, still⟩ := SlotHeap.releases needs
    exact ⟨0, heap, release, inside still⟩
  | move =>
    refine ⟨s.regs 7, moved s.mem (s.regs 7) (s.regs 6) (s.regs 2).toNat,
      ⟨moved_changes _, fun i lt => moved_read (lt_trans lt (s.regs 2).isLt) lt, rfl⟩, fun x no =>
        ite_eq_right fun lt => no ?_⟩
    exact (RV64.Span.hit needs.2.1 lt).2

/-- Every admitted call of a storage function has a reply. -/
theorem slotLibrary_replies (own : ∀ i < 2 ^ w, Data p (arena + word i))
    (even : arena.toNat % 16 = 0) (low : 0 < arena.toNat)
    (fit : arena.toNat + 2 ^ w ≤ 2 ^ 47)
    (h : (heapLibrary (slotHeap (Data p) blank arena own)).ready s) :
    ∃ t, (heapLibrary (slotHeap (Data p) blank arena own)).reply s t :=
  (slotLibrary_confined own even low fit h).imp fun _ => And.left

end BtcLean.Impl.ISA.X86
