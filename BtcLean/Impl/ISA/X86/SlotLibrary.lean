import BtcLean.Impl.ISA.SlotHeapReplies
import BtcLean.Impl.ISA.X86.HeapLibrary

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
open CoreSha (Back)

variable {p : Permissions} {arena : Word} {blank : Memory} {s : State}

/-- One reply for a given result and final memory. -/
private def respond (s : State) (a : Word) (m : Memory) : State :=
  { pc := readLE s.mem (s.regs 4) 8
    regs := fun j => if j = 4 then s.regs 4 + 8 else if j = 0 then a
      else if j = dfSlot then 0 else s.regs j
    flags := s.flags
    mem := m
    fsBase := s.fsBase }

private theorem respond_back (a : Word) (m : Memory) : Back s (respond s a m) := by
  refine ⟨rfl, rfl, ?_, rfl, by simp [State.directionFlag, respond, dfSlot]⟩
  intro j mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- The memory after a copy of `n` bytes. -/
private def moved (m : Memory) (dst src : Word) (n : Nat) : Memory :=
  fun x => if (x - dst).toNat < n then m (src + (x - dst)) else m x

/-- Every admitted call of a storage function has a reply. -/
theorem slotLibrary_replies (own : ∀ i < 2 ^ 22, Data p (arena + word i))
    (even : arena.toNat % 16 = 0) (low : 0 < arena.toNat)
    (fit : arena.toNat + 2 ^ 22 ≤ 2 ^ 47)
    (h : (heapLibrary (slotHeap (Data p) blank arena own)).ready s) :
    ∃ t, (heapLibrary (slotHeap (Data p) blank arena own)).reply s t := by
  obtain ⟨k, pc, -, needs⟩ := h
  suffices ∃ a m, k.effect (slotHeap (Data p) blank arena own) s (respond s a m) by
    obtain ⟨a, m, effect⟩ := this
    refine ⟨respond s a m, respond_back a m, fun j at_ => ?_⟩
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
    obtain ⟨pos, small, -, n, block⟩ := needs
    obtain ⟨heap, a, grant⟩ := SlotHeap.regrants even low fit pos small block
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
    · intro x gap
      refine ite_eq_right ?_
      have := gap (s.regs 7, (s.regs 2).toNat) List.mem_cons_self
      exact not_lt.mpr this
    · intro i lt
      have wide := (s.regs 2).isLt
      have at_ : s.regs 7 + word i - s.regs 7 = word i := by
        rw [BitVec.add_comm, BitVec.add_sub_cancel]
      have value : (word i).toNat = i := by
        rw [word, BitVec.toNat_ofNat]
        omega
      change moved _ _ _ _ _ = _
      rw [moved, at_, value, ite_eq_left lt]

end BtcLean.Impl.ISA.X86
