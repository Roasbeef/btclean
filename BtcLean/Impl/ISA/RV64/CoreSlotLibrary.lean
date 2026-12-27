import BtcLean.Impl.ISA.RV64.CoreHeapLibrary
import BtcLean.Impl.ISA.RV64.Unwritten
import BtcLean.Impl.ISA.SlotHeapReplies

/-!
  # The storage contract of RV64 Core can be met

  Checked claims:
  * With the slot allocator every admitted call of a storage function has
    a reply. The contract is not vacuous.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.SlotHeap (slotHeap)
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (Back)

variable {p : Permissions} {arena : Word} {blank : Memory} {s : State} {w : Nat}

/-- One reply for a given result and final memory. -/
private def respond (s : State) (a : Word) (m : Memory) : State :=
  ⟨s.regs 1, fun j => if j = 10 then a else s.regs j, m⟩

private theorem respond_back (a : Word) (m : Memory) : Back s (respond s a m) := by
  refine ⟨rfl, rfl, fun j mem => ite_eq_right fun eq => ?_⟩
  subst eq
  revert mem
  decide

/-- The memory after a copy of `n` bytes. -/
private def moved (m : Memory) (dst src : Word) (n : Nat) : Memory :=
  fun x => if (x - dst).toNat < n then m (src + (x - dst)) else m x

private theorem moved_copied :
    Copied s (respond s (s.regs 10) (moved s.mem (s.regs 10) (s.regs 11) (s.regs 12).toNat)) := by
  refine ⟨?_, ?_, rfl⟩
  · intro x gap
    refine ite_eq_right ?_
    have := gap (s.regs 10, (s.regs 12).toNat) List.mem_cons_self
    exact not_lt.mpr this
  · intro i lt
    have wide := (s.regs 12).isLt
    have at_ : s.regs 10 + word i - s.regs 10 = word i := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel]
    have value : (word i).toNat = i := by
      rw [word, BitVec.toNat_ofNat]
      omega
    change moved _ _ _ _ _ = _
    rw [moved, at_, value, ite_eq_left lt]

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
    refine ⟨respond s a m, ⟨respond_back a m, fun j at_ => ?_⟩, still⟩
    obtain rfl := HeapService.base_inj (pc.symm.trans at_)
    exact effect
  have unique {b : Word} {n n' : Nat} (one : (slotHeap (Data p) blank arena own).block s.mem b n)
      (two : (slotHeap (Data p) blank arena own).block s.mem b n') : n = n' := by
    obtain ⟨i, lt, eq, -, size⟩ := one
    obtain ⟨j, lt', eq', -, size'⟩ := two
    obtain rfl := SlotHeap.slot_inj fit lt lt' (eq.symm.trans eq')
    exact size.symm.trans size'
  have inside {heap : Memory} (still : ∀ x, ¬Data p x → heap x = s.mem x) :
      p.Unwritten s.mem heap := fun x no => still x fun own => no own.2
  have copied (needs : Copying p s) : p.Unwritten s.mem
      (moved s.mem (s.regs 10) (s.regs 11) (s.regs 12).toNat) := fun x no =>
    ite_eq_right fun lt => no (needs.2.1.hit lt)
  cases k with
  | malloc | new =>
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
  | move => exact ⟨_, _, moved_copied, copied needs⟩
  | copy => exact ⟨_, _, moved_copied, copied needs.1⟩

/-- Every admitted call of a storage function has a reply. -/
theorem slotLibrary_replies (own : ∀ i < 2 ^ w, Data p (arena + word i))
    (even : arena.toNat % 16 = 0) (low : 0 < arena.toNat)
    (fit : arena.toNat + 2 ^ w ≤ 2 ^ 47)
    (h : (heapLibrary (slotHeap (Data p) blank arena own)).ready s) :
    ∃ t, (heapLibrary (slotHeap (Data p) blank arena own)).reply s t :=
  (slotLibrary_confined own even low fit h).imp fun _ => And.left

end BtcLean.Impl.ISA.RV64.CoreSpend
