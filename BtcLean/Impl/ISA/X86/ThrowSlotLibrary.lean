import BtcLean.Impl.ISA.RV64.Unwritten
import BtcLean.Impl.ISA.SlotHeapThrow
import BtcLean.Impl.ISA.X86.SlotReply
import BtcLean.Impl.ISA.X86.ThrowLibrary

/-!
  # The contract of the exception runtime of x86-64 Core can be met

  Checked claims:
  * With the slot allocator every admitted call of a function of the
    exception runtime has a reply. The contract is not vacuous.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.SlotHeap (slotHeap)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open SlotReply (respond moved moved_changes moved_read)

variable {p : Permissions} {arena : Word} {blank : Memory} {s : State} {w : Nat}

/-- The state in which a handler starts. -/
private def land (s : State) (pad : Word) (g : Nat → Word) (m : Memory) : State :=
  { pc := pad
    regs := fun j => if j = dfSlot then 0 else g j
    flags := s.flags
    mem := m
    fsBase := s.fsBase }

private theorem land_raised {H : Heap (Data p)} (pad : Word) (g : Nat → Word) (m : Memory) :
    Raised (Flight.free H) s (land s pad g m) pad g := by
  refine ⟨rfl, ?_, rfl, by simp [State.directionFlag, land, dfSlot], trivial⟩
  intro j mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Every admitted call of a function of the runtime has a reply that changes
only writable bytes. -/
theorem throwLibrary_confined (own : ∀ i < 2 ^ w, Data p (arena + word i))
    (even : arena.toNat % 16 = 0) (low : 0 < arena.toNat)
    (fit : arena.toNat + 2 ^ w ≤ 2 ^ 47)
    (h : (throwLibrary (slotHeap (Data p) blank arena own) (Flight.free _)).ready s) :
    ∃ t, (throwLibrary (slotHeap (Data p) blank arena own) (Flight.free _)).reply s t ∧
      p.Unwritten s.mem t.mem := by
  obtain ⟨k, pc, -, needs⟩ := h
  suffices ∃ t, k.effect (slotHeap (Data p) blank arena own) (Flight.free _) s t ∧
      p.Unwritten s.mem t.mem by
    obtain ⟨t, effect, still⟩ := this
    refine ⟨t, fun j at_ => ?_, still⟩
    obtain rfl := ThrowService.base_inj (pc.symm.trans at_)
    exact effect
  have inside {heap : Memory} (still : ∀ x, ¬Data p x → heap x = s.mem x) :
      p.Unwritten s.mem heap := fun x no => still x fun own => no own.2.2
  cases k with
  | length =>
    obtain ⟨text, there, -⟩ := needs
    exact ⟨respond s (word text.length) s.mem, ⟨SlotReply.back _ _, .refl,
      fun other there' => congrArg word (there.length_eq there'.toZeroText)⟩, .refl⟩
  | copy =>
    refine ⟨respond s 0 (moved s.mem (s.regs 7) (s.regs 6) (s.regs 2).toNat), ⟨SlotReply.back _ _,
      moved_changes _, fun i lt => moved_read (lt_trans lt (s.regs 2).isLt) lt⟩, fun x no =>
        ite_eq_right fun lt => no ?_⟩
    exact (RV64.Span.hit needs.2.1 lt).2
  | allocate =>
    obtain ⟨-, k, room⟩ := needs
    obtain ⟨heap, a, grant, still⟩ :=
      SlotHeap.grants (n := 16) even low fit (by decide) (by decide) room
    exact ⟨respond s a heap, ⟨SlotReply.back _ _, grant⟩, inside still⟩
  | describe =>
    obtain ⟨mine, use, -, -, -, -, ⟨n, small, size, -⟩, k, room⟩ := needs
    obtain ⟨heap, rep, grant, text, still⟩ :=
      SlotHeap.describes (rs := throwScratch .describe s) even low fit small mine room
    refine ⟨respond s 0 heap, ⟨SlotReply.back _ _, fun n' small' size' => ?_⟩, fun x no =>
      still x (fun own => no own.2.2) (not_lt.mp fun lt => no (RV64.Span.hit use lt).2)⟩
    obtain rfl : n = n' := by
      have := congrArg BitVec.toNat (size.symm.trans size')
      rw [word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
      omega
    exact ⟨rep, grant, text⟩
  | raise =>
    obtain ⟨⟨rep, n, object⟩, -, -, -, pad, g, caught, -⟩ := needs
    obtain ⟨heap, mid, one, two, still⟩ := SlotHeap.releases_both (rs := throwScratch .raise s)
      object.live object.object fun same =>
        object.apart (s.regs 7) (by simp [Hits]) (by simp [Hits, same])
    refine ⟨land s pad g heap, fun pad' g' rep' n' caught' object' => ?_, inside still⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (caught.symm.trans caught'))
    have same : rep' = rep := by
      have := object'.link.symm.trans object.link
      simpa using this
    subst same
    obtain rfl := Nat.add_right_cancel (SlotHeap.unique fit object.live object'.live)
    exact ⟨land_raised _ _ _, mid, one, two⟩
  | begin => exact ⟨respond s 0 s.mem, ⟨SlotReply.back _ _, .refl, trivial⟩, .refl⟩
  | finish => exact ⟨respond s 0 s.mem, ⟨SlotReply.back _ _, .refl⟩, .refl⟩

/-- Every admitted call of a function of the runtime has a reply. -/
theorem throwLibrary_replies (own : ∀ i < 2 ^ w, Data p (arena + word i))
    (even : arena.toNat % 16 = 0) (low : 0 < arena.toNat)
    (fit : arena.toNat + 2 ^ w ≤ 2 ^ 47)
    (h : (throwLibrary (slotHeap (Data p) blank arena own) (Flight.free _)).ready s) :
    ∃ t, (throwLibrary (slotHeap (Data p) blank arena own) (Flight.free _)).reply s t :=
  (throwLibrary_confined own even low fit h).imp fun _ => And.left

end BtcLean.Impl.ISA.X86
