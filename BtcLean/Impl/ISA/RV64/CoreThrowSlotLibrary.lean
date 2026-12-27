import BtcLean.Impl.ISA.RV64.CoreThrowLibrary
import BtcLean.Impl.ISA.RV64.Unwritten
import BtcLean.Impl.ISA.SlotHeapThrow

/-!
  # The contract of the exception runtime of RV64 Core can be met

  Checked claims:
  * With the slot allocator every admitted call of a function of the
    exception runtime has a reply. The contract is not vacuous.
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

/-- The state in which a handler starts. -/
private theorem land_raised {H : Heap (Data p)} (pad : Word) (g : Nat → Word) (m : Memory) :
    Raised (Flight.free H) ⟨pad, g, m⟩ pad g :=
  ⟨rfl, fun _ _ => rfl, trivial⟩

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
      p.Unwritten s.mem heap := fun x no => still x fun own => no own.2
  cases k with
  | length =>
    obtain ⟨text, there, -⟩ := needs
    exact ⟨respond s (word text.length) s.mem, ⟨respond_back _ _, .refl,
      fun other there' => congrArg word (there.length_eq there'.toZeroText)⟩, .refl⟩
  | allocate =>
    obtain ⟨-, k, room⟩ := needs
    obtain ⟨heap, a, grant, still⟩ :=
      SlotHeap.grants (n := 16) even low fit (by decide) (by decide) room
    exact ⟨respond s a heap, ⟨respond_back _ _, grant⟩, inside still⟩
  | describe =>
    obtain ⟨-, mine, use, -, -, -, -, -, ⟨n, small, size, -⟩, k, room⟩ := needs
    obtain ⟨heap, rep, grant, text, still⟩ := SlotHeap.describes (rs := throwScratch .describe s)
      even low fit small mine room
    refine ⟨respond s 0 heap, ⟨respond_back _ _, fun n' small' size' => ?_⟩, fun x no =>
      still x (fun own => no own.2) (not_lt.mp fun lt => no (use.hit lt))⟩
    obtain rfl : n = n' := by
      have := congrArg BitVec.toNat (size.symm.trans size')
      rw [word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
      omega
    exact ⟨rep, grant, text⟩
  | raise =>
    obtain ⟨⟨rep, n, object⟩, -, -, -, pad, g, caught, -⟩ := needs
    obtain ⟨heap, mid, one, two, still⟩ := SlotHeap.releases_both (rs := throwScratch .raise s)
      object.live object.object fun same =>
        object.apart (s.regs 10) (by simp [Hits]) (by simp [Hits, same])
    refine ⟨⟨pad, g, heap⟩, fun pad' g' rep' n' caught' object' => ?_, inside still⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (caught.symm.trans caught'))
    have same : rep' = rep := by
      have := object'.link.symm.trans object.link
      simpa using this
    subst same
    obtain rfl := Nat.add_right_cancel (SlotHeap.unique fit object.live object'.live)
    exact ⟨land_raised _ _ _, mid, one, two⟩
  | begin => exact ⟨respond s 0 s.mem, ⟨respond_back _ _, .refl, trivial⟩, .refl⟩
  | finish => exact ⟨respond s 0 s.mem, ⟨respond_back _ _, .refl⟩, .refl⟩

/-- Every admitted call of a function of the runtime has a reply. -/
theorem throwLibrary_replies (own : ∀ i < 2 ^ w, Data p (arena + word i))
    (even : arena.toNat % 16 = 0) (low : 0 < arena.toNat)
    (fit : arena.toNat + 2 ^ w ≤ 2 ^ 47)
    (h : (throwLibrary (slotHeap (Data p) blank arena own) (Flight.free _)).ready s) :
    ∃ t, (throwLibrary (slotHeap (Data p) blank arena own) (Flight.free _)).reply s t :=
  (throwLibrary_confined own even low fit h).imp fun _ => And.left

end BtcLean.Impl.ISA.RV64.CoreSpend
