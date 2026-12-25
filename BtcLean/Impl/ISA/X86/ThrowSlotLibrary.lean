import BtcLean.Impl.ISA.HeapGrantChanges
import BtcLean.Impl.ISA.HeapPoke
import BtcLean.Impl.ISA.SlotHeapReplies
import BtcLean.Impl.ISA.X86.SlotReply
import BtcLean.Impl.ISA.X86.StackReads
import BtcLean.Impl.ISA.X86.ThrowLibrary

/-!
  # The contract of the exception runtime of x86-64 Core can be met

  Checked claims:
  * With the slot allocator every admitted call of a function of the
    exception runtime has a reply. The contract is not vacuous.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.SlotHeap (slotHeap)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open SlotReply (respond moved moved_changes moved_read)

variable {p : Permissions} {arena : Word} {blank : Memory} {s : State}

/-- Records of the runtime that admit every state. -/
def freeFlight {ok : Word → Prop} (H : Heap ok) : Flight H :=
  ⟨fun _ _ => True, fun _ => True, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- A size belongs to one block. -/
private theorem unique {ok : Word → Prop} {own : ∀ i < 2 ^ 26, ok (arena + word i)}
    (fit : arena.toNat + 2 ^ 26 ≤ 2 ^ 47) {m : Memory} {b : Word} {n n' : Nat}
    (one : (slotHeap ok blank arena own).block m b n)
    (two : (slotHeap ok blank arena own).block m b n') : n = n' := by
  obtain ⟨i, lt, eq, -, size⟩ := one
  obtain ⟨j, lt', eq', -, size'⟩ := two
  obtain rfl := SlotHeap.slot_inj fit lt lt' (eq.symm.trans eq')
  exact size.symm.trans size'

/-- The state in which a handler starts. -/
private def land (s : State) (pad : Word) (g : Nat → Word) (m : Memory) : State :=
  { pc := pad
    regs := fun j => if j = dfSlot then 0 else g j
    flags := s.flags
    mem := m
    fsBase := s.fsBase }

private theorem land_raised {H : Heap (Data p)} (pad : Word) (g : Nat → Word) (m : Memory) :
    Raised (freeFlight H) s (land s pad g m) pad g := by
  refine ⟨rfl, ?_, rfl, by simp [State.directionFlag, land, dfSlot], trivial⟩
  intro j mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- The memory in which the object `obj` has the text block `rep`. -/
private def linked (m : Memory) (obj rep : Word) (n : Nat) : Memory :=
  storeLE 4 (storeLE 8 (storeLE 8 m (obj + 8#64) (rep + 24#64)) (rep + 8#64) (word n))
    (rep + 16#64) 0

private def linkSlots (obj rep : Word) : List (Word × Nat) :=
  [(obj + 8#64, 8), (rep + 8#64, 8), (rep + 16#64, 4)]

private theorem linked_changes {m : Memory} {obj rep : Word} {n : Nat} :
    Changes (linkSlots obj rep) m (linked m obj rep n) :=
  ((storeLE_changes.mono (by simp [linkSlots])).trans
    (storeLE_changes.mono (by simp [linkSlots]))).trans (storeLE_changes.mono (by simp [linkSlots]))

private theorem linked_text {H : Heap (Data p)} {m : Memory} {obj rep : Word} {n : Nat}
    (live : H.block (linked m obj rep n) rep (n + 25))
    (apart : Apart (rep, n + 25) (obj + 8#64, 8)) : ErrorText H (linked m obj rep n) obj rep n := by
  have part8 : Part (rep + 8#64, 8) (rep, n + 25) := Part.at_ (s := (rep, n + 25)) 8#64 8 (by
    change 8 + 8 ≤ n + 25; omega)
  have part16 : Part (rep + 16#64, 4) (rep, n + 25) := Part.at_ (s := (rep, n + 25)) 16#64 4 (by
    change 16 + 4 ≤ n + 25; omega)
  have fields : Apart (rep + 16#64, 4) (rep + 8#64, 8) := by
    have := Apart.behind (a := rep + 8#64) (n := 4) (k := 8) 8#64 (by decide) (by decide)
    rwa [BitVec.add_assoc] at this
  refine ⟨live, ?_, ?_, ?_⟩
  · refine (storeLE_changes.read (Clear.single (apart.mono part16).reads)).trans ?_
    refine (storeLE_changes.read (Clear.single (apart.mono part8).reads)).trans ?_
    exact Scan.read_eight ..
  · refine (storeLE_changes.read (Clear.single fields.reads)).trans ?_
    exact Scan.read_eight ..
  · rw [linked, StackReads.four]
    decide

/-- Every admitted call of a function of the runtime has a reply. -/
theorem throwLibrary_replies (own : ∀ i < 2 ^ 26, Data p (arena + word i))
    (even : arena.toNat % 16 = 0) (low : 0 < arena.toNat)
    (fit : arena.toNat + 2 ^ 26 ≤ 2 ^ 47)
    (h : (throwLibrary (slotHeap (Data p) blank arena own) (freeFlight _)).ready s) :
    ∃ t, (throwLibrary (slotHeap (Data p) blank arena own) (freeFlight _)).reply s t := by
  obtain ⟨k, pc, -, needs⟩ := h
  suffices ∃ t, k.effect (slotHeap (Data p) blank arena own) (freeFlight _) s t by
    obtain ⟨t, effect⟩ := this
    refine ⟨t, fun j at_ => ?_⟩
    obtain rfl := ThrowService.base_inj (pc.symm.trans at_)
    exact effect
  cases k with
  | length =>
    obtain ⟨text, there, -⟩ := needs
    exact ⟨respond s (word text.length) s.mem, SlotReply.back _ _, .refl,
      fun other there' => congrArg word (there.length_eq there'.toZeroText)⟩
  | copy =>
    exact ⟨respond s 0 (moved s.mem (s.regs 7) (s.regs 6) (s.regs 2).toNat), SlotReply.back _ _,
      moved_changes _, fun i lt => moved_read (lt_trans lt (s.regs 2).isLt) lt⟩
  | allocate =>
    obtain ⟨-, k, room⟩ := needs
    obtain ⟨heap, a, grant⟩ := SlotHeap.grants (n := 16) even low fit (by decide) (by decide) room
    exact ⟨respond s a heap, SlotReply.back _ _, grant⟩
  | describe =>
    obtain ⟨mine, -, -, -, -, -, ⟨n, small, size, -⟩, k, room⟩ := needs
    obtain ⟨mid, rep, grant⟩ := SlotHeap.grants (n := n + 25)
      (rs := (s.regs 7, 16) :: throwScratch .describe s) even low fit (by omega) (by omega) room
    have apart : Apart (rep, n + 25) (s.regs 7 + 8#64, 8) :=
      Apart.of_reads (r := (s.regs 7 + 8#64, 8)) (grant.apart (mine.field 8 8 (by decide)))
    have live := grant.owned
    have mine' : (slotHeap (Data p) blank arena own).Owned mid (s.regs 7) 16 :=
      fun i lt => grant.taken _ (mine i lt)
    have filled := grant.changes (linked_changes (obj := s.regs 7) (n := n)) (by
      simp only [linkSlots, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
        and_true]
      exact ⟨mine'.field 8 8 (by decide), live.field 8 8 (by omega), live.field 16 4 (by omega)⟩)
      (by
        simp only [linkSlots, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
          and_true]
        exact ⟨⟨_, List.mem_cons_of_mem _ List.mem_cons_self,
            Part.at_ (s := (s.regs 7, 16)) 8#64 8 (by change 8 + 8 ≤ 16; decide)⟩,
          ⟨_, List.mem_cons_self, Part.at_ (s := (rep, n + 25)) 8#64 8 (by
            change 8 + 8 ≤ n + 25; omega)⟩,
          ⟨_, List.mem_cons_self, Part.at_ (s := (rep, n + 25)) 16#64 4 (by
            change 16 + 4 ≤ n + 25; omega)⟩⟩)
    refine ⟨respond s 0 (linked mid (s.regs 7) rep n), SlotReply.back _ _,
      fun n' small' size' => ?_⟩
    obtain rfl : n = n' := by
      have := congrArg BitVec.toNat (size.symm.trans size')
      rw [word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
      omega
    exact ⟨rep, filled, linked_text filled.live apart⟩
  | raise =>
    obtain ⟨⟨rep, n, object⟩, -, -, -, pad, g, caught, -⟩ := needs
    obtain ⟨mid, one⟩ := SlotHeap.releases (rs := throwScratch .raise s) object.live
    have other : s.regs 7 ≠ rep := fun same =>
      object.apart (s.regs 7) (by simp [Hits]) (by simp [Hits, same])
    obtain ⟨heap, two⟩ := SlotHeap.releases (rs := throwScratch .raise s)
      (one.blocks _ _ object.object other)
    refine ⟨land s pad g heap, fun pad' g' rep' n' caught' object' => ?_⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (caught.symm.trans caught'))
    have same : rep' = rep := by
      have := object'.link.symm.trans object.link
      simpa using this
    subst same
    obtain rfl := Nat.add_right_cancel (unique fit object.live object'.live)
    exact ⟨land_raised _ _ _, mid, one, two⟩
  | begin => exact ⟨respond s 0 s.mem, SlotReply.back _ _, .refl, trivial⟩
  | finish => exact ⟨respond s 0 s.mem, SlotReply.back _ _, .refl⟩

end BtcLean.Impl.ISA.X86
