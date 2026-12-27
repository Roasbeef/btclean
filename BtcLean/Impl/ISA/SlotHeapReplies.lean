import BtcLean.Impl.ISA.HeapMove
import BtcLean.Impl.ISA.SlotHeap

/-!
  # The results of the slot allocator

  Checked claims:
  * Every admitted request, release and change of size has a result that
    the storage contract allows.
-/

namespace BtcLean.Impl.ISA.SlotHeap

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {ok : Word → Prop} {arena b : Word} {blank m : Memory} {k n w : Nat}
  {rs : List (Word × Nat)} {own : ∀ i < 2 ^ w, ok (arena + word i)}

private theorem slot_nat (fit : arena.toNat + 2 ^ w ≤ 2 ^ 47) {i : Nat} (lt : i < slots w) :
    (slot w arena i).toNat = arena.toNat + 65536 * (slots w + i) := by
  have bound := slots_le w
  rw [slot, word, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- Different slots have different addresses. -/
theorem slot_inj (fit : arena.toNat + 2 ^ w ≤ 2 ^ 47) {i j : Nat} (one : i < slots w)
    (two : j < slots w) (same : slot w arena i = slot w arena j) : i = j := by
  have := congrArg BitVec.toNat same
  rw [slot_nat fit one, slot_nat fit two] at this
  omega

/-- Behind all blocks no byte is taken. -/
private theorem behind {i j : Nat} (last : ∀ q < slots w, 0 < size w blank arena m q →
    q + units (size w blank arena m q) ≤ i) (fits : i + units n ≤ slots w) (lt : j < n) :
    ¬Taken w blank arena m (slot w arena i + word j) := by
  have bound := slots_le w
  have space := units_bytes (n := n)
  have at_ : slot w arena i + word j = arena + word (65536 * (slots w + i) + j) := by
    rw [slot, BitVec.add_assoc, word, word, word, ← BitVec.ofNat_add]
  intro taken
  obtain ⟨q, near, valid⟩ := taken (by rw [at_, distance] <;> omega)
  have before := last q valid (by omega)
  have own := units_bytes (n := size w blank arena m q)
  rw [at_, from_slot _ (by omega) valid, ite_eq_left (by omega)] at near
  omega

/-- Taken bytes stay taken unless they belonged to the changed slot. -/
private theorem taken_resize {i : Nat} (fits : i + units n ≤ slots w) (small : n ≤ largeLimit)
    {x : Word} (taken : Taken w blank arena m x)
    (gap : size w blank arena m i ≤ (x - slot w arena i).toNat ∨ size w blank arena m i ≤ n) :
    Taken w blank arena (resize blank arena m i n) x := by
  intro near
  obtain ⟨q, old, valid⟩ := taken near
  refine ⟨q, ?_, valid⟩
  rw [size_resize fits small]
  split
  · rename_i same
    subst same
    omega
  · exact old

private theorem block_resize {i : Nat} (fits : i + units n ≤ slots w) (small : n ≤ largeLimit)
    {c : Word} {j : Nat}
    (block : (slotHeap ok blank arena own).block m c j) (other : c ≠ slot w arena i) :
    (slotHeap ok blank arena own).block (resize blank arena m i n) c j := by
  obtain ⟨q, valid, rfl, pos, size⟩ := block
  refine ⟨q, valid, rfl, pos, ?_⟩
  rw [size_resize fits small, ite_eq_right fun same => other (by rw [same])]
  exact size

/-- A new size changes only bytes of the arena. -/
private theorem resize_still (own : ∀ i < 2 ^ w, ok (arena + word i)) {i : Nat}
    (lt : i < slots w) {x : Word} (no : ¬ok x) : resize blank arena m i n x = m x := by
  refine ite_eq_right fun inside => ?_
  have bound := slots_le w
  have at_ : x = arena + word (8 * i + (x - label arena i).toNat) := by
    have place : label arena i = arena + BitVec.ofNat 64 (8 * i) := rfl
    rw [word, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq, ← BitVec.add_assoc,
      ← place, BitVec.add_comm, BitVec.sub_add_cancel]
  exact no (at_ ▸ own _ (by omega))

/-- A request has a result. Every byte that changes satisfies `ok`. -/
theorem grants (even : arena.toNat % 16 = 0) (low : 0 < arena.toNat)
    (fit : arena.toNat + 2 ^ w ≤ 2 ^ 47) (pos : 0 < n) (small : n ≤ largeLimit)
    (room : (slotHeap ok blank arena own).room m (k + units n)) :
    ∃ heap a, (slotHeap ok blank arena own).Grant rs m heap n a ∧
      ∀ x, ¬ok x → heap x = m x := by
  classical
  let most := Nat.findGreatest (Room w blank arena m) (slots w)
  have all : Room w blank arena m most := Nat.findGreatest_spec room.1 room
  have least (j : Nat) (more : Room w blank arena m j) : j ≤ most :=
    Nat.le_findGreatest more.1 more
  have enough := least _ room
  have bound := slots_le w
  have space := units_bytes (n := n)
  have limit := all.1
  obtain ⟨i, at_⟩ : ∃ i, i + most = slots w := ⟨slots w - most, by omega⟩
  have fits : i + units n ≤ slots w := by omega
  have lt : i < slots w := by unfold units at fits; omega
  have last (q : Nat) (valid : q < slots w) (some : 0 < size w blank arena m q) :
      q + units (size w blank arena m q) ≤ i := by
    have := all.2 q valid some
    omega
  have none : size w blank arena m i = 0 := by
    by_contra some
    have := last i lt (by omega)
    unfold units at this
    omega
  have nat := slot_nat (arena := arena) fit lt
  refine ⟨resize blank arena m i n, slot w arena i, ⟨fun j le => behind last fits le, ?_, ?_, ?_,
      fun x taken _ => resize_kept lt taken,
    fun x taken => taken_resize fits small taken (.inr (by omega)), ?_, fun b j block => ?_,
    fun j room => ⟨?_, fun q valid some => ?_⟩⟩, fun x => resize_still own lt⟩
  · rw [nat]
    omega
  · intro zero
    rw [zero] at nat
    have : (0 : Word).toNat = 0 := rfl
    omega
  · omega
  · exact ⟨i, lt, rfl, pos, by rw [size_resize fits small, ite_eq_left rfl]⟩
  · refine block_resize fits small block fun same => ?_
    obtain ⟨q, valid, eq, pos, size⟩ := block
    obtain rfl := slot_inj fit valid lt (eq.symm.trans same)
    omega
  · have := room.1
    omega
  · have enough := least _ room
    rw [size_resize fits small] at some ⊢
    split
    · omega
    · rename_i other
      rw [ite_eq_right other] at some
      have := last q valid some
      omega

/-- A release has a result. Every byte that changes satisfies `ok`. -/
theorem releases (block : (slotHeap ok blank arena own).block m b n) :
    ∃ heap, (slotHeap ok blank arena own).Release rs m heap b n ∧
      ∀ x, ¬ok x → heap x = m x := by
  obtain ⟨i, lt, rfl, -, same⟩ := block
  have fits : i + units 0 ≤ slots w := by unfold units; omega
  have small : 0 ≤ largeLimit := Nat.zero_le _
  refine ⟨resize blank arena m i 0, ⟨fun x taken _ => resize_kept lt taken,
    fun x taken far => taken_resize fits small taken (.inl (same ▸ far)),
    fun c j block other => block_resize fits small block other,
    fun j room => ⟨room.1, fun q valid some => ?_⟩⟩, fun x => resize_still own lt⟩
  rw [size_resize fits small] at some ⊢
  split at some
  · omega
  · rename_i other
    rw [ite_eq_right other]
    exact room.2 q valid some

/-- A change of size has a result. The block moves. Every byte that changes
satisfies `ok`. -/
theorem regrants (even : arena.toNat % 16 = 0) (low : 0 < arena.toNat)
    (fit : arena.toNat + 2 ^ w ≤ 2 ^ 47) (pos : 0 < n) (small : n ≤ 57344)
    (block : (slotHeap ok blank arena own).block m b k) {j : Nat}
    (room : (slotHeap ok blank arena own).room m (j + 1)) :
    ∃ heap a, (slotHeap ok blank arena own).Regrant rs m heap b k n a ∧
      ∀ x, ¬ok x → heap x = m x := by
  obtain ⟨mid, a, grant, still⟩ := grants (rs := []) even low fit pos (small.trans (by decide))
    (units_one small ▸ room)
  have live := (grant.changes (filled_changes (b := b) (n := min k n))
    (List.forall_mem_singleton.mpr (grant.owned.head _ (min_le_right _ _)))
    (List.forall_mem_singleton.mpr ⟨_, List.mem_cons_self, .head (min_le_right _ _)⟩)).blocks
      _ _ block
  obtain ⟨heap, release, fixed⟩ := releases (rs := []) live
  have some : 0 < k := by
    obtain ⟨-, -, -, some, -⟩ := block
    exact some
  refine ⟨heap, a, grant.regrant pos small block some release, fun x no =>
    (fixed x no).trans (.trans (filled_changes x fun r mem => ?_) (still x no))⟩
  obtain rfl := List.mem_singleton.mp mem
  by_contra! inside
  dsimp only at inside
  have := (slotHeap ok blank arena own).usable _ _ (grant.fresh (x - a).toNat (by omega))
  rw [word, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
  exact no this

end BtcLean.Impl.ISA.SlotHeap
