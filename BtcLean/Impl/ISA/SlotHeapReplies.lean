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
    (slot arena i).toNat = arena.toNat + 65536 * i := by
  have bound := slots_le w
  rw [slot, word, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- Different slots have different addresses. -/
theorem slot_inj (fit : arena.toNat + 2 ^ w ≤ 2 ^ 47) {i j : Nat} (one : i < slots w)
    (two : j < slots w) (same : slot arena i = slot arena j) : i = j := by
  have := congrArg BitVec.toNat same
  rw [slot_nat fit one, slot_nat fit two] at this
  omega

private theorem slot_byte {i j : Nat} (lt : i < slots w) (small : j < 65536)
    (taken : Taken w blank arena m (slot arena i + word j)) : j < size w blank arena m i := by
  have at_ : slot arena i + word j = arena + word (65536 * i + j) := by
    rw [slot, BitVec.add_assoc, word, word, word, ← BitVec.ofNat_add]
  have bound := slots_le w
  have := taken (by rw [at_, distance] <;> omega)
  rwa [at_, distance (by omega), show (65536 * i + j) % 65536 = j by omega,
    show (65536 * i + j) / 65536 = i by omega] at this

/-- A byte in the arena, seen from its slot. -/
private theorem slot_split (x : Word) :
    x = slot arena ((x - arena).toNat / 65536) + word ((x - arena).toNat % 65536) := by
  rw [slot, BitVec.add_assoc, show word (65536 * ((x - arena).toNat / 65536)) +
      word ((x - arena).toNat % 65536) = word (x - arena).toNat by
    rw [word, word, word, ← BitVec.ofNat_add, Nat.div_add_mod],
    word, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

private theorem slot_offset {i j : Nat} (small : j < 2 ^ 64) :
    (slot arena i + word j - slot arena i).toNat = j := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]

/-- Taken bytes stay taken unless they belonged to the changed slot. -/
private theorem taken_resize {i : Nat} (lt : i < slots w) (small : n ≤ 57344) {x : Word}
    (taken : Taken w blank arena m x) (gap : size w blank arena m i ≤ (x - slot arena i).toNat ∨
      size w blank arena m i ≤ n) : Taken w blank arena (resize blank arena m i n) x := by
  intro near
  have old := taken near
  rw [size_resize lt small]
  split
  · rename_i same
    rw [same] at old
    rcases gap with far | more
    · have split := slot_split (arena := arena) x
      rw [same] at split
      rw [split, slot_offset (by omega)] at far
      omega
    · omega
  · exact old

private theorem block_resize {i : Nat} (lt : i < slots w) (small : n ≤ 57344)
    {c : Word} {j : Nat}
    (block : (slotHeap ok blank arena own).block m c j) (other : c ≠ slot arena i) :
    (slotHeap ok blank arena own).block (resize blank arena m i n) c j := by
  obtain ⟨q, valid, rfl, pos, size⟩ := block
  refine ⟨q, valid, rfl, pos, ?_⟩
  rw [size_resize lt small, ite_eq_right fun same => other (by rw [same])]
  exact size

private theorem free_resize {i : Nat} (lt : i < slots w) (small : n ≤ 57344) :
    (free (w := w) blank arena m).card ≤
      (free (w := w) blank arena (resize blank arena m i n)).card + 1 := by
  refine le_trans (Finset.card_le_card (t := insert i (free (w := w) blank arena
      (resize blank arena m i n))) ?_)
    (Finset.card_insert_le _ _)
  intro j mem
  simp only [free, Finset.mem_filter, Finset.mem_insert, Finset.mem_range] at mem ⊢
  rw [size_resize lt small]
  by_cases same : j = i
  · exact .inl same
  · exact .inr ⟨mem.1, by rw [ite_eq_right same]; exact mem.2⟩

/-- A request has a result. -/
theorem grants (even : arena.toNat % 16 = 0) (low : 0 < arena.toNat)
    (fit : arena.toNat + 2 ^ w ≤ 2 ^ 47) (pos : 0 < n) (small : n ≤ 57344)
    (room : (slotHeap ok blank arena own).room m (k + 1)) :
    ∃ heap a, (slotHeap ok blank arena own).Grant rs m heap n a := by
  have some : (free (w := w) blank arena m).Nonempty :=
    Finset.card_pos.mp (lt_of_lt_of_le (Nat.succ_pos k) room)
  obtain ⟨i, mem⟩ := some
  simp only [free, Finset.mem_filter, Finset.mem_range] at mem
  obtain ⟨lt, none⟩ := mem
  have at_ := slot_nat fit lt
  have bound := slots_le w
  refine ⟨resize blank arena m i n, slot arena i, ?_, ?_, ?_, ?_,
      fun x taken _ => resize_kept lt taken,
    fun x taken => taken_resize lt small taken (.inr (by omega)), ?_, fun b j block => ?_,
    fun j room => ?_⟩
  · intro j le taken
    have := slot_byte lt (by omega) taken
    omega
  · rw [at_]
    omega
  · intro zero
    rw [zero] at at_
    have : (0 : Word).toNat = 0 := rfl
    omega
  · omega
  · exact ⟨i, lt, rfl, pos, by rw [size_resize lt small, ite_eq_left rfl]⟩
  · refine block_resize lt small block fun same => ?_
    obtain ⟨q, valid, eq, pos, size⟩ := block
    obtain rfl := slot_inj fit valid lt (eq.symm.trans same)
    omega
  · have := free_resize (w := w) (blank := blank) (arena := arena) (m := m) lt small
    change j + 1 ≤ _ at room
    change j ≤ _
    omega

/-- A release has a result. -/
theorem releases (block : (slotHeap ok blank arena own).block m b n) :
    ∃ heap, (slotHeap ok blank arena own).Release rs m heap b n := by
  obtain ⟨i, lt, rfl, -, same⟩ := block
  refine ⟨resize blank arena m i 0, fun x taken _ => resize_kept lt taken,
    fun x taken far => taken_resize lt (by omega) taken (.inl (same ▸ far)),
    fun c j block other => block_resize lt (by omega) block other, fun j room => ?_⟩
  refine le_trans room (Finset.card_le_card fun q mem => ?_)
  simp only [free, Finset.mem_filter, Finset.mem_range] at mem ⊢
  rw [size_resize lt (by omega)]
  exact ⟨mem.1, by split <;> [rfl; exact mem.2]⟩

/-- A change of size has a result in the same place. -/
theorem regrants (even : arena.toNat % 16 = 0) (low : 0 < arena.toNat)
    (fit : arena.toNat + 2 ^ w ≤ 2 ^ 47) (pos : 0 < n) (small : n ≤ 57344)
    (block : (slotHeap ok blank arena own).block m b k) :
    ∃ heap a, (slotHeap ok blank arena own).Regrant rs m heap b k n a := by
  obtain ⟨i, lt, rfl, -, same⟩ := block
  have at_ := slot_nat fit lt
  have bound := slots_le w
  have most := size_le (w := w) (blank := blank) (arena := arena) (m := m) (i := i)
  refine ⟨resize blank arena m i n, slot arena i, ?_, ?_, ?_, ?_, fun j one two => ?_,
    fun x taken _ => resize_kept lt taken,
    fun x taken far => taken_resize lt small taken (.inl (same ▸ far)), ?_,
    fun c j block other => block_resize lt small block other, fun j room => ?_⟩
  · intro j le taken
    rw [slot_offset (by omega), ← same]
    exact slot_byte lt (by omega) taken
  · rw [at_]
    omega
  · intro zero
    rw [zero] at at_
    have : (0 : Word).toNat = 0 := rfl
    omega
  · omega
  · refine resize_kept lt ((slotHeap ok blank arena own).inside m _ k ⟨i, lt, rfl, ?_, same⟩ j one)
    omega
  · exact ⟨i, lt, rfl, pos, by rw [size_resize lt small, ite_eq_left rfl]⟩
  · have := free_resize (w := w) (blank := blank) (arena := arena) (m := m) lt small
    change j + 1 ≤ _ at room
    change j ≤ _
    omega

end BtcLean.Impl.ISA.SlotHeap
