import BtcLean.Impl.ISA.GoBump
import BtcLean.Impl.ISA.GoEffect

/-!
  # The calls of the bump allocator

  Each call that touches the records writes all of them again. So the cache is
  valid after each call.

  Checked claims:
  * An allocation returns free words, takes the stated room and keeps all bytes
    in use.
  * The counter grows by the number of words that an allocation takes.
  * There is one place for a method table, so each call keeps all tables.
  * The records after a call hold a valid cache and a method table.
-/

namespace BtcLean.Impl.ISA.GoBump

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {C : GoAssert} {A : GoBump C} {p : Permissions} {m : Memory} {x sp : Word} {n k : Nat}
  {rs : List (Word × Nat)}

/-- Write the records with `k` words in use. -/
def settle (A : GoBump C) (m : Memory) (k : Nat) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m A.slot (word k))
    A.first A.cache) A.last A.cache) A.cache 0) (A.cache + 8) 0) (A.table + 24) C.write

/-- The next free word. -/
def top (A : GoBump C) (m : Memory) : Word := word (A.low + 8 * A.used m)

/-- Take `n` bytes with the contents `f`. -/
def take (A : GoBump C) (m : Memory) (n : Nat) (f : Nat → BitVec 8) : Memory := fun x =>
  if (x - A.top m).toNat < n then f (x - A.top m).toNat
  else A.settle m (A.used m + (n + 7) / 8) x

private theorem ranges (A : GoBump C) : A.slot.toNat + 8 < 2 ^ 64 ∧
    A.first.toNat + 8 < 2 ^ 64 ∧ A.last.toNat + 8 < 2 ^ 64 ∧ A.cache.toNat + 24 < 2 ^ 64 ∧
    A.table.toNat + 32 < 2 ^ 64 := by
  have := A.order
  have := A.stop
  omega

/-- Nothing else changes. -/
theorem settle_off (off : ¬A.Record x) : A.settle m k x = m x := by
  have r := A.ranges
  have bound := x.isLt
  have away {a : Word} {n : Nat} (fits : a.toNat + n < 2 ^ 64)
      (gap : ¬(a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + n)) : n ≤ (x - a).toNat := by
    rw [BitVec.toNat_sub]
    omega
  unfold Record at off
  have outside : Outside [(A.slot, 8), (A.first, 8), (A.last, 8), (A.cache, 24), (A.table, 32)]
      x := by
    intro r one
    simp only [List.mem_cons, List.not_mem_nil, or_false] at one
    rcases one with rfl | rfl | rfl | rfl | rfl
    · exact away (a := A.slot) (n := 8) (by omega) (by tauto)
    · exact away (a := A.first) (n := 8) (by omega) (by tauto)
    · exact away (a := A.last) (n := 8) (by omega) (by tauto)
    · exact away (a := A.cache) (n := 24) (by omega) (by tauto)
    exact away (a := A.table) (n := 32) (by omega) (by tauto)
  have zero (a : Word) : a = a + BitVec.ofNat 64 0 := (BitVec.add_zero a).symm
  exact ((((((Changes.store
    (rs := [(A.slot, 8), (A.first, 8), (A.last, 8), (A.cache, 24), (A.table, 32)])
    (off := 0) (size := 8) (by simp) (by decide) (zero _) _ _).trans
    (.store (off := 0) (size := 8) (by simp) (by decide) (zero _) _ _)).trans
    (.store (off := 0) (size := 8) (by simp) (by decide) (zero _) _ _)).trans
    (.store (off := 0) (size := 24) (by simp) (by decide) (zero _) _ _)).trans
    (.store (off := 8) (size := 24) (by simp) (by decide) rfl _ _)).trans
    (.store (off := 24) (size := 32) (by simp) (by decide) rfl _ _)) x outside

private theorem miss {a b v : Word} (left : a.toNat + 8 ≤ 2 ^ 64) (right : b.toNat + 8 ≤ 2 ^ 64)
    (h : a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat) :
    readLE (storeLE 8 m a v) b 8 = readLE m b 8 := by
  refine DisjointRead.read_store (fun i hi => ?_) m v
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem back (a v : Word) : readLE (storeLE 8 m a v) a 8 = v :=
  BtcLean.Impl.Btcd.RiscV.readLE_store64 m a v

/-- The values of the records. -/
theorem settle_read (A : GoBump C) (m : Memory) (k : Nat) :
    readLE (A.settle m k) A.slot 8 = word k ∧ (readLE (A.settle m k) A.first 8 = A.cache ∧
      readLE (A.settle m k) A.last 8 = A.cache) ∧
      readLE (A.settle m k) A.cache 8 = 0 ∧ readLE (A.settle m k) (A.cache + 8) 8 = 0 ∧
      readLE (A.settle m k) (A.table + 24) 8 = C.write := by
  have r := A.ranges
  have o := A.order
  have entry : (A.cache + 8).toNat = A.cache.toNat + 8 := by
    simp only [BitVec.toNat_add, BitVec.reduceToNat]
    omega
  have write : (A.table + 24).toNat = A.table.toNat + 24 := by
    simp only [BitVec.toNat_add, BitVec.reduceToNat]
    omega
  unfold settle
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, back _ _⟩
  · iterate 5 rw [miss (by omega) (by omega) (by omega)]
    exact back _ _
  · iterate 4 rw [miss (by omega) (by omega) (by omega)]
    exact back _ _
  · iterate 3 rw [miss (by omega) (by omega) (by omega)]
    exact back _ _
  · iterate 2 rw [miss (by omega) (by omega) (by omega)]
    exact back _ _
  rw [miss (by omega) (by omega) (by omega)]
  exact back _ _

private theorem own {a : Word} {n : Nat} (fits : a.toNat + n < 2 ^ 64)
    (inner : ∀ x : Word, a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + n → A.Record x)
    (read : ∀ x, A.Record x → p.readable x) (aligned : a.toNat % 8 = 0) :
    GoAssert.Kept p A.heap a n := by
  have all : Span A.Record a n := by
    refine ⟨by omega, fun i hi => inner _ ?_⟩
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  exact ⟨aligned, ⟨all.1, fun i hi => read _ (all.2 i hi)⟩, all⟩

/-- The records hold a valid cache and a method table. -/
theorem settled (read : ∀ x, A.Record x → p.readable x) :
    C.Cached p A.heap (A.settle m k) ∧ C.Table p A.heap (A.settle m k) A.table := by
  have r := A.ranges
  obtain ⟨⟨one, two⟩, cache, table, -⟩ := A.aligned
  obtain ⟨-, ⟨left, right⟩, mask, entry, write⟩ := A.settle_read m k
  have tab : C.Table p A.heap (A.settle m k) A.table :=
    ⟨own (by omega) (fun x h => .inr (.inr (.inr (.inr h)))) read table, write⟩
  have slot : GoAssert.slot A.cache 0 C.hash = A.cache + 8 := by
    unfold GoAssert.slot
    rw [show C.hash &&& 0 = 0 from BitVec.and_zero, show (0 : Word) <<< 4 + 8 = 8 by decide,
      BitVec.add_comm]
  have place : (A.cache + 8).toNat = A.cache.toNat + 8 := by
    simp only [BitVec.toNat_add, BitVec.reduceToNat]
    omega
  have site {cell : Word} (at_ : readLE (A.settle m k) cell 8 = A.cache)
      (kept : GoAssert.Kept p A.heap cell 8) : C.CachedAt p A.heap (A.settle m k) cell := by
    refine ⟨kept, ?_, 0, ?_⟩
    · rw [at_]
      exact own (by omega) (fun x h => .inr (.inr (.inr (.inl ⟨h.1, by omega⟩)))) read cache
    rw [at_, mask]
    unfold GoAssert.Probe
    rw [slot]
    exact ⟨own (by omega) (fun x h => .inr (.inr (.inr (.inl ⟨by omega, by omega⟩)))) read
      (by omega), .inl entry⟩
  refine ⟨fun cell mem => ?_, tab⟩
  rw [A.cells, List.mem_cons, List.mem_singleton] at mem
  rcases mem with rfl | rfl
  · exact site left (own (by omega) (fun x h => .inl h) read one)
  exact site right (own (by omega) (fun x h => .inr (.inl h)) read two)

/-- There is only one place for a method table. -/
theorem table_eq {tab : Word} (h : C.Table p A.heap m tab) : tab = A.table := by
  obtain ⟨⟨-, -, span⟩, -⟩ := h
  have r := A.ranges
  have o := A.order
  have at_ (i : Nat) (hi : i < 32) :
      A.first.toNat ≤ tab.toNat + i ∧ tab.toNat + i < A.first.toNat + 8 ∨
        A.last.toNat ≤ tab.toNat + i ∧ tab.toNat + i < A.last.toNat + 8 ∨
        A.slot.toNat ≤ tab.toNat + i ∧ tab.toNat + i < A.slot.toNat + 8 ∨
        A.cache.toNat ≤ tab.toNat + i ∧ tab.toNat + i < A.cache.toNat + 24 ∨
        A.table.toNat ≤ tab.toNat + i ∧ tab.toNat + i < A.table.toNat + 32 := by
    have one : A.Record _ := span.2 i hi
    have fits := span.1
    simp only [Record, BitVec.toNat_add, BitVec.toNat_ofNat] at one
    omega
  apply BitVec.eq_of_toNat_eq
  have first := at_ 0 (by decide)
  have last := at_ 31 (by decide)
  have z := at_ (A.first.toNat + 8 - tab.toNat)
  have a := at_ (A.last.toNat + 8 - tab.toNat)
  have b := at_ (A.slot.toNat + 8 - tab.toNat)
  have c := at_ (A.cache.toNat + 24 - tab.toNat)
  omega

private theorem used_eq {out : Memory} (small : k ≤ A.size)
    (h : readLE out A.slot 8 = word k) : A.used out = k := by
  have := A.stop
  rw [used, h, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

/-- A new counter that covers `n` more words is an effect of the runtime. -/
private theorem counted {out : Memory} (read : ∀ x, A.Record x → p.readable x)
    (room : k ≤ A.size - A.used m)
    (same : ∀ x, A.Record x → out x = A.settle m (A.used m + k) x)
    (kept : ∀ x, x.toNat < A.low + 8 * A.used m ∨ A.low + 8 * A.size + A.gap ≤ x.toNat →
      ¬A.Record x → out x = m x) :
    GoEffect p C A.heap sp rs (8 * k) m out ∧ A.used out = A.used m + k := by
  have low : A.used m ≤ A.size := min_le_left _ _
  have settled := A.settled (p := p) (m := m) (k := A.used m + k) read
  have value := (A.heap.view (A.settle m (A.used m + k)) out same)
  have first : A.used (A.settle m (A.used m + k)) = A.used m + k :=
    used_eq (by omega) (A.settle_read m _).1
  have room_eq : 8 * (A.size - A.used out) = 8 * (A.size - (A.used m + k)) := by
    have eq := value.2
    change 8 * (A.size - A.used out) = 8 * (A.size - A.used (A.settle m _)) at eq
    rwa [first] at eq
  have high : A.used out ≤ A.size := min_le_left _ _
  have now : A.used out = A.used m + k := by omega
  refine ⟨⟨⟨fun x live => ?_, ?_⟩, fun x safe _ => kept x safe.live safe.user, fun tab t => ?_,
    fun _ => settled.1.same same⟩, now⟩
  · change _ ∨ _
    rw [now]
    change _ ∨ _ at live
    omega
  · change 8 * (A.size - A.used m) ≤ 8 * (A.size - A.used out) + 8 * k
    omega
  rw [A.table_eq t]
  exact settled.2.same same

/-- Outside the free part of the arena, an allocation only writes the records. -/
private theorem take_off (room : A.heap.charge n ≤ A.heap.room m) (f : Nat → BitVec 8)
    (h : x.toNat < A.low + 8 * A.used m ∨ A.low + 8 * A.size + A.gap ≤ x.toNat) :
    A.take m n f x = A.settle m (A.used m + (n + 7) / 8) x := by
  have stop := A.stop
  have low : A.used m ≤ A.size := min_le_left _ _
  change 8 * ((n + 7) / 8) ≤ 8 * (A.size - A.used m) at room
  have at_ : (A.top m).toNat = A.low + 8 * A.used m := by
    rw [top, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold take
  rw [ite_eq_right]
  have := x.isLt
  rw [BitVec.toNat_sub, at_]
  omega

private theorem take_record (room : A.heap.charge n ≤ A.heap.room m) (f : Nat → BitVec 8)
    (mine : A.Record x) : A.take m n f x = A.settle m (A.used m + (n + 7) / 8) x :=
  take_off room f (.inl (by have := A.order; unfold Record at mine; omega))

/-- An allocation adds its words to the words in use. -/
theorem take_used (room : A.heap.charge n ≤ A.heap.room m) (f : Nat → BitVec 8) :
    A.used (A.take m n f) = A.used m + (n + 7) / 8 := by
  have low : A.used m ≤ A.size := min_le_left _ _
  have words := room
  change 8 * ((n + 7) / 8) ≤ 8 * (A.size - A.used m) at words
  exact (counted (p := ⟨fun _ => False, fun _ => True, fun _ => False, fun _ no => no.elim⟩)
    (sp := 0) (rs := []) (m := m) (k := (n + 7) / 8) (fun _ _ => trivial) (by omega)
    (fun x mine => take_record room f mine)
    (fun x live mine => (take_off room f live).trans (settle_off mine))).2

/-- After an allocation, the caches of the type assertion are valid. -/
theorem take_cached (read : ∀ x, A.Record x → p.readable x)
    (room : A.heap.charge n ≤ A.heap.room m) (f : Nat → BitVec 8) :
    C.Cached p A.heap (A.take m n f) :=
  (A.settled read).1.same fun _ mine => take_record room f mine

/-- Writing the records again costs nothing. -/
theorem settle_effect (read : ∀ x, A.Record x → p.readable x) :
    GoEffect p C A.heap sp rs 0 m (A.settle m (A.used m)) :=
  (counted (k := 0) read (Nat.zero_le _) (fun _ _ => rfl) fun _ _ off => settle_off off).1

/-- An allocation takes free words. Its bytes have the stated contents. -/
theorem take_spec (read : ∀ x, A.Record x → p.readable x)
    (arena : ∀ x : Word, A.low ≤ x.toNat → x.toNat < A.low + 8 * A.size →
      p.readable x ∧ p.writable x) (room : A.heap.charge n ≤ A.heap.room m) (f : Nat → BitVec 8) :
    (A.top m).toNat % 8 = 0 ∧ Span p.readable (A.top m) n ∧ Span p.writable (A.top m) n ∧
      (∀ i, i < n → ¬A.heap.live m (A.top m + word i)) ∧
      (∀ i, i < n → A.heap.live (A.take m n f) (A.top m + word i)) ∧
      (∀ i, i < n → A.take m n f (A.top m + word i) = f i) ∧
      GoEffect p C A.heap sp rs (A.heap.charge n) m (A.take m n f) := by
  have stop := A.stop
  have order := A.order
  have aligned := A.aligned.2.2.2
  have low : A.used m ≤ A.size := min_le_left _ _
  have words := room
  change 8 * ((n + 7) / 8) ≤ 8 * (A.size - A.used m) at room
  have at_ : (A.top m).toNat = A.low + 8 * A.used m := by
    rw [top, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have place (i : Nat) (hi : i < n) :
      (A.top m + BitVec.ofNat 64 i).toNat = A.low + 8 * A.used m + i := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, at_]
    omega
  have ⟨effect, now⟩ := counted (sp := sp) (rs := rs) (m := m) (k := (n + 7) / 8)
    (out := A.take m n f) read (by omega) (fun x mine => take_record words f mine)
    (fun x live mine => (take_off words f live).trans (settle_off mine))
  have inner (i : Nat) (hi : i < n) := arena (A.top m + BitVec.ofNat 64 i)
    (by rw [place i hi]; omega) (by rw [place i hi]; omega)
  refine ⟨by omega, ⟨by omega, fun i hi => (inner i hi).1⟩, ⟨by omega, fun i hi => (inner i hi).2⟩,
    fun i hi live => ?_, fun i hi => .inl ?_, fun i hi => ?_, effect⟩
  · change _ ∨ _ at live
    have := place i hi
    rw [word] at live
    omega
  · rw [now, word, place i hi]
    omega
  unfold take
  have eq : (A.top m + word i - A.top m).toNat = i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, word, BitVec.toNat_ofNat]
    omega
  rw [eq, ite_eq_left hi]

end BtcLean.Impl.ISA.GoBump
