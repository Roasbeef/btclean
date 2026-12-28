import BtcLean.Impl.ISA.RV64.Chain.Go.SetLibrary
import BtcLean.Impl.ISA.RV64.Chain.Go.StateLibrary
import BtcLean.Impl.ISA.RV64.Chain.Model.Take

/-!
  # Sets in the simple program

  The runtime stores a set in a hash table. The simple library uses a linked
  list. The third word of the header points to the first node. A node has a
  zero, the pointer to the next node and the key. The empty group of a new map
  ends the list, because its first word is not zero.

  Checked claims:
  * `has_iff`: the memory determines the keys of a set.
  * `setLibrary`: the simple library meets all contracts for sets.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Symbolic
open Go Wide

/-- The size of the keys of a set type. -/
def keySize (t : Word) : Nat := if t = 0x4d8800#64 then 36 else 32

/-- A part of the ranges `ms` that does not meet the header at `p`. -/
def Cell (ms : List (Word × Nat)) (p : Word) (r : Word × Nat) : Prop :=
  (∃ s ∈ ms, Part r s) ∧ Apart (p, 48) r

/-- The list at `a` has these keys. The empty group of a new map ends it. -/
def Nodes (m : Memory) (k : Nat) (ms : List (Word × Nat)) (p : Word) :
    Word → List (List (BitVec 8)) → Prop
  | a, [] => readLE m a 8 = 0x8080808080808080#64 ∧ Cell ms p (a, 8)
  | a, key :: rest => readLE m a 8 = 0#64 ∧ keyAt m (a + 16#64) k = key ∧
      Cell ms p (a, 16 + k) ∧ Nodes m k ms p (readLE m (a + 8#64) 8) rest

/-- The sets of the simple library. -/
def sets : SetView where
  holds t m p ms K c := (p, 48) ∈ ms ∧ ∃ l, Nodes m (keySize t) ms p (readLE m (p + 16#64) 8) l ∧
    l.Nodup ∧ K = l.toFinset ∧ c = 56 * l.length
  total n := 56 * n

variable {serve : Word → State → State} {m m' : Memory} {k : Nat} {ms ms' : List (Word × Nat)}
  {p a t : Word} {l l' : List (List (BitVec 8))} {K K' : Finset (List (BitVec 8))} {c c' : Nat}

/-- A list has one meaning. -/
theorem Nodes.unique (h : Nodes m k ms p a l) (h' : Nodes m k ms' p a l') : l = l' := by
  induction l generalizing a l' with
  | nil =>
    cases l' with
    | nil => rfl
    | cons key rest => exact absurd (h.1.symm.trans h'.1) (by decide)
  | cons key rest ih =>
    cases l' with
    | nil => exact absurd (h.1.symm.trans h'.1) (by decide)
    | cons key' rest' =>
      rw [← h.2.1, ← h'.2.1, ih h.2.2.2 h'.2.2.2]

/-- Memories that agree outside the header agree on a node. -/
theorem Cell.agree {n : Nat} (h : Cell ms p (a, n))
    (eq : ∀ x, (∃ s ∈ ms, Hits s x) → ¬Hits (p, 48) x → m' x = m x) {b : Word} {j : Nat}
    (part : Part (b, j) (a, n)) : ∀ x, Hits (b, j) x → m' x = m x := fun x hit => by
  obtain ⟨⟨s, mem, sub⟩, off⟩ := h
  exact eq x ⟨s, mem, sub x (part x hit)⟩ fun other => off x other (part x hit)

/-- A part of a range at an offset. -/
theorem part_offset {i j n : Nat} (le : i + j ≤ n) (small : n < 2 ^ 64) :
    Part (a + BitVec.ofNat 64 i, j) (a, n) := fun x hit => by
  have hit : (x - (a + BitVec.ofNat 64 i)).toNat < j := hit
  change (x - a).toNat < n
  bv_omega

/-- Only the ranges of the list matter. -/
theorem Nodes.same (h : Nodes m k ms p a l) (small : k ≤ 36)
    (eq : ∀ x, (∃ s ∈ ms, Hits s x) → ¬Hits (p, 48) x → m' x = m x) (sub : ∀ s ∈ ms, s ∈ ms') :
    Nodes m' k ms' p a l := by
  have more {r} (h : Cell ms p r) : Cell ms' p r :=
    ⟨h.1.imp fun s h => ⟨sub s h.1, h.2⟩, h.2⟩
  induction l generalizing a with
  | nil => exact ⟨(read_agree (h.2.agree eq fun _ => id)).trans h.1, more h.2⟩
  | cons key rest ih =>
    obtain ⟨tag, key', cell, next⟩ := h
    have first := read_agree (cell.agree eq
      (by simpa using part_offset (a := a) (i := 0) (j := 8) (n := 16 + k) (by omega) (by omega)))
    have second := read_agree (cell.agree eq
      (part_offset (a := a) (i := 8) (j := 8) (n := 16 + k) (by omega) (by omega)))
    refine ⟨first.trans tag, ?_, more cell, ?_⟩
    · rw [← key']
      refine List.map_congr_left fun i mem => ?_
      have lt := List.mem_range.mp mem
      exact cell.agree eq (part_offset (a := a) (i := 16) (j := k) (n := 16 + k) (by omega)
        (by omega)) _ (hits_offset lt)
    · rw [second]
      exact ih next

/-- The key at X12 is in the set at X11. -/
def Has (s : State) : Prop := ∃ ms K c, sets.holds (s.regs 10) s.mem (s.regs 11) ms K c ∧
  keyAt s.mem (s.regs 12) (keySize (s.regs 10)) ∈ K

open Classical in
/-- `mapaccess2` looks for a key. -/
noncomputable def findKey (s : State) : State :=
  ⟨s.regs 1, fun k => if k = 11 then if Has s then 1#64 else 0#64 else s.regs k, s.mem⟩

/-- A new node: a zero, the pointer to the next node and the key. -/
def node (m : Memory) (p key : Word) (i : Nat) : BitVec 8 :=
  if i < 8 then 0 else if i < 16 then m (p + 16#64 + BitVec.ofNat 64 (i - 8)) else
    m (key + BitVec.ofNat 64 (i - 16))

/-- The memory with one more node. -/
def link (m : Memory) (p key : Word) (k : Nat) : Memory :=
  storeLE 8 (take m (16 + k) (node m p key)) (p + 16#64) (next m)

open Classical in
/-- `mapassign` adds a key that is not in the set. -/
noncomputable def addKey (s : State) : State :=
  ⟨s.regs 1, fun k => if k = 10 then s.regs 11 else s.regs k,
    if Has s then s.mem else link s.mem (s.regs 11) (s.regs 12) (keySize (s.regs 10))⟩

/-- Both kinds of keys are short. -/
theorem keySize_eq {g : Nat} (type : (t, k, g) ∈ setTypes) : keySize t = k ∧ k ≤ 36 := by
  rcases type with _ | ⟨_, _ | ⟨_, type⟩⟩
  · exact ⟨rfl, by decide⟩
  · exact ⟨rfl, by decide⟩
  · cases type

/-- No set has the type of the map of the block index. -/
theorem setType_ne {g : Nat} (type : (t, k, g) ∈ setTypes) : t ≠ 0x4db9e0#64 := by
  rcases type with _ | ⟨_, _ | ⟨_, type⟩⟩
  · decide
  · decide
  · cases type

/-- No set has the type of the maps with soft fork states. -/
theorem setType_ne_states {g : Nat} (type : (t, k, g) ∈ setTypes) : t ≠ statesType := by
  rcases type with _ | ⟨_, _ | ⟨_, type⟩⟩
  · decide
  · decide
  · cases type

/-- A set in memory has one meaning. -/
theorem has_iff {s : State} (map : sets.holds (s.regs 10) s.mem (s.regs 11) ms K c) :
    Has s ↔ keyAt s.mem (s.regs 12) (keySize (s.regs 10)) ∈ K := by
  refine ⟨fun ⟨ms', K', c', map', mem⟩ => ?_, fun mem => ⟨ms, K, c, map, mem⟩⟩
  obtain ⟨-, l, nodes, -, rfl, -⟩ := map
  obtain ⟨-, l', nodes', -, rfl, -⟩ := map'
  rwa [nodes.unique nodes']

private theorem live_header {S : Given} {r : Nat → Word} {l : List (Word × Nat)} {depth cost : Nat}
    {rs : List (Word × Nat)} {t : Word × Nat}
    (ready : Ready (program serve) S r m rs (t :: l) depth cost)
    (able : ∀ s ∈ l, Able (program serve) S s) {s : Word × Nat} (mem : s ∈ l) {x : Word}
    (hit : Hits s x) : heap.live m x ∧ ¬heap.records x ∧ access.writable x :=
  ⟨(ready.shown s (.tail _ mem) x hit).live, (ready.shown s (.tail _ mem) x hit).user,
    (able s mem x hit).1⟩

/-- The memory with one more node: its bytes, the old bytes and the header. -/
theorem link_bytes {key : Word} (room : 8 * ((16 + k + 7) / 8) ≤ heap.room m)
    (used : ∀ x, Hits (p, 48) x → heap.live m x) :
    (∀ i < 16 + k, link m p key k (Model.next m + BitVec.ofNat 64 i) = node m p key i) ∧
      ∀ x, heap.live m x → ¬heap.records x → ¬Hits (p, 48) x → link m p key k x = m x := by
  have header x (hit : Hits (p + 16#64, 8) x) : Hits (p, 48) x :=
    part_offset (i := 16) (j := 8) (by decide) (by decide) x hit
  constructor
  · intro i lt
    have hit : Hits (Model.next m, 16 + k) (Model.next m + BitVec.ofNat 64 i) := hits_offset lt
    have off : ¬Hits (p + 16#64, 8) (Model.next m + BitVec.ofNat 64 i) := fun other => by
      obtain ⟨_, mem, _⟩ := (take_fresh (serve := fun _ => id) (f := node m p key) room
        (old := []) _ hit).2.2.2 (used _ (header _ other))
      cases mem
    exact (ite_eq_right off).trans (take_byte room lt)
  · intro x live plain off
    refine (ite_eq_right fun other => off (header x other)).trans ?_
    exact (take_grows (sp := x) (rs := []) room).kept x ⟨live, plain, .inr le_rfl⟩ fun _ mem =>
      by cases mem

/-- The simple library meets the contracts for sets. The same addresses also serve
the maps of the block index and of the soft fork states, which have other types. -/
theorem setLibrary (find : ∀ s : State, s.regs 10 ≠ statesType → serve 0x1d390#64 s = findKey s)
    (add : ∀ s : State, s.regs 10 ≠ 0x4db9e0#64 → s.regs 10 ≠ statesType →
      serve 0x1d610#64 s = addKey s) :
    SetLibrary (program serve) sets where
  mono a b le := Nat.mul_le_mul_left 56 le
  bound := by
    rintro t m p ms K c ⟨-, l, -, nodup, rfl, rfl⟩
    rw [List.toFinset_card_of_nodup nodup]
    exact le_rfl
  same := by
    rintro t m m' p ms K c ⟨header, l, nodes, rest⟩ same
    refine ⟨header, l, ?_, rest⟩
    have small : keySize t ≤ 36 := by unfold keySize; split <;> decide
    rw [read_agree fun x hit => same _ header x (part_offset (i := 16) (j := 8) (by decide)
      (by decide) x hit)]
    exact nodes.same small (fun x ⟨s, mem, hit⟩ _ => same s mem x hit) fun _ => id
  empty := by
    intro t k g m p d type apart zero dir _ ctrl _
    have eight : 8 ≤ g := by
      rcases type with _ | ⟨_, _ | ⟨_, type⟩⟩
      · decide
      · decide
      · cases type
    refine ⟨.head _, [], ⟨by rwa [dir], ?_⟩, List.nodup_nil, rfl, rfl⟩
    rw [dir]
    exact ⟨⟨_, .tail _ (.head _), fun x hit => lt_of_lt_of_le hit eight⟩,
      fun x one two => apart x one (lt_of_lt_of_le two eight)⟩
  find S r m k g ms K c type map ready _ := by
    have find := find ⟨0x1d390#64, r, m⟩ (setType_ne_states type)
    refine leads_served find .refl (Grows.refl.returned rfl rfl ?_)
    have := has_iff (s := ⟨0x1d390#64, r, m⟩) map
    dsimp only at this
    rw [(keySize_eq type).1] at this
    simp only [ite_true, this]
  insert S r m k g ms K c type map ready owns _ _ := by
    obtain ⟨size, few⟩ := keySize_eq type
    have add := add ⟨0x1d610#64, r, m⟩ (setType_ne type) (setType_ne_states type)
    have known := has_iff (s := ⟨0x1d610#64, r, m⟩) map
    dsimp only at known
    rw [size] at known
    obtain ⟨header, l, nodes, nodup, rfl, rfl⟩ := map
    rw [size] at nodes
    have card := List.toFinset_card_of_nodup nodup
    have shown : Shown access.readable 1 (r 11, 1) :=
      ⟨Nat.mod_one _, (r 11).isLt, fun _ _ => trivial⟩
    by_cases has : Has ⟨0x1d610#64, r, m⟩
    · refine leads_served add ?_ ?_
      · simp only [addKey, ite_eq_left has]
        exact .refl
      · simp only [addKey, ite_eq_left has]
        refine (Grows.refl.le (Nat.zero_le _)).returned rfl rfl
          ⟨[], 56 * l.length, ?_, le_rfl, by omega, List.forall_mem_nil _, shown⟩
        rw [Finset.insert_eq_self.mpr (known.mp has), List.append_nil]
        exact ⟨header, l, by rwa [size], nodup, rfl, rfl⟩
    have cost : (56 * (l.toFinset.card + 1) - 56 * l.length) = 56 := by omega
    have room : 8 * ((16 + k + 7) / 8) ≤ heap.room m := by
      have : sets.total (l.toFinset.card + 1) - 56 * l.length ≤ heap.room m := ready.room
      change 56 * (l.toFinset.card + 1) - 56 * l.length ≤ _ at this
      omega
    have used x (hit : Hits (r 11, 48) x) := live_header ready owns header hit
    have inner x (hit : Hits (r 11 + 16#64, 8) x) : Hits (r 11, 48) x :=
      part_offset (i := 16) (j := 8) (by decide) (by decide) x hit
    obtain ⟨own, old⟩ := link_bytes (key := r 12) room fun x hit => (used x hit).1
    have writes : Changes [(r 11 + 16#64, 8)] (take m (16 + k) (node m (r 11) (r 12)))
        (link m (r 11) (r 12) k) := changes_store .refl (fun _ => id) (.head _) _
    have able : ∀ s ∈ [(r 11 + 16#64, 8)], ∀ x, Hits s x →
        access.writable x ∧ ¬heap.records x := by
      rintro s (_ | ⟨_, mem⟩) x hit
      · exact ⟨(used x (inner x hit)).2.2, (used x (inner x hit)).2.1⟩
      · cases mem
    have grows : Grows (r 2) ((r 2 + 8#64, 24) :: ms) (56 + 0) m (link m (r 11) (r 12) k) :=
      ((take_grows room).le (by omega)).trans (.writes writes able (by
        rintro s (_ | ⟨_, mem⟩) x hit _ off
        · exact outside_iff.mp off _ (.tail _ header) (inner x hit)
        · cases mem))
    have fresh : Fresh (program serve) m (link m (r 11) (r 12) k) [] (Model.next m, 16 + k) :=
      fun x hit => by
        have := take_fresh (serve := serve) (f := node m (r 11) (r 12)) (old := []) room x hit
        refine ⟨this.1, this.2.1, ?_, this.2.2.2⟩
        change heap.live _ x
        rw [(view_changes writes fun s mem x hit => (able s mem x hit).2).1]
        exact this.2.2.1
    have first : readLE (link m (r 11) (r 12) k) (Model.next m) 8 = 0#64 := by
      have : readLE (link m (r 11) (r 12) k) (Model.next m) 8 = readLE (fun _ => 0) 0 8 :=
        read_copied fun i lt => (own i (by omega)).trans (ite_eq_left lt)
      exact this.trans (by decide)
    have second : readLE (link m (r 11) (r 12) k) (Model.next m + 8#64) 8 =
        readLE m (r 11 + 16#64) 8 := read_copied fun i lt => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, own _ (by omega), node, ite_eq_right (by omega),
        ite_eq_left (by omega), Nat.add_sub_cancel_left]
    have third : keyAt (link m (r 11) (r 12) k) (Model.next m + 16#64) k = keyAt m (r 12) k :=
      List.map_congr_left fun i mem => by
        have := List.mem_range.mp mem
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, own _ (by omega), node, ite_eq_right (by omega),
          ite_eq_right (by omega), Nat.add_sub_cancel_left]
    have missing : keyAt m (r 12) k ∉ l := fun mem => has (known.mpr (List.mem_toFinset.mpr mem))
    refine leads_served add ?_ ?_
    · simp only [addKey, ite_eq_right has, size]
      exact grows.frozen
    · simp only [addKey, ite_eq_right has, size]
      refine (grows.le (by change _ ≤ 56 * _ - _; omega)).returned rfl rfl
        ⟨[(Model.next m, 16 + k)], 56 * (l.length + 1), ?_, by omega, ?_, ?_, shown⟩
      · refine ⟨List.mem_append_left _ header, keyAt m (r 12) k :: l, ?_,
          List.nodup_cons.mpr ⟨missing, nodup⟩, (List.toFinset_cons ..).symm, rfl⟩
        rw [size, link, read_eight]
        refine ⟨first, third, ⟨⟨_, List.mem_append_right _ (.head _), fun _ => id⟩, ?_⟩, ?_⟩
        · intro x hit other
          obtain ⟨_, mem, _⟩ := (fresh x other).2.2.2 (used x hit).1
          cases mem
        · change Nodes (link m (r 11) (r 12) k) _ _ _
            (readLE (link m (r 11) (r 12) k) (Model.next m + 8#64) 8) l
          rw [second]
          refine nodes.same few (fun x ⟨s, mem, hit⟩ off => ?_)
            fun s mem => List.mem_append_left _ mem
          have := live_header ready owns mem hit
          exact old x this.1 this.2.1 off
      · have := grows.room
        change heap.room m ≤ heap.room _ + _
        omega
      · rintro s (_ | ⟨_, mem⟩)
        · exact fresh
        · cases mem

end BtcLean.Impl.ISA.RV64.Chain.Model
