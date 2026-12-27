import BtcLean.Impl.ISA.RV64.Chain.Go.CoinMapRules
import BtcLean.Impl.ISA.RV64.Chain.Go.SetView
import BtcLean.Impl.ISA.Symbolic.Regions
import BtcLean.Impl.ISA.Symbolic.Spares

/-!
  # The memory of a map slice

  A `mapSlice` has a lock and a slice of maps of the Go runtime. Its users see one
  map: the value of a key is the value in the first map that has the key.

  Checked claims:
  * `sliceView_rules`: a map slice obeys the rules of a map from outpoints to
    addresses.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.RV64 (Permissions)

/-- One map of a slice: its header, its ranges and its contents. -/
abbrev SliceMapData := Word × List (Word × Nat) × (List (BitVec 8) → Option Word)

/-- The map slice at `p` has the maps `maps` in the array at `a`. -/
structure SliceBody (P : Permissions) (V : CoinMapView) (m : Memory) (p : Word)
    (ms : List (Word × Nat)) (n : Nat) (a : Word) (maps : List SliceMapData) : Prop where
  /-- The lock is a range of the map slice. -/
  lock : (p, 8) ∈ ms
  /-- It can be read and written. -/
  owned : Owned P.readable P.writable 8 (p, 8)
  /-- The slice of maps is a range of the map slice. -/
  head : (p + 8#64, 24) ∈ ms
  /-- It can be read. -/
  seen : Shown P.readable 8 (p + 8#64, 24)
  /-- It does not meet the lock. -/
  past : Apart (p, 8) (p + 8#64, 24)
  /-- The address of the maps. -/
  array : readLE m (p + 8#64) 8 = a
  /-- The number of the maps. -/
  count : readLE m (p + 16#64) 8 = BitVec.ofNat 64 maps.length
  /-- There are few maps. -/
  few : maps.length < 2 ^ 31
  /-- The array is a range of the map slice. -/
  cells : (a, 8 * maps.length) ∈ ms
  /-- It can be read. -/
  shown : Shown P.readable 8 (a, 8 * maps.length)
  /-- It does not meet the lock. -/
  off : Apart (p, 8) (a, 8 * maps.length)
  /-- The addresses of the headers of the maps. -/
  links : ∀ i (h : i < maps.length), readLE m (a + BitVec.ofNat 64 (8 * i)) 8 = maps[i].1
  /-- Each map is one of the runtime. -/
  each : ∀ x ∈ maps, V.holds m x.1 x.2.1 x.2.2 n
  /-- Its ranges are ranges of the map slice. -/
  among : ∀ x ∈ maps, ∀ s ∈ x.2.1, s ∈ ms
  /-- They do not meet the lock. -/
  clear : ∀ x ∈ maps, ∀ s ∈ x.2.1, Apart (p, 8) s
  /-- They do not meet the slice of maps or its array. -/
  beside : ∀ x ∈ maps, ∀ s ∈ x.2.1,
    Apart s (p + 8#64, 24) ∧ Apart s (a, 8 * maps.length)
  /-- The ranges of two maps do not meet. -/
  separate : maps.Pairwise fun x y => ∀ s ∈ x.2.1, ∀ t ∈ y.2.1, Apart s t

/-- The map slice with a free lock. -/
structure SliceAt (P : Permissions) (V : CoinMapView) (m : Memory) (p : Word)
    (ms : List (Word × Nat)) (n : Nat) (a : Word) (maps : List SliceMapData) : Prop extends
    SliceBody P V m p ms n a maps where
  /-- The lock is free. -/
  unlocked : readLE m p 4 = 0#64

/-- The ranges of a map slice without its lock. -/
def sliceParts (p a : Word) (maps : List SliceMapData) : List (Word × Nat) :=
  (p + 8#64, 24) :: (a, 8 * maps.length) :: maps.flatMap fun x => x.2.1

variable {P : Permissions} {V : CoinMapView} {m m' : Memory} {p a : Word}
  {ms : List (Word × Nat)} {n : Nat} {maps : List SliceMapData}

/-- The ranges of a map are parts of the slice. -/
theorem mem_sliceParts {x : SliceMapData} (mem : x ∈ maps) {s : Word × Nat} (own : s ∈ x.2.1) :
    s ∈ sliceParts p a maps :=
  .tail _ (.tail _ (List.mem_flatMap.mpr ⟨x, mem, own⟩))

/-- The parts are ranges of the map slice. -/
theorem SliceBody.parts (at_ : SliceBody P V m p ms n a maps) :
    ∀ s ∈ sliceParts p a maps, s ∈ ms := by
  intro s mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact at_.head
  rcases List.mem_cons.mp mem with rfl | mem
  · exact at_.cells
  obtain ⟨x, one, two⟩ := List.mem_flatMap.mp mem
  exact at_.among x one s two

/-- The parts do not meet the lock. -/
theorem SliceBody.parts_clear (at_ : SliceBody P V m p ms n a maps) :
    ∀ s ∈ sliceParts p a maps, Apart (p, 8) s := by
  intro s mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact at_.past
  rcases List.mem_cons.mp mem with rfl | mem
  · exact at_.off
  obtain ⟨x, one, two⟩ := List.mem_flatMap.mp mem
  exact at_.clear x one s two

/-- The map slice stays if its parts keep their bytes. -/
theorem SliceBody.moved (at_ : SliceBody P V m p ms n a maps) (rules : CoinMapRules V)
    (same : ∀ s ∈ sliceParts p a maps, Same s m m') : SliceBody P V m' p ms n a maps := by
  have head := same _ (.head _)
  have cells := same _ (.tail _ (.head _))
  have few := at_.few
  have header (i : Nat) (le : i + 8 ≤ 24) :
      readLE m' (p + 8#64 + BitVec.ofNat 64 i) 8 = readLE m (p + 8#64 + BitVec.ofNat 64 i) 8 :=
    head.read fun x hit => by
      have hit : (x - (p + 8#64 + BitVec.ofNat 64 i)).toNat < 8 := hit
      change (x - (p + 8#64)).toNat < 24
      bv_omega
  refine { at_ with
    array := ?_
    count := ?_
    links := fun i h => ?_
    each := fun x mem =>
      rules.same (at_.each x mem) fun s own => same s (mem_sliceParts mem own) }
  · have := header 0 (by decide)
    rw [BitVec.add_zero] at this
    exact this.trans at_.array
  · have := header 8 (by decide)
    rw [BitVec.add_assoc] at this
    exact this.trans at_.count
  · refine (cells.read fun x hit => ?_).trans (at_.links i h)
    have hit : (x - (a + BitVec.ofNat 64 (8 * i))).toNat < 8 := hit
    change (x - a).toNat < 8 * maps.length
    bv_omega

/-- The map slice stays if its parts keep their bytes and the lock is free. -/
theorem SliceAt.moved (at_ : SliceAt P V m p ms n a maps) (rules : CoinMapRules V)
    (unlocked : readLE m' p 4 = 0#64) (same : ∀ s ∈ sliceParts p a maps, Same s m m') :
    SliceAt P V m' p ms n a maps :=
  { at_.toSliceBody.moved rules same with unlocked := unlocked }

/-- The ranges of a map slice are its lock and its parts. -/
theorem SliceBody.owns (at_ : SliceBody P V m p ms n a maps) :
    SliceBody P V m p ((p, 8) :: sliceParts p a maps) n a maps :=
  { at_ with
    lock := .head _
    head := .tail _ (.head _)
    cells := .tail _ (.tail _ (.head _))
    among := fun _ mem _ own => .tail _ (mem_sliceParts mem own) }

/-- One address of an array of addresses can be read. -/
theorem shown_word {read : Word → Prop} {i k : Nat} (h : Shown read 8 (a, 8 * k)) (lt : i < k) :
    Shown read 8 (a + BitVec.ofNat 64 (8 * i), 8) := by
  have aligned : a.toNat % 8 = 0 := h.aligned
  have bound : a.toNat + 8 * k ≤ 2 ^ 64 := h.read.1
  have at_ : (a + BitVec.ofNat 64 (8 * i)).toNat = a.toNat + 8 * i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  refine ⟨?_, ?_, fun j lt' => ?_⟩
  · change (a + BitVec.ofNat 64 (8 * i)).toNat % 8 = 0
    omega
  · change (a + BitVec.ofNat 64 (8 * i)).toNat + 8 ≤ 2 ^ 64
    omega
  · change j < 8 at lt'
    change read (a + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h.read.2 (8 * i + j) (show 8 * i + j < 8 * k by omega)

/-- The value of a key in the first map that has it. -/
def sliceValue (maps : List SliceMapData) (key : List (BitVec 8)) : Option Word :=
  maps.findSome? fun x => x.2.2 key

/-- The ranges of a map slice without the map with the number `i`. -/
def sliceRest (p a : Word) (maps : List SliceMapData) (i : Nat) : List (Word × Nat) :=
  (p, 8) :: (p + 8#64, 24) :: (a, 8 * maps.length) ::
    (maps.take i ++ maps.drop (i + 1)).flatMap fun x => x.2.1

/-- The other ranges are ranges of the map slice. -/
theorem sliceRest_parts {i : Nat} :
    ∀ s ∈ sliceRest p a maps i, s ∈ (p, 8) :: sliceParts p a maps := by
  intro s mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact .head _
  rcases List.mem_cons.mp mem with rfl | mem
  · exact .tail _ (.head _)
  rcases List.mem_cons.mp mem with rfl | mem
  · exact .tail _ (.tail _ (.head _))
  obtain ⟨x, one, two⟩ := List.mem_flatMap.mp mem
  refine .tail _ (mem_sliceParts ?_ two)
  rcases List.mem_append.mp one with one | one
  · exact List.mem_of_mem_take one
  · exact List.mem_of_mem_drop one

/-- The ranges behind a change of one map are its new ranges and the others. -/
theorem sliceParts_set {i : Nat} {x : Word} {ks : List (Word × Nat)}
    {f : List (BitVec 8) → Option Word} (lt : i < maps.length) :
    ∀ s ∈ (p, 8) :: sliceParts p a (maps.set i (x, ks, f)), s ∈ ks ++ sliceRest p a maps i := by
  intro s mem
  refine List.mem_append.mpr ?_
  rcases List.mem_cons.mp mem with rfl | mem
  · exact .inr (.head _)
  rcases List.mem_cons.mp mem with rfl | mem
  · exact .inr (.tail _ (.head _))
  rcases List.mem_cons.mp mem with rfl | mem
  · rw [List.length_set]
    exact .inr (.tail _ (.tail _ (.head _)))
  obtain ⟨y, one, two⟩ := List.mem_flatMap.mp mem
  rw [List.set_eq_take_append_cons_drop, ite_eq_left lt] at one
  have there (y : SliceMapData) (one : y ∈ maps.take i ++ maps.drop (i + 1))
      (two : s ∈ y.2.1) : s ∈ sliceRest p a maps i :=
    .tail _ (.tail _ (.tail _ (List.mem_flatMap.mpr ⟨y, one, two⟩)))
  rcases List.mem_append.mp one with one | one
  · exact .inr (there y (List.mem_append_left _ one) two)
  rcases List.mem_cons.mp one with rfl | one
  · exact .inl two
  · exact .inr (there y (List.mem_append_right _ one) two)

private theorem split_at {i : Nat} (lt : i < maps.length) :
    maps = maps.take i ++ maps[i] :: maps.drop (i + 1) := by
  rw [← List.drop_eq_getElem_cons lt, List.take_append_drop]

/-- The ranges of one map meet no other range of the map slice. -/
theorem SliceBody.alone (at_ : SliceBody P V m p ms n a maps) {i : Nat} (lt : i < maps.length) :
    ∀ s ∈ maps[i].2.1, Away s (sliceRest p a maps i) := by
  intro s own t mem
  have here : maps[i] ∈ maps := List.getElem_mem lt
  rcases List.mem_cons.mp mem with rfl | mem
  · exact (at_.clear _ here s own).symm
  rcases List.mem_cons.mp mem with rfl | mem
  · exact (at_.beside _ here s own).1
  rcases List.mem_cons.mp mem with rfl | mem
  · exact (at_.beside _ here s own).2
  obtain ⟨x, one, two⟩ := List.mem_flatMap.mp mem
  have separate := at_.separate
  rw [split_at lt, List.pairwise_append, List.pairwise_cons] at separate
  obtain ⟨-, ⟨after, -⟩, before⟩ := separate
  rcases List.mem_append.mp one with one | one
  · exact (before x one _ List.mem_cons_self t two s own).symm
  · exact after x one s own t two

/-- One map of the slice may change in new or old storage of its own. -/
theorem SliceBody.replace
    (at_ : SliceBody P V m p ((p, 8) :: sliceParts p a maps) n a maps) (rules : CoinMapRules V)
    {i : Nat} (lt : i < maps.length) {ks : List (Word × Nat)}
    {f : List (BitVec 8) → Option Word} (holds : V.holds m' maps[i].1 ks f n)
    (same : ∀ s ∈ sliceRest p a maps i, Same s m m')
    (away : ∀ s ∈ ks, Away s (sliceRest p a maps i)) :
    SliceBody P V m' p ((p, 8) :: sliceParts p a (maps.set i (maps[i].1, ks, f))) n a
      (maps.set i (maps[i].1, ks, f)) := by
  have len : (maps.set i (maps[i].1, ks, f)).length = maps.length := List.length_set
  have head := same (p + 8#64, 24) (.tail _ (.head _))
  have cells := same (a, 8 * maps.length) (.tail _ (.tail _ (.head _)))
  have few := at_.few
  have header (j : Nat) (le : j + 8 ≤ 24) :
      readLE m' (p + 8#64 + BitVec.ofNat 64 j) 8 = readLE m (p + 8#64 + BitVec.ofNat 64 j) 8 :=
    head.read fun x hit => by
      have hit : (x - (p + 8#64 + BitVec.ofNat 64 j)).toNat < 8 := hit
      change (x - (p + 8#64)).toNat < 24
      bv_omega
  have split : maps.set i (maps[i].1, ks, f) =
      maps.take i ++ (maps[i].1, ks, f) :: maps.drop (i + 1) :=
    List.set_eq_take_append_cons_drop.trans (ite_eq_left lt)
  have rest (x : SliceMapData) (mem : x ∈ maps.take i ++ maps.drop (i + 1)) :
      x ∈ maps ∧ ∀ s ∈ x.2.1, s ∈ sliceRest p a maps i := by
    refine ⟨?_, fun s own => .tail _ (.tail _ (.tail _ (List.mem_flatMap.mpr ⟨x, mem, own⟩)))⟩
    rcases List.mem_append.mp mem with mem | mem
    · exact List.mem_of_mem_take mem
    · exact List.mem_of_mem_drop mem
  have either (x : SliceMapData) (mem : x ∈ maps.set i (maps[i].1, ks, f)) :
      x = (maps[i].1, ks, f) ∨ x ∈ maps.take i ++ maps.drop (i + 1) := by
    rw [split] at mem
    rcases List.mem_append.mp mem with mem | mem
    · exact .inr (List.mem_append_left _ mem)
    rcases List.mem_cons.mp mem with rfl | mem
    · exact .inl rfl
    · exact .inr (List.mem_append_right _ mem)
  refine
    { lock := .head _
      owned := at_.owned
      head := .tail _ (.head _)
      seen := at_.seen
      past := at_.past
      array := ?_
      count := ?_
      few := by rw [len]; exact few
      cells := .tail _ (.tail _ (.head _))
      shown := by rw [len]; exact at_.shown
      off := by rw [len]; exact at_.off
      links := fun j h => ?_
      each := fun x mem => ?_
      among := fun x mem s own => .tail _ (mem_sliceParts mem own)
      clear := fun x mem s own => ?_
      beside := fun x mem s own => ?_
      separate := ?_ }
  · have := header 0 (by decide)
    rw [BitVec.add_zero] at this
    exact this.trans at_.array
  · rw [len]
    have := header 8 (by decide)
    rw [BitVec.add_assoc] at this
    exact this.trans at_.count
  · have h' : j < maps.length := len ▸ h
    have first : (maps.set i (maps[i].1, ks, f))[j].1 = maps[j].1 := by
      rw [List.getElem_set]
      split
      next eq => subst eq; rfl
      next => rfl
    rw [first]
    refine (cells.read fun x hit => ?_).trans (at_.links j h')
    have hit : (x - (a + BitVec.ofNat 64 (8 * j))).toNat < 8 := hit
    change (x - a).toNat < 8 * maps.length
    bv_omega
  · rcases either x mem with rfl | mem
    · exact holds
    · obtain ⟨old, among⟩ := rest x mem
      exact rules.same (at_.each x old) fun s own => same s (among s own)
  · rcases either x mem with rfl | mem
    · exact (away s own _ (.head _)).symm
    · exact at_.clear x (rest x mem).1 s own
  · rw [len]
    rcases either x mem with rfl | mem
    · exact ⟨away s own _ (.tail _ (.head _)), away s own _ (.tail _ (.tail _ (.head _)))⟩
    · exact at_.beside x (rest x mem).1 s own
  · have separate := at_.separate
    rw [split_at lt, List.pairwise_append, List.pairwise_cons] at separate
    obtain ⟨before, ⟨-, after⟩, across⟩ := separate
    rw [split, List.pairwise_append, List.pairwise_cons]
    have apart (y : SliceMapData) (mem : y ∈ maps.take i ++ maps.drop (i + 1)) :
        ∀ s ∈ ks, ∀ t ∈ y.2.1, Apart s t := fun s own t two =>
      away s own t ((rest y mem).2 t two)
    refine ⟨before, ⟨fun y mem => apart y (List.mem_append_right _ mem), after⟩,
      fun x one y two => ?_⟩
    rcases List.mem_cons.mp two with rfl | two
    · exact fun s own t mem =>
        (apart x (List.mem_append_left _ one) t mem s own).symm
    · exact across x one y (.tail _ two)

/-- The values after a key was removed from each map. -/
theorem sliceValue_removed {key : List (BitVec 8)} :
    ∀ (maps cur : List SliceMapData), cur.length = maps.length →
      (∀ i (h : i < cur.length) (h' : i < maps.length),
        cur[i].2.2 = Function.update maps[i].2.2 key none) →
      sliceValue cur = Function.update (sliceValue maps) key none := by
  intro maps
  induction maps with
  | nil =>
    intro cur len _
    obtain rfl := List.length_eq_zero_iff.mp len
    funext k
    simp [sliceValue, Function.update_apply]
  | cons x maps ih =>
    intro cur len each
    obtain ⟨y, cur, rfl⟩ := List.exists_cons_of_length_eq_add_one len
    have first : y.2.2 = Function.update x.2.2 key none :=
      each 0 (by simp) (by simp)
    have rest := ih cur (by simpa using len) fun i h h' =>
      each (i + 1) (by simpa using h) (by simpa using h')
    funext k
    have rest := congrFun rest k
    simp only [sliceValue, Function.update_apply] at rest ⊢
    rw [List.findSome?_cons, List.findSome?_cons, first, rest, Function.update_apply]
    by_cases eq : k = key
    · simp [eq]
    · simp only [ite_eq_right eq]

/-- The value is the one of the first map that has the key. -/
theorem sliceValue_at {key : List (BitVec 8)} {i : Nat} {v : Word} (lt : i < maps.length)
    (absent : ∀ x ∈ maps.take i, x.2.2 key = none) (found : maps[i].2.2 key = some v) :
    sliceValue maps key = some v := by
  have split : maps = maps.take i ++ maps[i] :: maps.drop (i + 1) := by
    rw [← List.drop_eq_getElem_cons lt, List.take_append_drop]
  conv_lhs => rw [sliceValue, split]
  rw [List.findSome?_append, List.findSome?_eq_none_iff.mpr absent, Option.none_or,
    List.findSome?_cons, found]

/-- A map slice as one map. -/
def sliceView (P : Permissions) (V : CoinMapView) : CoinMapView where
  holds m p ms f n := ∃ a maps, SliceAt P V m p ms n a maps ∧ f = sliceValue maps
  total := V.total

/-- A map slice obeys the rules of the maps. -/
theorem sliceView_rules (P : Permissions) {V : CoinMapView} (rules : CoinMapRules V) :
    CoinMapRules (sliceView P V) where
  mono := rules.mono
  more := by
    rintro m p ms f n n' ⟨a, maps, at_, rfl⟩ le
    exact ⟨a, maps, { at_ with each := fun x mem => rules.more (at_.each x mem) le }, rfl⟩
  same := by
    rintro m m' p ms f n ⟨a, maps, at_, rfl⟩ same
    refine ⟨a, maps, at_.moved rules ?_ fun s mem => same s (at_.parts s mem), rfl⟩
    have word : readLE m' p 4 = readLE m p 4 := (same _ at_.lock).read fun x hit => by
      have hit : (x - p).toNat < 4 := hit
      change (x - p).toNat < 8
      omega
    exact word.trans at_.unlocked

end BtcLean.Impl.ISA.RV64.Go
