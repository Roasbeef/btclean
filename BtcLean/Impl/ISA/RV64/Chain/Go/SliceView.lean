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

/-- The map slice at `p` has the maps `maps` in the array at `a`. The lock is free. -/
structure SliceAt (P : Permissions) (V : CoinMapView) (m : Memory) (p : Word)
    (ms : List (Word × Nat)) (n : Nat) (a : Word) (maps : List SliceMapData) : Prop where
  /-- The lock is a range of the map slice. -/
  lock : (p, 8) ∈ ms
  /-- It can be read and written. -/
  owned : Owned P.readable P.writable 8 (p, 8)
  /-- The lock is free. -/
  unlocked : readLE m p 4 = 0#64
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
theorem SliceAt.parts (at_ : SliceAt P V m p ms n a maps) : ∀ s ∈ sliceParts p a maps, s ∈ ms := by
  intro s mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact at_.head
  rcases List.mem_cons.mp mem with rfl | mem
  · exact at_.cells
  obtain ⟨x, one, two⟩ := List.mem_flatMap.mp mem
  exact at_.among x one s two

/-- The parts do not meet the lock. -/
theorem SliceAt.parts_clear (at_ : SliceAt P V m p ms n a maps) :
    ∀ s ∈ sliceParts p a maps, Apart (p, 8) s := by
  intro s mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact at_.past
  rcases List.mem_cons.mp mem with rfl | mem
  · exact at_.off
  obtain ⟨x, one, two⟩ := List.mem_flatMap.mp mem
  exact at_.clear x one s two

/-- The map slice stays if its parts keep their bytes and the lock is free. -/
theorem SliceAt.moved (at_ : SliceAt P V m p ms n a maps) (rules : CoinMapRules V)
    (unlocked : readLE m' p 4 = 0#64) (same : ∀ s ∈ sliceParts p a maps, Same s m m') :
    SliceAt P V m' p ms n a maps := by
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
    unlocked := unlocked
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
