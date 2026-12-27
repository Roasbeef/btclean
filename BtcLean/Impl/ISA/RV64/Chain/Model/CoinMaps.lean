import BtcLean.Impl.ISA.BlockImages.BtcdCacheRV64
import BtcLean.Impl.ISA.RV64.Chain.Go.CoinMap
import BtcLean.Impl.ISA.RV64.Chain.Go.CoinMapDelete
import BtcLean.Impl.ISA.RV64.Chain.Go.MapSlice
import BtcLean.Impl.ISA.RV64.Chain.Go.PlaceMap
import BtcLean.Impl.ISA.RV64.Chain.Model.Assoc
import BtcLean.Impl.ISA.RV64.Chain.Model.IndexMaps

/-!
  # The maps of btcd's coins in the simple program

  The maps from outpoints to coins, the maps from ids to positions and the map
  slice of the coin cache are lists with keys of 36 or 32 bytes. The runtime
  returns the address of a value. For a missing key the simple program writes a
  zero into the arguments of the call and returns that address.

  Checked claims:
  * `coinMapLibrary`: the simple program meets all contracts for the maps from
    outpoints to coins.
  * `placeLibrary`: it meets all contracts for the maps from ids to positions.
  * `mapSliceLibrary`: it meets all contracts for the map slice.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Go Wide

/-- The maps from outpoints to coins of the simple library. -/
def coinMaps : CoinMapView where
  holds := assoc 36
  total _ := 64

/-- The maps from ids to positions of the simple library. -/
def placeMaps : PlaceView where
  holds := assoc 32
  total _ := 64

/-- The map slice of the simple library. -/
def sliceMap : CoinMapView where
  holds := assoc 36
  total _ := 64

/-- `mapaccess1` and `mapaccess2` for keys of `k` bytes: the address of the value of the key
at X12 in the map at X11, and in X11 whether the map has the key. -/
noncomputable def access_ (k : Nat) (s : State) : State :=
  match lookup k s.mem (s.regs 11) (keyAt s.mem (s.regs 12) k) with
  | some x => ⟨s.regs 1, fun j => if j = 10 then x else if j = 11 then 1#64 else s.regs j, s.mem⟩
  | none => ⟨s.regs 1,
      fun j => if j = 10 then s.regs 2 + 8#64 else if j = 11 then 0#64 else s.regs j,
      storeLE 8 s.mem (s.regs 2 + 8#64) 0#64⟩

/-- `mapassign` for keys of `k` bytes: a new node, whose value the caller writes. -/
def assignKey (k : Nat) (s : State) : State :=
  ⟨s.regs 1, fun j => if j = 10 then next s.mem else s.regs j,
    pushNode s.mem (s.regs 11) (s.regs 12) 0#64 k⟩

/-- `(*mapSlice).get`: the pointer of the outpoint on the stack. -/
noncomputable def sliceGet (s : State) : State :=
  let v := lookup 36 s.mem (s.regs 10) (keyAt s.mem (s.regs 2 + 8#64) 36)
  ⟨s.regs 1, fun j => if j = 10 then (v.map fun x => readLE s.mem x 8).getD 0#64
    else if j = 11 then (if v.isSome then 1#64 else 0#64) else s.regs j, s.mem⟩

/-- `(*mapSlice).put`: a new node with the pointer at X11. -/
def slicePut (s : State) : State :=
  ⟨s.regs 1, s.regs, pushNode s.mem (s.regs 10) (s.regs 2 + 8#64) (s.regs 11) 36⟩

/-- The memory with a mark on every node of the list that has the key. -/
def strike (m : Memory) (k : Nat) (key : List (BitVec 8)) : List Word → Memory
  | [] => m
  | x :: l =>
    if keyAt m (x + 24#64) k = key then storeLE 8 (strike m k key l) (x + 16#64) 1#64
    else strike m k key l

/-- `(*mapSlice).delete`: a mark on every node of the outpoint on the stack. -/
noncomputable def sliceDelete (s : State) : State :=
  ⟨s.regs 1, s.regs,
    strike s.mem 36 (keyAt s.mem (s.regs 2 + 8#64) 36) (nodesOf s.mem (s.regs 10))⟩

variable {serve : Word → State → State} {S : Given} {m : Memory} {r : Nat → Word}
  {k n depth cost : Nat} {ms rs : List (Word × Nat)} {p x y : Word} {l : List Word}
  {key key' : List (BitVec 8)} {f : List (BitVec 8) → Option Word} {sp : Word}

/-- The ranges of a map are in use, and the program may write them. -/
theorem map_used (ready : Ready (program serve) S r m rs ms depth cost)
    (able : ∀ s ∈ ms, Able (program serve) S s) :
    ∀ s ∈ ms, ∀ x, Hits s x → heap.live m x ∧ ¬heap.records x ∧ access.writable x :=
  fun s mem x hit => ⟨(ready.shown s mem x hit).live, (ready.shown s mem x hit).user,
    (able s mem x hit).1⟩

private theorem shown_word {n : Nat} (h : Shown access.readable 8 (x, n)) (le : 8 ≤ n) :
    Shown access.readable 8 (x, 8) := by
  have fits : x.toNat + n ≤ 2 ^ 64 := h.read.1
  exact ⟨h.aligned, show x.toNat + 8 ≤ 2 ^ 64 by omega,
    fun i lt => h.read.2 i (show i < n by omega)⟩

/-- A call of `mapaccess` returns the address of the value of the key. -/
theorem access_leads {pc : Word} (at_ : serve pc ⟨pc, r, m⟩ = access_ k ⟨pc, r, m⟩)
    (small : k ≤ 36) (map : assoc k m (r 11) ms f n)
    (aligned : (r 2).toNat % 8 = 0) (fits : (r 2).toNat + 32 ≤ 2 ^ 64)
    (able : Able (program serve) S (r 2 + 8#64, 24))
    {result : (Nat → Word) → Memory → Prop}
    (ok : ∀ q heap', Shown access.readable 8 (q 10, 8) →
      readLE heap' (q 10) 8 = (f (keyAt m (r 12) k)).getD 0#64 →
      q 11 = (if (f (keyAt m (r 12) k)).isSome then 1#64 else 0#64) → q 2 = r 2 →
      q 27 = r 27 → result q heap') :
    Leads (program serve).p (program serve).lib ⟨pc, r, m⟩
      (Returned (program serve) ⟨pc, r, m⟩ [(r 2 + 8#64, 24)] 0 result) := by
  obtain ⟨value, node⟩ := lookup_spec (key := keyAt m (r 12) k) map
  cases found : lookup k m (r 11) (keyAt m (r 12) k) with
  | some x =>
    have out : access_ k ⟨pc, r, m⟩ =
        ⟨r 1, fun j => if j = 10 then x else if j = 11 then 1#64 else r j, m⟩ := by
      simp only [access_, found]
    rw [found, Option.map_some] at value
    refine leads_served (at_.trans out) .refl ?_
    refine (Grows.refl (sp := r 2)).returned rfl rfl (ok _ _ ?_ ?_ ?_ rfl rfl)
    · exact shown_word (node x found).shown (by omega)
    · rw [← value]; rfl
    · rw [← value]; rfl
  | none =>
    have out : access_ k ⟨pc, r, m⟩ =
        ⟨r 1, fun j => if j = 10 then r 2 + 8#64 else if j = 11 then 0#64 else r j,
          storeLE 8 m (r 2 + 8#64) 0#64⟩ := by
      simp only [access_, found]
    rw [found, Option.map_none] at value
    have writes : Changes [(r 2 + 8#64, 24)] m (storeLE 8 m (r 2 + 8#64) 0#64) :=
      changes_store .refl (first_part (by decide)) (.head _) _
    have grows : Grows (r 2) [(r 2 + 8#64, 24)] 0 m (storeLE 8 m (r 2 + 8#64) 0#64) :=
      .stores writes (fun s mem => by
        obtain rfl := List.mem_singleton.mp mem
        exact able) fun _ mem => mem
    refine leads_served (at_.trans out) grows.frozen ?_
    have at8 : (r 2 + 8#64).toNat = (r 2).toNat + 8 := by
      rw [BitVec.toNat_add]
      exact Nat.mod_eq_of_lt (show (r 2).toNat + 8 < 2 ^ 64 by omega)
    refine grows.returned rfl rfl (ok _ _ ?_ ?_ ?_ rfl rfl)
    · change Shown access.readable 8 (r 2 + 8#64, 8)
      exact ⟨show (r 2 + 8#64).toNat % 8 = 0 by omega,
        show (r 2 + 8#64).toNat + 8 ≤ 2 ^ 64 by omega, fun _ _ => trivial⟩
    · rw [← value]; exact read_eight _ _ _
    · rw [← value]; rfl

/-- A call of `mapassign` adds a node. -/
theorem assign_leads {pc : Word} (at_ : serve pc ⟨pc, r, m⟩ = assignKey k ⟨pc, r, m⟩)
    (small : k ≤ 36) (map : assoc k m (r 11) ms f n)
    (ready : Ready (program serve) S r m [(r 2 + 8#64, 24)] ((r 12, k) :: ms) depth 64)
    (able : ∀ s ∈ ms, Able (program serve) S s) :
    Leads (program serve).p (program serve).lib ⟨pc, r, m⟩
      (Returned (program serve) ⟨pc, r, m⟩ ((r 2 + 8#64, 24) :: ms) 64 fun q heap' =>
        ∃ rest, (∀ s ∈ (q 10, 8) :: rest, Fresh (program serve) m heap' ms s) ∧
          Away (q 10, 8) rest ∧ Owned access.readable access.writable 8 (q 10, 8) ∧
          ∀ (last : Memory) (w : Word), (∀ s ∈ rest, Same s heap' last) →
            readLE last (q 10) 8 = w →
            assoc k last (r 11) ((q 10, 8) :: rest)
              (Function.update f (keyAt m (r 12) k) (some w)) (n + 1)) := by
  have used : ∀ s ∈ ms, ∀ x, Hits s x → heap.live m x ∧ ¬heap.records x ∧ access.writable x :=
    fun s mem x hit => ⟨(ready.shown s (.tail _ mem) x hit).live,
      (ready.shown s (.tail _ mem) x hit).user, (able s mem x hit).1⟩
  have room : 64 ≤ heap.room m := ready.room
  obtain ⟨⟨t, mem, part⟩, -⟩ := id map
  have header : Header m (r 11) := fun x hit => used t mem x (part x hit)
  have grows : Grows (r 2) ((r 2 + 8#64, 24) :: ms) 64 m (pushNode m (r 11) (r 12) 0#64 k) :=
    pushNode_grows small room header ⟨t, .tail _ mem, part⟩
  have fresh old : Fresh (program serve) m (pushNode m (r 11) (r 12) 0#64 k) old (next m, 24 + k) :=
    pushNode_fresh small room header
  have owned := take_owned (n := 24 + k) 8 rfl (node_room small room)
  have value_part : Part (next m, 8) (next m, 24 + k) := first_part (by omega)
  have rest_part : Part (next m + 8#64, 16 + k) (next m, 24 + k) :=
    part_at (i := 8) (by omega) (by omega)
  refine leads_served at_ grows.frozen (grows.returned (ite_eq_right (by decide))
    (ite_eq_right (by decide)) ?_)
  change ∃ rest, (∀ s ∈ (next m, 8) :: rest,
      Fresh (program serve) m (pushNode m (r 11) (r 12) 0#64 k) ms s) ∧ _
  refine ⟨(next m + 8#64, 16 + k) :: ms, ?_, ?_, ?_, fun last w same value => ?_⟩
  · refine List.forall_mem_cons.mpr ⟨fun x hit => fresh ms x (value_part x hit),
      List.forall_mem_cons.mpr ⟨fun x hit => fresh ms x (rest_part x hit), fun s mem x hit => ?_⟩⟩
    obtain ⟨live, plain, write⟩ := used s mem x hit
    exact ⟨write, plain, grows.live x live, fun _ => ⟨s, mem, hit⟩⟩
  · refine away_cons (fun x one two => ?_) fun s mem => ?_
    · have one : (x - next m).toNat < 8 := one
      have two : (x - (next m + 8#64)).toNat < 16 + k := two
      bv_omega
    · exact fun x one two => pushNode_apart small room (fun y hit => (used s mem y hit).1) x two
        (value_part x one)
  · change Owned access.readable access.writable 8 (next m, 8)
    have fits : (next m).toNat + (24 + k) ≤ 2 ^ 64 := owned.read.1
    exact ⟨⟨owned.aligned, show (next m).toNat + 8 ≤ 2 ^ 64 by omega,
        fun i lt => owned.read.2 i (show i < 24 + k by omega)⟩,
      show (next m).toNat + 8 ≤ 2 ^ 64 by omega,
      fun i lt => owned.write.2 i (show i < 24 + k by omega)⟩
  · exact assoc_push small map used room (fun s mem => same s (.tail _ mem))
      (same _ (.head _)) value

/-- The simple program meets the contracts for the maps from outpoints to coins. -/
theorem coinMapLibrary
    (find : ∀ s : State, s.regs 10 = coinMapType → serve 0x1d118#64 s = access_ 36 s)
    (has : ∀ s : State, s.regs 10 = coinMapType → serve 0x1d390#64 s = access_ 36 s)
    (add : ∀ s : State, s.regs 10 = coinMapType → serve 0x1d610#64 s = assignKey 36 s)
    (small : serve 0x7a688#64 = smallMap) : CoinMapLibrary (program serve) coinMaps where
  mono _ _ _ := le_rfl
  more := assoc_more
  same := assoc_same le_rfl
  find S r m ms f n type map ready _ := by
    have aligned : (r 2).toNat % 8 = 0 := ready.stack.aligned
    have high : (r 2).toNat ≤ 0x30000000 := ready.stack.high
    exact access_leads (find ⟨0x1d118#64, r, m⟩ type) le_rfl map aligned (by omega)
      (ready.able _ (.head _)) fun _ _ shown value _ _ _ => ⟨shown, value⟩
  has S r m ms f n type map ready _ := by
    have aligned : (r 2).toNat % 8 = 0 := ready.stack.aligned
    have high : (r 2).toNat ≤ 0x30000000 := ready.stack.high
    exact access_leads (has ⟨0x1d390#64, r, m⟩ type) le_rfl map aligned (by omega)
      (ready.able _ (.head _)) fun _ _ shown value found _ _ => ⟨shown, value, found⟩
  assign S r m ms f n type map ready able _ _ :=
    assign_leads (add ⟨0x1d610#64, r, m⟩ type) le_rfl map ready able
  small S r m ready := by
    have room : 8 * ((8 + 7) / 8) ≤ heap.room m := by
      have : 0x10000 ≤ heap.room m := ready.room
      omega
    generalize out_ : take m 8 (fun _ => 0) = out
    have zero : readLE out (next m) 8 = 0#64 := by
      have : readLE out (next m) 8 = readLE (fun _ => 0) 0 8 :=
        read_copied fun i lt => out_ ▸ take_byte room lt
      exact this.trans (by decide)
    have grows : Grows (r 2) [] 0x10000 m out := out_ ▸ (take_grows room).le (by decide)
    refine leads_serve small (by rw [smallMap]; dsimp only; rw [out_]; exact grows.frozen) ?_
    rw [smallMap]
    dsimp only
    rw [out_]
    exact grows.returned rfl rfl ⟨[(next m, 8)],
      List.forall_mem_singleton.mpr (out_ ▸ take_fresh room),
      assoc_empty ⟨_, .head _, fun _ => id⟩ zero⟩

/-- The simple program meets the contracts for the maps from ids to positions. -/
theorem placeLibrary
    (has : ∀ s : State, s.regs 10 = placeMapType → serve 0x1d390#64 s = access_ 32 s)
    (add : ∀ s : State, s.regs 10 = placeMapType → serve 0x1d610#64 s = assignKey 32 s) :
    PlaceLibrary (program serve) placeMaps where
  mono _ _ _ := le_rfl
  same := assoc_same (by decide)
  empty _ zero _ _ _ _ := assoc_empty ⟨_, .head _, first_part (by decide)⟩ zero
  has S r m ms f n type map ready _ := by
    have aligned : (r 2).toNat % 8 = 0 := ready.stack.aligned
    have high : (r 2).toNat ≤ 0x30000000 := ready.stack.high
    exact access_leads (has ⟨0x1d390#64, r, m⟩ type) (by decide) map aligned (by omega)
      (ready.able _ (.head _)) fun _ _ shown value found _ _ => ⟨shown, value, found⟩
  assign S r m ms f n type map ready able _ _ :=
    assign_leads (add ⟨0x1d610#64, r, m⟩ type) (by decide) map ready able

/-- A mark changes only the marks of the nodes. -/
theorem strike_changes : Changes (l.map fun x => (x + 16#64, 8)) m (strike m k key l) := by
  induction l with
  | nil => exact .refl
  | cons x l ih =>
    have more : Changes ((x :: l).map fun x => (x + 16#64, 8)) m (strike m k key l) :=
      ih.mono fun _ mem => .tail _ mem
    rw [strike]
    split
    · exact changes_store more (fun _ => id) (.head _) _
    · exact more

/-- A range that meets no mark stays the same. -/
theorem strike_same {s : Word × Nat} (off : ∀ x ∈ l, Apart s (x + 16#64, 8)) :
    Same s m (strike m k key l) := fun y hit =>
  strike_changes y (outside_iff.mpr fun q mem other => by
    obtain ⟨x, own, rfl⟩ := List.mem_map.mp mem
    exact off x own y hit other)

/-- After the marks, the key has no value and all other keys keep theirs. -/
theorem strike_values (small : k ≤ 36)
    (apart : l.Pairwise (fun x y => Apart (x, 24 + k) (y, 24 + k))) :
    (∀ x ∈ l, readLE (strike m k key l) x 8 = readLE m x 8 ∧
      readLE (strike m k key l) (x + 8#64) 8 = readLE m (x + 8#64) 8 ∧
      keyAt (strike m k key l) (x + 24#64) k = keyAt m (x + 24#64) k) ∧
    (∀ x ∈ l, readLE (strike m k key l) (x + 16#64) 8 =
      if keyAt m (x + 24#64) k = key then 1#64 else readLE m (x + 16#64) 8) := by
  have other {x z : Word} (far : Apart (x, 24 + k) (z, 24 + k)) (i j : Nat)
      (le : i + j ≤ 24 + k) :
      Apart (x + BitVec.ofNat 64 i, j) (z + 16#64, 8) := fun y one two =>
    far y (part_at (a := x) le (by omega) y one)
      (part_at (a := z) (i := 16) (j := 8) (n := 24 + k) (by omega) (by omega) y two)
  have own (x : Word) (i j : Nat) (off : i + j ≤ 16 ∨ 24 ≤ i) (le : i + j ≤ 24 + k) :
      Apart (x + BitVec.ofNat 64 i, j) (x + 16#64, 8) := fun y one two => by
    have one : (y - (x + BitVec.ofNat 64 i)).toNat < j := one
    have two : (y - (x + 16#64)).toNat < 8 := two
    bv_omega
  have : Std.Symm fun x y : Word => Apart (x, 24 + k) (y, 24 + k) :=
    ⟨fun _ _ h y one two => h y two one⟩
  have keeps (i j : Nat) (off : i + j ≤ 16 ∨ 24 ≤ i) (le : i + j ≤ 24 + k) (x : Word)
      (mem : x ∈ l) : Same (x + BitVec.ofNat 64 i, j) m (strike m k key l) := by
    refine strike_same fun z at_ => ?_
    by_cases eq : x = z
    · exact eq ▸ own x i j off le
    · exact other (apart.forall mem at_ eq) i j le
  refine ⟨fun x mem => ⟨?_, ?_, ?_⟩, fun x mem => ?_⟩
  · have := (keeps 0 8 (.inl (by decide)) (by omega) x mem).read fun _ => id
    rwa [BitVec.add_zero] at this
  · exact (keeps 8 8 (.inl (by decide)) (by omega) x mem).read fun _ => id
  · refine List.map_congr_left fun i own => ?_
    exact keeps 24 k (.inr le_rfl) le_rfl x mem _ (hits_offset (List.mem_range.mp own))
  · clear keeps
    induction l with
    | nil => cases mem
    | cons z l ih =>
      obtain ⟨first, rest⟩ := List.pairwise_cons.mp apart
      rw [strike]
      by_cases eq : x = z
      · subst eq
        split
        · exact read_eight _ _ _
        · exact (strike_same fun w at_ => other (first w at_) 16 8 (by omega)).read fun _ => id
      · have mem : x ∈ l := (List.mem_cons.mp mem).resolve_left eq
        have far : Apart (x + 16#64, 8) (z + 16#64, 8) :=
          other (first x mem).symm 16 8 (by omega)
        split
        · rw [← ih rest mem]
          have writes : Changes [(z + 16#64, 8)] (strike m k key l)
              (storeLE 8 (strike m k key l) (z + 16#64) 1#64) :=
            changes_store .refl (fun _ => id) (.head _) _
          exact read_agree fun y hit => writes y (outside_iff.mpr fun q among bad => by
            obtain rfl := List.mem_singleton.mp among
            exact far y hit bad)
        · exact ih rest mem

/-- The marks remove the key from a map. -/
theorem assoc_strike (h : assoc 36 m p ms f n) (chain : Chained m (fun _ => True)
    (readLE m p 8) l) :
    assoc 36 (strike m 36 key l) p ms (Function.update f key none) n ∧
      ∀ x ∈ l, Node ms p 36 x := by
  obtain ⟨⟨s, mem, part⟩, l', nodes, apart, few, rfl⟩ := h
  obtain rfl := chain.unique nodes
  obtain ⟨words, marks⟩ := strike_values (m := m) (key := key) le_rfl apart
  have header : Same (p, 8) m (strike m 36 key l) := by
    refine strike_same fun x own y one two => ?_
    exact (nodes.all x own).off y one
      (part_at (a := x) (i := 16) (j := 8) (n := 24 + 36) (by decide) (by decide) y two)
  refine ⟨⟨⟨s, mem, part⟩, l, ?_, apart, few, funext fun key' => ?_⟩, nodes.all⟩
  · rw [header.read fun _ => id]
    exact nodes.same fun x own one => ⟨one, (words x own).2.1⟩
  · rw [Function.update_apply]
    have values (l' : List Word) (sub : ∀ x ∈ l', x ∈ l) :
        valueAt (strike m 36 key l) 36 l' key' =
          if key' = key then none else valueAt m 36 l' key' := by
      induction l' with
      | nil => exact (ite_self _).symm
      | cons x l' ih =>
        obtain ⟨own, all⟩ := List.forall_mem_cons.mp sub
        have rest := ih all
        unfold valueAt at rest ⊢
        simp only [nodeAt, marks x own, (words x own).2.2]
        by_cases eq : keyAt m (x + 24#64) 36 = key
        · by_cases same : key' = key
          · rw [ite_eq_left same, ite_eq_left eq,
              ite_eq_right fun h => absurd h.1 (by decide)]
            rwa [ite_eq_left same] at rest
          · have differ : keyAt m (x + 24#64) 36 ≠ key' := fun h => same (h.symm.trans eq)
            rw [ite_eq_right same, ite_eq_right fun h => differ h.2,
              ite_eq_right fun h => differ h.2]
            rwa [ite_eq_right same] at rest
        · rw [ite_eq_right eq]
          split
          case isTrue found =>
            have same : key' ≠ key := fun h => eq (found.2.trans h)
            rw [ite_eq_right same, Option.map_some, Option.map_some, (words x own).1]
          case isFalse => exact rest
    exact (values l fun _ h => h).symm

/-- `mapdelete` for the maps of coins: it marks the nodes of the key at X12. -/
noncomputable def mapDelete (s : State) : State :=
  ⟨s.regs 1, s.regs,
    strike s.mem 36 (keyAt s.mem (s.regs 12) 36) (nodesOf s.mem (s.regs 11))⟩

/-- The simple program meets the contract for `mapdelete`. -/
theorem coinMapDelete (delete : serve 0x7a708#64 = mapDelete) :
    CoinMapDelete (program serve) coinMaps where
  delete S r m ms f n _ map able ready _ := by
    have used : ∀ s ∈ ms, ∀ x, Hits s x →
        heap.live m x ∧ ¬heap.records x ∧ access.writable x := fun s mem x hit =>
      ⟨(ready.shown s (.tail _ mem) x hit).live, (ready.shown s (.tail _ mem) x hit).user,
        (able s mem x hit).1⟩
    obtain ⟨-, l, nodes, -⟩ := id map
    have chain : Chained m (fun _ => True) (readLE m (r 11) 8) l :=
      nodes.same fun _ _ _ => ⟨trivial, rfl⟩
    have same : nodesOf m (r 11) = l := by
      have any : ∃ l, Chained m (fun _ => True) (readLE m (r 11) 8) l := ⟨l, chain⟩
      rw [nodesOf, dite_eq_left any]
      exact any.choose_spec.unique chain
    obtain ⟨after, all⟩ := assoc_strike (key := keyAt m (r 12) 36) map chain
    have out : mapDelete ⟨0x7a708#64, r, m⟩ =
        ⟨r 1, r, strike m 36 (keyAt m (r 12) 36) l⟩ := by
      simp only [mapDelete, same]
    have inside (x : Word) (own : x ∈ l) (y : Word) (hit : Hits (x + 16#64, 8) y) :
        ∃ s ∈ ms, Hits s y :=
      (all x own).inside le_rfl
        (part_at (a := x) (i := 16) (j := 8) (n := 24 + 36) (by decide) (by decide) y hit)
    have grows : Grows (r 2) ([(r 2 + 8#64, 24)] ++ ms) 0 m
        (strike m 36 (keyAt m (r 12) 36) l) := by
      refine .writes strike_changes (fun w mem y hit => ?_) fun w mem y hit _ off => ?_
      · obtain ⟨x, own, rfl⟩ := List.mem_map.mp mem
        obtain ⟨s, among, at_⟩ := inside x own y hit
        exact ⟨(used s among y at_).2.2, (used s among y at_).2.1⟩
      · obtain ⟨x, own, rfl⟩ := List.mem_map.mp mem
        obtain ⟨s, among, at_⟩ := inside x own y hit
        exact outside_iff.mp off s (List.mem_append_right _ among) at_
    refine leads_served ((congrFun delete _).trans out) grows.frozen
      (grows.returned rfl rfl ⟨ms, fun s mem x hit => ?_, after⟩)
    obtain ⟨live, plain, write⟩ := used s mem x hit
    exact ⟨write, plain, grows.live x live, fun _ => ⟨s, mem, hit⟩⟩

/-- The simple program meets the contracts for the map slice of the coin cache. -/
theorem mapSliceLibrary (get : serve btcdRV64CacheGetBase = sliceGet)
    (put : serve 0x2ef468#64 = slicePut) (delete : serve btcdRV64CacheDeleteBase = sliceDelete) :
    MapSliceLibrary (program serve) sliceMap 0x1000 where
  mono _ _ _ := le_rfl
  more := assoc_more
  same := assoc_same le_rfl
  runtime := le_rfl
  get S r m ms f n map _ _ _ _ _ := by
    obtain ⟨value, -⟩ := lookup_spec (key := keyAt m (r 2 + 8#64) 36) map
    refine leads_serve get .refl ((Grows.refl (sp := r 2)).returned rfl rfl ⟨map, ?_, ?_⟩)
    · rw [← value]; rfl
    · rw [← value, Option.isSome_map]; rfl
  put S r m ms f n map able _ ready := by
    have used := map_used ready able
    have room : 64 ≤ heap.room m := ready.room
    obtain ⟨⟨t, mem, part⟩, -⟩ := id map
    have header : Header m (r 10) := fun x hit => used t mem x (part x hit)
    obtain ⟨-, value, -, -, -⟩ :=
      pushNode_reads (key_ := r 2 + 8#64) (v := r 11) (k := 36) le_rfl room header
    have grows : Grows (r 2) ([(r 2 + 8#64, 64)] ++ ms) 64 m
        (pushNode m (r 10) (r 2 + 8#64) (r 11) 36) :=
      pushNode_grows le_rfl room header ⟨t, .tail _ mem, part⟩
    have fresh : Fresh (program serve) m (pushNode m (r 10) (r 2 + 8#64) (r 11) 36) ms
        (next m, 60) := pushNode_fresh le_rfl room header
    have value_part : Part (next m, 8) (next m, 60) := first_part (by decide)
    have rest_part : Part (next m + 8#64, 52) (next m, 60) :=
      part_at (i := 8) (by decide) (by decide)
    refine leads_serve put grows.frozen (grows.returned rfl rfl
      ⟨(next m, 8) :: (next m + 8#64, 52) :: ms, ?_,
        assoc_push le_rfl map used room (fun _ _ _ _ => rfl) (fun _ _ => rfl) value⟩)
    refine List.forall_mem_cons.mpr ⟨fun x hit => fresh x (value_part x hit),
      List.forall_mem_cons.mpr ⟨fun x hit => fresh x (rest_part x hit), fun s mem x hit => ?_⟩⟩
    obtain ⟨live, plain, write⟩ := used s mem x hit
    exact ⟨write, plain, grows.live x live, fun _ => ⟨s, mem, hit⟩⟩
  delete S r m ms f n map able _ _ _ ready := by
    have used := map_used ready able
    obtain ⟨-, l, nodes, -⟩ := id map
    have chain : Chained m (fun _ => True) (readLE m (r 10) 8) l :=
      nodes.same fun _ _ _ => ⟨trivial, rfl⟩
    have same : nodesOf m (r 10) = l := by
      have any : ∃ l, Chained m (fun _ => True) (readLE m (r 10) 8) l := ⟨l, chain⟩
      rw [nodesOf, dite_eq_left any]
      exact any.choose_spec.unique chain
    obtain ⟨after, all⟩ := assoc_strike (key := keyAt m (r 2 + 8#64) 36) map chain
    have out : sliceDelete ⟨btcdRV64CacheDeleteBase, r, m⟩ =
        ⟨r 1, r, strike m 36 (keyAt m (r 2 + 8#64) 36) l⟩ := by
      simp only [sliceDelete, same]
    have inside (x : Word) (own : x ∈ l) (y : Word) (hit : Hits (x + 16#64, 8) y) :
        ∃ s ∈ ms, Hits s y :=
      (all x own).inside le_rfl
        (part_at (a := x) (i := 16) (j := 8) (n := 24 + 36) (by decide) (by decide) y hit)
    have grows : Grows (r 2) ([(r 2 + 8#64, 48)] ++ ms) 0 m
        (strike m 36 (keyAt m (r 2 + 8#64) 36) l) := by
      refine .writes strike_changes (fun w mem y hit => ?_) fun w mem y hit _ off => ?_
      · obtain ⟨x, own, rfl⟩ := List.mem_map.mp mem
        obtain ⟨s, among, at_⟩ := inside x own y hit
        exact ⟨(used s among y at_).2.2, (used s among y at_).2.1⟩
      · obtain ⟨x, own, rfl⟩ := List.mem_map.mp mem
        obtain ⟨s, among, at_⟩ := inside x own y hit
        exact outside_iff.mp off s (List.mem_append_right _ among) at_
    refine leads_served ((congrFun delete _).trans out) grows.frozen
      (grows.returned rfl rfl ⟨ms, fun s mem x hit => ?_, after⟩)
    obtain ⟨live, plain, write⟩ := used s mem x hit
    exact ⟨write, plain, grows.live x live, fun _ => ⟨s, mem, hit⟩⟩

end BtcLean.Impl.ISA.RV64.Chain.Model
