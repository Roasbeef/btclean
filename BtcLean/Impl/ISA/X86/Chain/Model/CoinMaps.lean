import BtcLean.Impl.ISA.RV64.Chain.Model.CoinMaps
import BtcLean.Impl.ISA.X86.Chain.Go.CoinMap
import BtcLean.Impl.ISA.X86.Chain.Go.CoinMapDelete
import BtcLean.Impl.ISA.X86.Chain.Go.MapSlice
import BtcLean.Impl.ISA.X86.Chain.Go.PlaceMap
import BtcLean.Impl.ISA.X86.Chain.Model.IndexMaps

/-!
  # The maps of btcd's coins in the simple program on x86-64

  The maps from outpoints to coins, the maps from ids to positions and the map slice
  of the coin cache are the lists of the
  [simple program for RV64](../../../RV64/Chain/Model/CoinMaps.lean). Their nodes have
  canonical addresses. The functions follow the calling convention of Go on x86-64.

  Checked claims:
  * `coinMapLibrary`: the simple program meets all contracts for the maps from
    outpoints to coins.
  * `placeLibrary`: it meets all contracts for the maps from ids to positions.
  * `coinMapDelete`: it meets the contract of `mapdelete`.
  * `mapSliceLibrary`: it meets all contracts for the map slice.
-/

namespace BtcLean.Impl.ISA.X86.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64.Chain.Model (Chained Grows Header Node access assoc assoc_empty
  assoc_more assoc_push assoc_same assoc_strike first_part heap lookup lookup_spec next node_room
  nodesOf part_at pushNode pushNode_apart pushNode_fresh pushNode_grows pushNode_reads strike
  strike_changes take take_byte take_grows)
open BtcLean.Impl.ISA.RV64.Go (Able CoinMapRules CoinMapView Fresh Given PlaceView keyAt)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Go Wide

/-- The maps from outpoints to coins of the simple library. -/
def coinMaps : CoinMapView where
  holds m p ms f n := assoc 36 m p ms f n ∧ ∀ s ∈ ms, Low s
  total _ := 64

/-- The maps from ids to positions of the simple library. -/
def placeMaps : PlaceView where
  holds m p ms f n := assoc 32 m p ms f n ∧ ((∀ key, f key = none) ∨ ∀ s ∈ ms, Low s)
  total _ := 64

/-- `mapaccess1` and `mapaccess2` for keys of `k` bytes: the address of the value of the key
at RCX in the map at RBX, and in RBX whether the map has the key. For a missing key it writes
a zero into the arguments of the call. -/
noncomputable def keyFind (k : Nat) (s : State) : State :=
  match lookup k s.mem (s.regs 3) (keyAt s.mem (s.regs 1) k) with
  | some x => back s (fun k => if k = 0 then x else if k = 3 then 1#64 else s.regs k) s.mem
  | none => back s (fun k => if k = 0 then s.regs 4 + 8#64 else if k = 3 then 0#64 else s.regs k)
      (storeLE 8 s.mem (s.regs 4 + 8#64) 0#64)

/-- `mapassign` for keys of `k` bytes: a new node, whose value the caller writes. -/
def keyAssign (k : Nat) (s : State) : State :=
  back s (fun j => if j = 0 then next s.mem else s.regs j)
    (pushNode s.mem (s.regs 3) (s.regs 1) 0#64 k)

/-- `mapdelete` for keys of `k` bytes: a mark on every node of the key at RCX in the map at
RBX. -/
noncomputable def keyDelete (k : Nat) (s : State) : State :=
  back s s.regs (strike s.mem k (keyAt s.mem (s.regs 1) k) (nodesOf s.mem (s.regs 3)))

/-- `(*mapSlice).get`: the pointer of the outpoint on the stack. -/
noncomputable def sliceGet (s : State) : State :=
  let v := lookup 36 s.mem (s.regs 0) (keyAt s.mem (s.regs 4 + 8#64) 36)
  back s (fun k => if k = 0 then (v.map fun x => readLE s.mem x 8).getD 0#64
    else if k = 3 then (if v.isSome then 1#64 else 0#64) else s.regs k) s.mem

/-- `(*mapSlice).put`: a new node with the pointer at RBX. -/
def slicePut (s : State) : State :=
  back s s.regs (pushNode s.mem (s.regs 0) (s.regs 4 + 8#64) (s.regs 3) 36)

/-- `(*mapSlice).delete`: a mark on every node of the outpoint on the stack. -/
noncomputable def sliceDelete (s : State) : State :=
  back s s.regs
    (strike s.mem 36 (keyAt s.mem (s.regs 4 + 8#64) 36) (nodesOf s.mem (s.regs 0)))

variable {serve : Word → State → State} {S : Given} {m m' : Memory} {r : Nat → Word}
  {f : Flags} {fs p x : Word} {n depth cost : Nat} {ms rs : List (Word × Nat)}
  {g : List (BitVec 8) → Option Word} {key : List (BitVec 8)}

/-- The maps of coins follow the rules for maps. -/
theorem coin_rules : CoinMapRules coinMaps where
  mono _ _ _ := le_rfl
  more h le := ⟨assoc_more h.1 le, h.2⟩
  same h same := ⟨assoc_same le_rfl h.1 same, h.2⟩

/-- A node of a map has canonical addresses. -/
theorem node_low {k : Nat} (le : k ≤ 36) (node : Node ms p k x) (low : ∀ s ∈ ms, Low s) :
    Low (x, 24 + k) :=
  fun y hit => by
    obtain ⟨s, mem, own⟩ := node.inside le hit
    exact low s mem y own

/-- The library may read a word at the arguments of a call. -/
private theorem argument_shown (ready : Ready (program serve) S r m [(r 4 + 8#64, 24)] rs
    depth cost) : Shown (reads access) 8 (r 4 + 8#64, 8) := by
  have able := ready.able _ (List.mem_cons_self ..)
  have aligned : (r 4).toNat % 8 = 0 := ready.stack.aligned
  have high := ready.high
  have top : (program serve).top = 0x30000000 := rfl
  have at8 : (r 4 + 8#64).toNat = (r 4).toNat + 8 := by
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt (show (r 4).toNat + 8 < 2 ^ 64 by omega)
  refine ⟨show (r 4 + 8#64).toNat % 8 = 0 by omega,
    show (r 4 + 8#64).toNat + 8 ≤ 2 ^ 64 by omega, fun i lt => ?_⟩
  have hit : Hits (r 4 + 8#64, 24) (r 4 + 8#64 + BitVec.ofNat 64 i) :=
    hits_offset (show i < 24 by have : i < 8 := lt; omega)
  exact ⟨(able _ hit).1.1, by exact trivial⟩

/-- A lookup returns the address of the value of the key. -/
theorem find_leads {pc : Word} {k : Nat} (le : k ≤ 36)
    (at_ : serve pc ⟨pc, r, f, m, fs⟩ = keyFind k ⟨pc, r, f, m, fs⟩)
    (map : assoc k m (r 3) ms g n)
    (low : ∀ x, lookup k m (r 3) (keyAt m (r 1) k) = some x → Low (x, 24 + k))
    (ready : Ready (program serve) S r m [(r 4 + 8#64, 24)] rs depth 0)
    {result : (Nat → Word) → Memory → Prop}
    (ok : ∀ q heap', Shown (reads access) 8 (q 0, 8) →
      readLE heap' (q 0) 8 = (g (keyAt m (r 1) k)).getD 0#64 →
      (q 3).setWidth 8 = (if (g (keyAt m (r 1) k)).isSome then 1#8 else 0#8) →
      result q heap') :
    Leads (program serve).p (program serve).lib ⟨pc, r, f, m, fs⟩
      (Returned (program serve) ⟨pc, r, f, m, fs⟩ [(r 4 + 8#64, 24)] 0 result) := by
  obtain ⟨value, node⟩ := lookup_spec (key := keyAt m (r 1) k) map
  cases found : lookup k m (r 3) (keyAt m (r 1) k) with
  | some x =>
    have out : keyFind k ⟨pc, r, f, m, fs⟩ = back ⟨pc, r, f, m, fs⟩
        (fun j => if j = 0 then x else if j = 3 then 1#64 else r j) m := by
      simp only [keyFind, found]
    rw [found, Option.map_some] at value
    have word : Shown (reads access) 8 (x, 8) := by
      have fits : x.toNat + (24 + k) ≤ 2 ^ 64 := (node x found).shown.read.1
      exact Low.shown (fun y hit => low x found y (first_part (by omega) y hit))
        ⟨(node x found).shown.aligned, show x.toNat + 8 ≤ 2 ^ 64 by omega, fun _ _ => by
          exact True.intro⟩
    refine leads_wide (ws := [(r 4 + 8#64, 24)]) rfl (at_.trans out) ready
      (fun s mem => low_of (ready.able s mem)) .refl ⟨rfl, rfl, rfl, rfl, rfl⟩
      (ok _ _ word ?_ ?_)
    · change readLE m x 8 = _
      rw [← value]
      rfl
    · change (1#64 : Word).setWidth 8 = _
      rw [← value]
      rfl
  | none =>
    have out : keyFind k ⟨pc, r, f, m, fs⟩ = back ⟨pc, r, f, m, fs⟩
        (fun j => if j = 0 then r 4 + 8#64 else if j = 3 then 0#64 else r j)
        (storeLE 8 m (r 4 + 8#64) 0#64) := by
      simp only [keyFind, found]
    rw [found, Option.map_none] at value
    have writes : Changes [(r 4 + 8#64, 24)] m (storeLE 8 m (r 4 + 8#64) 0#64) :=
      changes_store .refl (first_part (by decide)) (.head _) _
    refine leads_wide (ws := [(r 4 + 8#64, 24)]) rfl (at_.trans out) ready
      (fun s mem => low_of (ready.able s mem))
      (grows_stores (serve := serve) writes ready.able fun _ mem => mem)
      ⟨rfl, rfl, rfl, rfl, rfl⟩ (ok _ _ (argument_shown ready) ?_ ?_)
    · change readLE (storeLE 8 m (r 4 + 8#64) 0#64) (r 4 + 8#64) 8 = _
      rw [← value]
      exact read_eight _ _ _
    · change (0#64 : Word).setWidth 8 = _
      rw [← value]
      rfl

/-- A new node of a map is a step of the library. Its parts are new ranges with canonical
addresses. -/
private theorem node_new {key v : Word} {k : Nat} (le : k ≤ 36) (room : 64 ≤ heap.room m)
    (header : Header m p) :
    Low (next m, 24 + k) ∧
      ∀ old, Fresh (program serve).base m (pushNode m p key v k) old (next m, 24 + k) := by
  have room' := node_room le room
  exact ⟨take_low room', fun old => Low.fresh (other := fun _ t => t) (take_low room')
    (pushNode_fresh le room header)⟩

/-- A call of `mapassign` adds a node. -/
theorem assign_leads {pc : Word} {k : Nat} (le : k ≤ 36)
    (at_ : serve pc ⟨pc, r, f, m, fs⟩ = keyAssign k ⟨pc, r, f, m, fs⟩)
    (map : assoc k m (r 3) ms g n)
    (ready : Ready (program serve) S r m [(r 4 + 8#64, 24)] ((r 1, k) :: ms) depth 64)
    (able : ∀ s ∈ ms, Able (program serve).base S s) :
    Leads (program serve).p (program serve).lib ⟨pc, r, f, m, fs⟩
      (Returned (program serve) ⟨pc, r, f, m, fs⟩ ((r 4 + 8#64, 24) :: ms) 64 fun q heap' =>
        ∃ rest, (∀ s ∈ (q 0, 8) :: rest, Fresh (program serve).base m heap' ms s) ∧
          Away (q 0, 8) rest ∧ Owned (reads access) (writes access) 8 (q 0, 8) ∧
          ∀ (last : Memory) (w : Word), (∀ s ∈ rest, Same s heap' last) →
            readLE last (q 0) 8 = w →
            assoc k last (r 3) ((q 0, 8) :: rest)
              (Function.update g (keyAt m (r 1) k) (some w)) (n + 1) ∧
              ∀ s ∈ (q 0, 8) :: rest, Low s) := by
  have low : ∀ s ∈ ms, Low s := fun s mem => low_of (able s mem)
  have used := used_ranges (fun _ => .tail _) ready able
  have room : 64 ≤ heap.room m := ready.room
  obtain ⟨⟨t, mem, part⟩, -⟩ := id map
  have header : Header m (r 3) := fun x hit => used t mem x (part x hit)
  have grows : Grows (r 4) ((r 4 + 8#64, 24) :: ms) 64 m (pushNode m (r 3) (r 1) 0#64 k) :=
    pushNode_grows le room header ⟨t, .tail _ mem, part⟩
  obtain ⟨narrow, fresh⟩ := node_new (serve := serve) (key := r 1) (v := 0#64) le room header
  have value_part : Part (next m, 8) (next m, 24 + k) := first_part (by omega)
  have rest_part : Part (next m + 8#64, 16 + k) (next m, 24 + k) :=
    part_at (i := 8) (by omega) (by omega)
  refine leads_wide (ws := (r 4 + 8#64, 24) :: ms) rfl
    (at_.trans (rfl : keyAssign k ⟨pc, r, f, m, fs⟩ = back ⟨pc, r, f, m, fs⟩
      (fun j => if j = 0 then next m else r j) (pushNode m (r 3) (r 1) 0#64 k))) ready
    (List.forall_mem_cons.mpr ⟨low_of (ready.able _ (List.mem_cons_self ..)), low⟩) grows
    ⟨rfl, rfl, rfl, rfl, rfl⟩ ?_
  change ∃ rest, (∀ s ∈ (next m, 8) :: rest,
      Fresh (program serve).base m (pushNode m (r 3) (r 1) 0#64 k) ms s) ∧ _
  refine ⟨(next m + 8#64, 16 + k) :: ms, ?_, ?_, ?_, fun last w same value => ?_⟩
  · refine List.forall_mem_cons.mpr ⟨fun x hit => fresh ms x (value_part x hit),
      List.forall_mem_cons.mpr ⟨fun x hit => fresh ms x (rest_part x hit), fun s mem x hit => ?_⟩⟩
    obtain ⟨live, plain, write⟩ := used s mem x hit
    exact ⟨⟨low s mem x hit, write⟩, plain, grows.live x live, fun _ => ⟨s, mem, hit⟩⟩
  · refine away_cons (fun x one two => ?_) fun s mem => ?_
    · have one : (x - next m).toNat < 8 := one
      have two : (x - (next m + 8#64)).toNat < 16 + k := two
      bv_omega
    · exact fun x one two => pushNode_apart le room (fun y hit => (used s mem y hit).1) x
        two (value_part x one)
  · change Owned (reads access) (writes access) 8 (next m, 8)
    exact take_owned (n := 8) 8 rfl (show 8 ≤ heap.room m by omega)
  · refine ⟨assoc_push le map used room (fun s mem => same s (.tail _ mem))
      (same _ (List.mem_cons_self ..)) value, ?_⟩
    exact List.forall_mem_cons.mpr ⟨fun x hit => narrow x (value_part x hit),
      List.forall_mem_cons.mpr ⟨fun x hit => narrow x (rest_part x hit), low⟩⟩

/-- The simple program meets the contracts for the maps from outpoints to coins. -/
theorem coinMapLibrary
    (find : ∀ s : State, s.regs 0 = coinMapType → serve 0x410e80#64 s = keyFind 36 s)
    (has : ∀ s : State, s.regs 0 = coinMapType → serve 0x411140#64 s = keyFind 36 s)
    (add : ∀ s : State, s.regs 0 = coinMapType → serve 0x411440#64 s = keyAssign 36 s)
    (small : serve 0x486940#64 = smallMap) : CoinMapLibrary (program serve) coinMaps where
  mono := coin_rules.mono
  more := coin_rules.more
  same := coin_rules.same
  find S r f' m fs ms g n type map ready _ :=
    find_leads le_rfl (find ⟨0x410e80#64, r, f', m, fs⟩ type) map.1
      (fun x found => node_low le_rfl ((lookup_spec map.1).2 x found) map.2) ready
      fun _ _ shown value _ => ⟨shown, value⟩
  has S r f' m fs ms g n type map ready _ :=
    find_leads le_rfl (has ⟨0x411140#64, r, f', m, fs⟩ type) map.1
      (fun x found => node_low le_rfl ((lookup_spec map.1).2 x found) map.2) ready
      fun _ _ shown value found => ⟨shown, value, found⟩
  assign S r f' m fs ms g n type map ready able _ _ :=
    assign_leads le_rfl (add ⟨0x411440#64, r, f', m, fs⟩ type) map.1 ready able
  small S r f' m fs ready := by
    have room : 8 * ((8 + 7) / 8) ≤ heap.room m := by
      have : 0x10000 ≤ heap.room m := ready.room
      omega
    generalize out_ : take m 8 (fun _ => 0) = out
    have zero : readLE out (next m) 8 = 0#64 := by
      have : readLE out (next m) 8 = readLE (fun _ => 0) 0 8 :=
        read_copied fun i lt => out_ ▸ take_byte room lt
      exact this.trans (by decide)
    have grows : Grows (r 4) [] 0x10000 m out := out_ ▸ (take_grows room).le (by decide)
    have eq : smallMap ⟨0x486940#64, r, f', m, fs⟩ = back ⟨0x486940#64, r, f', m, fs⟩
        (fun k => if k = 0 then next m else r k) out := by
      rw [← out_]
      rfl
    refine leads_wide (ws := []) rfl ((congrFun small _).trans eq) ready
      (fun _ mem => nomatch mem) grows ⟨rfl, rfl, rfl, rfl, rfl⟩ ?_
    have fresh : Fresh (program serve).base m out [] (next m, 8) := out_ ▸
      Low.fresh (other := fun _ t => t) (take_low room)
        (RV64.Chain.Model.take_fresh (serve := fun _ t => t) room)
    refine ⟨[(next m, 8)], List.forall_mem_singleton.mpr fresh,
      assoc_empty ⟨_, List.mem_cons_self .., fun _ => id⟩ zero,
      List.forall_mem_singleton.mpr (take_low room)⟩

/-- The simple program meets the contract of `mapdelete` for the maps from outpoints to
coins. -/
theorem coinMapDelete
    (del : ∀ s : State, s.regs 0 = coinMapType → serve 0x4869e0#64 s = keyDelete 36 s) :
    CoinMapDelete (program serve) coinMaps := by
  refine ⟨fun S r f' m fs ms g n type map able ready _ => ?_⟩
  obtain ⟨map, low⟩ := map
  have used := used_ranges (fun _ => .tail _) ready able
  obtain ⟨-, l, nodes, -⟩ := id map
  have chain : Chained m (fun _ => True) (readLE m (r 3) 8) l :=
    nodes.same fun _ _ _ => ⟨trivial, rfl⟩
  have same : nodesOf m (r 3) = l := by
    have any : ∃ l, Chained m (fun _ => True) (readLE m (r 3) 8) l := ⟨l, chain⟩
    rw [nodesOf, dite_eq_left any]
    exact any.choose_spec.unique chain
  obtain ⟨after, all⟩ := assoc_strike (key := keyAt m (r 1) 36) map chain
  have out : keyDelete 36 ⟨0x4869e0#64, r, f', m, fs⟩ = back ⟨0x4869e0#64, r, f', m, fs⟩ r
      (strike m 36 (keyAt m (r 1) 36) l) := by
    simp only [keyDelete, same]
  have inside (x : Word) (own : x ∈ l) (y : Word) (hit : Hits (x + 16#64, 8) y) :
      ∃ s ∈ ms, Hits s y :=
    (all x own).inside le_rfl
      (part_at (a := x) (i := 16) (j := 8) (n := 24 + 36) (by decide) (by decide) y hit)
  have grows : Grows (r 4) ([(r 4 + 8#64, 24)] ++ ms) 0 m
      (strike m 36 (keyAt m (r 1) 36) l) := by
    refine .writes strike_changes (fun w mem y hit => ?_) fun w mem y hit _ off => ?_
    · obtain ⟨x, own, rfl⟩ := List.mem_map.mp mem
      obtain ⟨s, among, at_⟩ := inside x own y hit
      exact ⟨(used s among y at_).2.2, (used s among y at_).2.1⟩
    · obtain ⟨x, own, rfl⟩ := List.mem_map.mp mem
      obtain ⟨s, among, at_⟩ := inside x own y hit
      exact outside_iff.mp off s (List.mem_append_right _ among) at_
  refine leads_wide (ws := [(r 4 + 8#64, 24)] ++ ms) rfl ((del _ type).trans out) ready
    (fun s mem => ?_) grows ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨ms, fun s mem x hit => ?_, after, low⟩
  · rcases List.mem_append.mp mem with mem | mem
    · obtain rfl := List.mem_singleton.mp mem
      exact low_of (ready.able _ (List.mem_cons_self ..))
    · exact low s mem
  · obtain ⟨live, plain, write⟩ := used s mem x hit
    exact ⟨⟨low s mem x hit, write⟩, plain, grows.live x live, fun _ => ⟨s, mem, hit⟩⟩

/-- The simple program meets the contracts for the maps from ids to positions. -/
theorem placeLibrary
    (has : ∀ s : State, s.regs 0 = placeMapType → serve 0x411140#64 s = keyFind 32 s)
    (add : ∀ s : State, s.regs 0 = placeMapType → serve 0x411440#64 s = keyAssign 32 s) :
    PlaceLibrary (program serve) placeMaps where
  mono _ _ _ := le_rfl
  same h same := ⟨assoc_same (by decide) h.1 same, h.2⟩
  empty _ zero _ _ _ _ :=
    ⟨assoc_empty ⟨_, List.mem_cons_self .., first_part (by decide)⟩ zero, .inl fun _ => rfl⟩
  has S r f' m fs ms g n type map ready _ := by
    refine find_leads (by decide) (has ⟨0x411140#64, r, f', m, fs⟩ type) map.1
      (fun x found => ?_) ready fun _ _ shown value found => ⟨shown, value, found⟩
    obtain ⟨value, node⟩ := lookup_spec (key := keyAt m (r 1) 32) map.1
    rcases map.2 with none_ | low
    · rw [found, none_] at value
      cases value
    · exact node_low (by decide) (node x found) low
  assign S r f' m fs ms g n type map ready able _ _ := by
    refine (assign_leads (by decide) (add ⟨0x411440#64, r, f', m, fs⟩ type) map.1 ready able).mono
      fun t h => { h with out := ?_ }
    obtain ⟨rest, fresh, away, own, holds⟩ := h.out
    exact ⟨rest, fresh, away, own, fun last w same value =>
      ⟨(holds last w same value).1, .inr (holds last w same value).2⟩⟩

/-- The simple program meets the contracts for the map slice of the coin cache. -/
theorem mapSliceLibrary (get : serve btcdAMD64CacheGetBase = sliceGet)
    (put : serve 0x7c30e0#64 = slicePut) (delete : serve btcdAMD64CacheDeleteBase = sliceDelete) :
    MapSliceLibrary (program serve) coinMaps 0x1000 where
  mono := coin_rules.mono
  more := coin_rules.more
  same := coin_rules.same
  runtime := show 0x1000 ≤ 0x1000 by decide
  get S r f' m fs ms g n map _ _ _ _ ready := by
    obtain ⟨value, -⟩ := lookup_spec (key := keyAt m (r 4 + 8#64) 36) map.1
    refine leads_wide (ws := [(r 4 + 8#64, 48)] ++ ms) rfl
      ((congrFun get _).trans (rfl : sliceGet ⟨_, r, f', m, fs⟩ = back ⟨_, r, f', m, fs⟩ _ m))
      ready (fun s mem => ?_) .refl ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨map, ?_, ?_⟩
    · rcases List.mem_append.mp mem with mem | mem
      · obtain rfl := List.mem_singleton.mp mem
        exact low_of (ready.able _ (List.mem_cons_self ..))
      · exact map.2 s mem
    · change (_ : Option Word).getD 0#64 = _
      rw [← value]
    · change (if _ then (1#64 : Word) else 0#64) = _
      rw [← value, Option.isSome_map]
  put S r f' m fs ms g n map able _ ready := by
    obtain ⟨map, low⟩ := map
    have used := used_ranges (fun _ h => h) ready able
    have room : 64 ≤ heap.room m := ready.room
    obtain ⟨⟨t, mem, part⟩, -⟩ := id map
    have header : Header m (r 0) := fun x hit => used t mem x (part x hit)
    obtain ⟨-, value, -, -, -⟩ :=
      pushNode_reads (key_ := r 4 + 8#64) (v := r 3) (k := 36) le_rfl room header
    have grows : Grows (r 4) ([(r 4 + 8#64, 64)] ++ ms) 64 m
        (pushNode m (r 0) (r 4 + 8#64) (r 3) 36) :=
      pushNode_grows le_rfl room header ⟨t, List.mem_append_right _ mem, part⟩
    obtain ⟨narrow, fresh⟩ :=
      node_new (serve := serve) (key := r 4 + 8#64) (v := r 3) (k := 36) le_rfl room header
    have value_part : Part (next m, 8) (next m, 24 + 36) := first_part (by decide)
    have rest_part : Part (next m + 8#64, 52) (next m, 24 + 36) :=
      part_at (i := 8) (by decide) (by decide)
    refine leads_wide (ws := [(r 4 + 8#64, 64)] ++ ms) rfl
      ((congrFun put _).trans (rfl : slicePut ⟨0x7c30e0#64, r, f', m, fs⟩ =
        back ⟨0x7c30e0#64, r, f', m, fs⟩ r (pushNode m (r 0) (r 4 + 8#64) (r 3) 36)))
      ready (fun s mem => ?_) grows ⟨rfl, rfl, rfl, rfl, rfl⟩
      ⟨(next m, 8) :: (next m + 8#64, 52) :: ms, ?_,
        assoc_push le_rfl map used room (fun _ _ _ _ => rfl) (fun _ _ => rfl) value, ?_⟩
    · rcases List.mem_append.mp mem with mem | mem
      · obtain rfl := List.mem_singleton.mp mem
        exact low_of (ready.able _ (List.mem_cons_self ..))
      · exact low s mem
    · refine List.forall_mem_cons.mpr ⟨fun x hit => fresh ms x (value_part x hit),
        List.forall_mem_cons.mpr ⟨fun x hit => fresh ms x (rest_part x hit), fun s mem x hit => ?_⟩⟩
      obtain ⟨live, plain, write⟩ := used s mem x hit
      exact ⟨⟨low s mem x hit, write⟩, plain, grows.live x live, fun _ => ⟨s, mem, hit⟩⟩
    · exact List.forall_mem_cons.mpr ⟨fun x hit => narrow x (value_part x hit),
        List.forall_mem_cons.mpr ⟨fun x hit => narrow x (rest_part x hit), low⟩⟩
  delete S r f' m fs ms g n map able _ _ _ ready := by
    obtain ⟨map, low⟩ := map
    have used := used_ranges (fun _ h => h) ready able
    obtain ⟨-, l, nodes, -⟩ := id map
    have chain : Chained m (fun _ => True) (readLE m (r 0) 8) l :=
      nodes.same fun _ _ _ => ⟨trivial, rfl⟩
    have same : nodesOf m (r 0) = l := by
      have any : ∃ l, Chained m (fun _ => True) (readLE m (r 0) 8) l := ⟨l, chain⟩
      rw [nodesOf, dite_eq_left any]
      exact any.choose_spec.unique chain
    obtain ⟨after, all⟩ := assoc_strike (key := keyAt m (r 4 + 8#64) 36) map chain
    have out : sliceDelete ⟨btcdAMD64CacheDeleteBase, r, f', m, fs⟩ =
        back ⟨btcdAMD64CacheDeleteBase, r, f', m, fs⟩ r
          (strike m 36 (keyAt m (r 4 + 8#64) 36) l) := by
      simp only [sliceDelete, same]
    have inside (x : Word) (own : x ∈ l) (y : Word) (hit : Hits (x + 16#64, 8) y) :
        ∃ s ∈ ms, Hits s y :=
      (all x own).inside le_rfl
        (part_at (a := x) (i := 16) (j := 8) (n := 24 + 36) (by decide) (by decide) y hit)
    have grows : Grows (r 4) ([(r 4 + 8#64, 48)] ++ ms) 0 m
        (strike m 36 (keyAt m (r 4 + 8#64) 36) l) := by
      refine .writes strike_changes (fun w mem y hit => ?_) fun w mem y hit _ off => ?_
      · obtain ⟨x, own, rfl⟩ := List.mem_map.mp mem
        obtain ⟨s, among, at_⟩ := inside x own y hit
        exact ⟨(used s among y at_).2.2, (used s among y at_).2.1⟩
      · obtain ⟨x, own, rfl⟩ := List.mem_map.mp mem
        obtain ⟨s, among, at_⟩ := inside x own y hit
        exact outside_iff.mp off s (List.mem_append_right _ among) at_
    refine leads_wide (ws := [(r 4 + 8#64, 48)] ++ ms) rfl ((congrFun delete _).trans out) ready
      (fun s mem => ?_) grows ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨ms, fun s mem x hit => ?_, after, low⟩
    · rcases List.mem_append.mp mem with mem | mem
      · obtain rfl := List.mem_singleton.mp mem
        exact low_of (ready.able _ (List.mem_cons_self ..))
      · exact low s mem
    · obtain ⟨live, plain, write⟩ := used s mem x hit
      exact ⟨⟨low s mem x hit, write⟩, plain, grows.live x live, fun _ => ⟨s, mem, hit⟩⟩

end BtcLean.Impl.ISA.X86.Chain.Model
