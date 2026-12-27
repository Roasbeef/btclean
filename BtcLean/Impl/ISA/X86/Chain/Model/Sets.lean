import BtcLean.Impl.ISA.RV64.Chain.Model.Sets
import BtcLean.Impl.ISA.X86.Chain.Go.IndexLibrary
import BtcLean.Impl.ISA.X86.Chain.Go.SetLibrary
import BtcLean.Impl.ISA.X86.Chain.Model.Program

/-!
  # Sets in the simple program on x86-64

  The simple library uses the linked lists of the
  [program for RV64](../../../RV64/Chain/Model/Sets.lean). The addresses of the types
  are those of the binary for this machine.

  Checked claims:
  * `has_iff`: the memory determines the keys of a set.
  * `setLibrary`: the simple library meets all contracts for sets.
-/

namespace BtcLean.Impl.ISA.X86.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64.Chain.Model (access heap Grows next take Nodes link link_bytes node
  part_offset take_grows view_changes)
open BtcLean.Impl.ISA.RV64.Go (Able Fresh Given SetView keyAt)
open BtcLean.Impl.ISA.Symbolic
open Go Wide

/-- The size of the keys of a set type. -/
def keySize (t : Word) : Nat := if t = 0x9ffb60#64 then 36 else 32

/-- The sets of the simple library. -/
def sets : SetView where
  holds t m p ms K c := (p, 48) ∈ ms ∧ ∃ l, Nodes m (keySize t) ms p (readLE m (p + 16#64) 8) l ∧
    l.Nodup ∧ K = l.toFinset ∧ c = 56 * l.length
  total n := 56 * n

/-- The key at RCX is in the set at RBX. -/
def Has (s : State) : Prop := ∃ ms K c, sets.holds (s.regs 0) s.mem (s.regs 3) ms K c ∧
  keyAt s.mem (s.regs 1) (keySize (s.regs 0)) ∈ K

open Classical in
/-- `mapaccess2` looks for a key. -/
noncomputable def findKey (s : State) : State :=
  back s (fun k => if k = 3 then if Has s then 1#64 else 0#64 else s.regs k) s.mem

open Classical in
/-- `mapassign` adds a key that is not in the set. -/
noncomputable def addKey (s : State) : State :=
  back s (fun k => if k = 0 then s.regs 3 else s.regs k)
    (if Has s then s.mem else link s.mem (s.regs 3) (s.regs 1) (keySize (s.regs 0)))

variable {serve : Word → State → State} {m m' : Memory} {k : Nat} {ms ms' : List (Word × Nat)}
  {p a t : Word} {l l' : List (List (BitVec 8))} {K K' : Finset (List (BitVec 8))} {c c' : Nat}

/-- Both kinds of keys are short. -/
theorem keySize_eq {g : Nat} (type : (t, k, g) ∈ setTypes) : keySize t = k ∧ k ≤ 36 := by
  rcases type with _ | ⟨_, _ | ⟨_, type⟩⟩
  · exact ⟨rfl, by decide⟩
  · exact ⟨rfl, by decide⟩
  · cases type

/-- No set has the type of the map of the block index. -/
theorem setType_ne {g : Nat} (type : (t, k, g) ∈ setTypes) : t ≠ nodesType := by
  rcases type with _ | ⟨_, _ | ⟨_, type⟩⟩
  · decide
  · decide
  · cases type

/-- A set in memory has one meaning. -/
theorem has_iff {s : State} (map : sets.holds (s.regs 0) s.mem (s.regs 3) ms K c) :
    Has s ↔ keyAt s.mem (s.regs 1) (keySize (s.regs 0)) ∈ K := by
  refine ⟨fun ⟨ms', K', c', map', mem⟩ => ?_, fun mem => ⟨ms, K, c, map, mem⟩⟩
  obtain ⟨-, l, nodes, -, rfl, -⟩ := map
  obtain ⟨-, l', nodes', -, rfl, -⟩ := map'
  rwa [nodes.unique nodes']

private theorem live_header {S : Given} {r : Nat → Word} {l : List (Word × Nat)} {depth cost : Nat}
    {rs : List (Word × Nat)} {t : Word × Nat}
    (ready : Ready (program serve) S r m rs (t :: l) depth cost)
    (able : ∀ s ∈ l, Able (program serve).base S s) {s : Word × Nat} (mem : s ∈ l) {x : Word}
    (hit : Hits s x) : heap.live m x ∧ ¬heap.records x ∧ access.writable x :=
  ⟨(ready.shown s (.tail _ mem) x hit).live, (ready.shown s (.tail _ mem) x hit).user,
    (able s mem x hit).1.2⟩

/-- The simple library meets the contracts for sets. The same addresses also serve
other maps, which have other types. -/
theorem setLibrary
    (find : ∀ s : State, (∃ k g, (s.regs 0, k, g) ∈ setTypes) → serve 0x410de0#64 s = findKey s)
    (add : ∀ s : State, (∃ k g, (s.regs 0, k, g) ∈ setTypes) → serve 0x4110e0#64 s = addKey s) :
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
  find S r f m fs k g ms K c type map ready _ := by
    have find := find ⟨0x410de0#64, r, f, m, fs⟩ ⟨k, g, type⟩
    refine leads_back rfl find ready .refl ⟨rfl, rfl, rfl, rfl, rfl⟩ ?_
    have := has_iff (s := ⟨0x410de0#64, r, f, m, fs⟩) map
    dsimp only at this
    rw [(keySize_eq type).1] at this
    simp only [Nat.reduceEqDiff, ite_true, ite_false, this]
    split <;> rfl
  insert S r f m fs k g ms K c type map ready owns _ _ := by
    obtain ⟨size, few⟩ := keySize_eq type
    have add := add ⟨0x4110e0#64, r, f, m, fs⟩ ⟨k, g, type⟩
    have known := has_iff (s := ⟨0x4110e0#64, r, f, m, fs⟩) map
    dsimp only at known
    rw [size] at known
    obtain ⟨header, l, nodes, nodup, rfl, rfl⟩ := map
    rw [size] at nodes
    have card := List.toFinset_card_of_nodup nodup
    have low s (mem : s ∈ (r 4 + 8#64, 24) :: ms) : Low s := by
      rcases List.mem_cons.mp mem with rfl | mem
      · exact low_of (ready.able _ (.head _))
      · exact low_of (owns s mem)
    have shown : Shown (reads access) 1 (r 3, 1) :=
      ⟨Nat.mod_one _, (r 3).isLt, fun i lt =>
        ⟨low _ (.tail _ header) _ (hits_offset (lt_of_lt_of_le lt (show 1 ≤ 48 by decide))),
          trivial⟩⟩
    by_cases has : Has ⟨0x4110e0#64, r, f, m, fs⟩
    · refine leads_wide (q := fun k => if k = 0 then r 3 else r k) (out := m) rfl
        (add.trans (by simp only [addKey, ite_eq_left has])) ready low
        (Grows.refl.le (Nat.zero_le _)) ⟨rfl, rfl, rfl, rfl, rfl⟩
        ⟨[], 56 * l.length, ?_, le_rfl, by omega, List.forall_mem_nil _, shown⟩
      rw [Finset.insert_eq_self.mpr (known.mp has), List.append_nil]
      exact ⟨header, l, by rwa [size], nodup, rfl, rfl⟩
    have cost : (56 * (l.toFinset.card + 1) - 56 * l.length) = 56 := by omega
    have room : 8 * ((16 + k + 7) / 8) ≤ heap.room m := by
      have : sets.total (l.toFinset.card + 1) - 56 * l.length ≤ heap.room m := ready.room
      change 56 * (l.toFinset.card + 1) - 56 * l.length ≤ _ at this
      omega
    have used x (hit : Hits (r 3, 48) x) := live_header ready owns header hit
    have inner x (hit : Hits (r 3 + 16#64, 8) x) : Hits (r 3, 48) x :=
      part_offset (i := 16) (j := 8) (by decide) (by decide) x hit
    obtain ⟨own, old⟩ := link_bytes (key := r 1) room fun x hit => (used x hit).1
    have writes : Changes [(r 3 + 16#64, 8)] (take m (16 + k) (node m (r 3) (r 1)))
        (link m (r 3) (r 1) k) := changes_store .refl (fun _ => id) (.head _) _
    have able : ∀ s ∈ [(r 3 + 16#64, 8)], ∀ x, Hits s x →
        access.writable x ∧ ¬heap.records x := by
      rintro s (_ | ⟨_, mem⟩) x hit
      · exact ⟨(used x (inner x hit)).2.2, (used x (inner x hit)).2.1⟩
      · cases mem
    have grows : Grows (r 4) ((r 4 + 8#64, 24) :: ms) (56 + 0) m (link m (r 3) (r 1) k) :=
      ((take_grows room).le (by omega)).trans (.writes writes able (by
        rintro s (_ | ⟨_, mem⟩) x hit _ off
        · exact outside_iff.mp off _ (.tail _ header) (inner x hit)
        · cases mem))
    have fresh : Fresh (program serve).base m (link m (r 3) (r 1) k) [] (next m, 16 + k) :=
      fun x hit => by
        have := take_fresh (serve := serve) (byte := node m (r 3) (r 1)) (old := []) room x hit
        refine ⟨this.1, this.2.1, ?_, this.2.2.2⟩
        change heap.live _ x
        rw [(view_changes writes fun s mem x hit => (able s mem x hit).2).1]
        exact this.2.2.1
    have first : readLE (link m (r 3) (r 1) k) (next m) 8 = 0#64 := by
      have : readLE (link m (r 3) (r 1) k) (next m) 8 = readLE (fun _ => 0) 0 8 :=
        read_copied fun i lt => (own i (by omega)).trans (ite_eq_left lt)
      exact this.trans (by decide)
    have second : readLE (link m (r 3) (r 1) k) (next m + 8#64) 8 =
        readLE m (r 3 + 16#64) 8 := read_copied fun i lt => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, own _ (by omega), node, ite_eq_right (by omega),
        ite_eq_left (by omega), Nat.add_sub_cancel_left]
    have third : keyAt (link m (r 3) (r 1) k) (next m + 16#64) k = keyAt m (r 1) k :=
      List.map_congr_left fun i mem => by
        have := List.mem_range.mp mem
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, own _ (by omega), node, ite_eq_right (by omega),
          ite_eq_right (by omega), Nat.add_sub_cancel_left]
    have missing : keyAt m (r 1) k ∉ l := fun mem => has (known.mpr (List.mem_toFinset.mpr mem))
    refine leads_wide (q := fun k => if k = 0 then r 3 else r k)
      (out := link m (r 3) (r 1) k) rfl
      (add.trans (by simp only [addKey, ite_eq_right has, size])) ready low
      (grows.le (by change _ ≤ 56 * _ - _; omega)) ⟨rfl, rfl, rfl, rfl, rfl⟩
      ⟨[(next m, 16 + k)], 56 * (l.length + 1), ?_, by omega, ?_, ?_, shown⟩
    · refine ⟨List.mem_append_left _ header, keyAt m (r 1) k :: l, ?_,
        List.nodup_cons.mpr ⟨missing, nodup⟩, (List.toFinset_cons ..).symm, rfl⟩
      rw [size, link, read_eight]
      refine ⟨first, third, ⟨⟨_, List.mem_append_right _ (.head _), fun _ => id⟩, ?_⟩, ?_⟩
      · intro x hit other
        obtain ⟨_, mem, _⟩ := (fresh x other).2.2.2 (used x hit).1
        cases mem
      · change Nodes (link m (r 3) (r 1) k) _ _ _
          (readLE (link m (r 3) (r 1) k) (next m + 8#64) 8) l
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

end BtcLean.Impl.ISA.X86.Chain.Model
