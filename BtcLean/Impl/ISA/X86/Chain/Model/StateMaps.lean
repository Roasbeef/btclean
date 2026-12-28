import BtcLean.Impl.ISA.RV64.Chain.Model.StateMaps
import BtcLean.Impl.ISA.X86.Chain.Go.StateLibrary
import BtcLean.Impl.ISA.X86.Chain.Model.Program

/-!
  # The maps with soft fork states in the simple program on x86-64

  The simple library uses the linked lists of the
  [program for RV64](../../../RV64/Chain/Model/StateMaps.lean).

  Checked claims:
  * `stateLibrary`: the simple library meets all contracts for these maps.
  * `state_range`: a range of the map has the state of each key.
-/

namespace BtcLean.Impl.ISA.X86.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64.Chain.Model
  (Entries Grows access entryNode first_part heap mapOf next part_offset states states_unique take
    take_byte take_grows view_changes)
open BtcLean.Impl.ISA.RV64.Go (Able Fresh StateView keyAt)
open BtcLean.Impl.ISA.Symbolic
open Go Wide

/-- The maps of the RV64 library, at canonical addresses. -/
def stateMaps : StateView where
  holds m p ms c := states.holds m p ms c ∧ ∀ s ∈ ms, Low s
  total _ := 48

variable {serve : Word → State → State} {m : Memory} {ms : List (Word × Nat)} {p a : Word}
  {l : List (List (BitVec 8) × Nat)}

/-- There is a range with the state of a key of the list. -/
theorem state_range (h : Entries m ms p a l) {key : List (BitVec 8)} {v : Nat}
    (look : (mapOf l).lookup key = some v) :
    ∃ b, (b, 1) ∈ ms ∧ readLE m b 1 = BitVec.ofNat 64 v := by
  induction l generalizing a with
  | nil => simp [mapOf] at look
  | cons e rest ih =>
    obtain ⟨-, -, cell, -, -, -, value, -, next⟩ := h
    have step : mapOf (e :: rest) = (mapOf rest).insert e.1 e.2 := rfl
    rw [step] at look
    by_cases eq : key = e.1
    · rw [eq, Finmap.lookup_insert] at look
      exact ⟨a + 40#64, cell, value.trans (by rw [Option.some.inj look])⟩
    · rw [Finmap.lookup_insert_of_ne _ eq] at look
      exact ih next look

/-- The key at RCX has a state in the map at RBX. -/
def Stated (s : State) : Prop := ∃ ms c, stateMaps.holds s.mem (s.regs 3) ms c ∧
  (c.lookup (keyAt s.mem (s.regs 1) 32)).isSome

/-- The canonical address `a` has the state of the key at RCX in the map at RBX. -/
def StateCell (s : State) (a : Word) : Prop := Low (a, 1) ∧ ∀ ms c,
  stateMaps.holds s.mem (s.regs 3) ms c →
    ∀ v ∈ c.lookup (keyAt s.mem (s.regs 1) 32), readLE s.mem a 1 = BitVec.ofNat 64 v

open Classical in
/-- `mapaccess2` looks for a key. -/
noncomputable def findState (s : State) : State :=
  back s (fun k => if k = 0 then Classical.epsilon (StateCell s) else
    if k = 3 then if Stated s then 1#64 else 0#64 else s.regs k) s.mem

/-- `mapassign` puts a new node in front and returns the address of its state. -/
def addState (s : State) : State :=
  back s (fun k => if k = 0 then next s.mem + 40#64 else s.regs k)
    (storeLE 8 (take s.mem 48 (entryNode s.mem (s.regs 3) (s.regs 1))) (s.regs 3) (next s.mem))

/-- There is a byte with the state. -/
theorem stateCell_exists (s : State) : ∃ a, StateCell s a := by
  by_cases found : Stated s
  · obtain ⟨ms, c, map, has⟩ := found
    obtain ⟨v, look⟩ := Option.isSome_iff_exists.mp has
    have map' := map
    obtain ⟨⟨-, l, entries, rfl⟩, low⟩ := map'
    obtain ⟨b, cell, value⟩ := state_range entries look
    refine ⟨b, low _ cell, fun ms' c' map' v' mem => ?_⟩
    rw [← states_unique map.1 map'.1, look] at mem
    rw [← Option.some.inj mem]
    exact value
  · exact ⟨0#64, low_small (by decide), fun ms c map v mem =>
      absurd ⟨ms, c, map, Option.isSome_iff_exists.mpr ⟨v, mem⟩⟩ found⟩

/-- The simple library meets the contracts for the maps with states. The same addresses also
serve other maps, which have other types. -/
theorem stateLibrary
    (find : ∀ s : State, s.regs 0 = statesType → serve 0x410de0#64 s = findState s)
    (add : ∀ s : State, s.regs 0 = statesType → serve 0x4110e0#64 s = addState s) :
    StateLibrary (program serve) stateMaps where
  mono _ _ _ := le_rfl
  same := by
    rintro m m' p ms c ⟨⟨header, l, entries, rfl⟩, low⟩ same
    refine ⟨⟨header, l, ?_, rfl⟩, low⟩
    rw [(same _ header).read .refl]
    exact entries.same (fun s mem _ => same s mem) fun _ => id
  find S r f m fs ms c type map ready _ := by
    have find := find ⟨0x410de0#64, r, f, m, fs⟩ type
    have cell := Classical.epsilon_spec (stateCell_exists ⟨0x410de0#64, r, f, m, fs⟩)
    have known : Stated ⟨0x410de0#64, r, f, m, fs⟩ ↔
        (c.lookup (keyAt m (r 1) 32)).isSome := by
      refine ⟨fun ⟨ms', c', map', has⟩ => ?_, fun has => ⟨ms, c, map, has⟩⟩
      rwa [states_unique map.1 map'.1]
    refine leads_back rfl find ready .refl ⟨rfl, rfl, rfl, rfl, rfl⟩ ?_
    refine ⟨⟨Nat.mod_one _, BitVec.isLt _, fun i lt => ⟨cell.1 _ (hits_offset lt), trivial⟩⟩,
      ?_, fun v mem => cell.2 ms c map v mem⟩
    simp only [known, Nat.reduceEqDiff, ite_true, ite_false]
    split <;> rfl
  assign S r f m fs ms c type map ready able far _ := by
    have add := add ⟨0x4110e0#64, r, f, m, fs⟩ type
    obtain ⟨⟨header, l, entries, rfl⟩, lows⟩ := map
    have room : 8 * ((48 + 7) / 8) ≤ heap.room m := ready.room
    have low s (mem : s ∈ (r 4 + 8#64, 24) :: ms) : Low s := by
      rcases List.mem_cons.mp mem with rfl | mem
      · exact low_of (ready.able _ (.head _))
      · exact low_of (able s mem)
    have live : ∀ s ∈ ms, ∀ x, Hits s x → heap.live m x := fun s mem x hit =>
      (ready.shown s (.tail _ mem) x hit).live
    let out := take m 48 (entryNode m (r 3) (r 1))
    have writes : Changes [(r 3, 8)] out (storeLE 8 out (r 3) (next m)) :=
      changes_store .refl (fun _ => id) (.head _) _
    have mine : ∀ s ∈ [(r 3, 8)], ∀ x, Hits s x → access.writable x ∧ ¬heap.records x := by
      rintro s (_ | ⟨_, mem⟩) x hit
      · exact ⟨(able _ header x hit).1.2, (able _ header x hit).2.1⟩
      · cases mem
    have grows : Grows (r 4) ((r 4 + 8#64, 24) :: ms) (48 + 0) m
        (storeLE 8 out (r 3) (next m)) :=
      (take_grows room).trans (.writes writes mine (by
        rintro s (_ | ⟨_, mem⟩) x hit _ off
        · exact outside_iff.mp off _ (.tail _ header) hit
        · cases mem))
    have fresh : ∀ s, Part s (next m, 48) →
        Fresh (program serve).base m (storeLE 8 out (r 3) (next m)) ms s := fun s part x hit => by
      have := take_fresh (serve := serve) (byte := entryNode m (r 3) (r 1)) (old := ms) room x
        (part x hit)
      refine ⟨this.1, this.2.1, ?_, this.2.2.2⟩
      change heap.live _ x
      rw [(view_changes writes fun s mem x hit => (mine s mem x hit).2).1]
      exact this.2.2.1
    have node : Part (next m, 40) (next m, 48) := first_part (by decide)
    have cell : Part (next m + 40#64, 1) (next m, 48) :=
      part_offset (a := next m) (i := 40) (j := 1) (n := 48) (by decide) (by decide)
    have wide : Low (next m, 48) := take_low room
    have apart : ∀ s, Part s (next m, 48) → ∀ t ∈ ms, Apart t s := fun s part t mem x one two => by
      obtain ⟨_, bad, _⟩ := (take_fresh (serve := serve) (byte := entryNode m (r 3) (r 1))
        (old := []) room x (part x two)).2.2.2 (live t mem x one)
      cases bad
    have old : ∀ s ∈ ms, ∀ x, Hits s x → ¬Hits (r 3, 8) x →
        storeLE 8 out (r 3) (next m) x = m x := fun s mem x hit off => by
      have safe : heap.Safe x m x := ⟨live s mem x hit, (able s mem x hit).2.1, .inr le_rfl⟩
      refine (writes x (outside_iff.mpr ?_)).trans
        ((take_grows (sp := x) (rs := []) room).kept x safe fun _ mem => by cases mem)
      simpa only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        using off
    have bytes : ∀ i < 48,
        storeLE 8 out (r 3) (next m) (next m + BitVec.ofNat 64 i) =
          entryNode m (r 3) (r 1) i := fun i lt => by
      have off : ¬Hits (r 3, 8) (next m + BitVec.ofNat 64 i) := fun other =>
        apart (next m, 48) .refl _ header _ other (hits_offset lt)
      refine (writes _ (outside_iff.mpr ?_)).trans (take_byte room lt)
      simpa only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        using off
    refine leads_wide (q := fun k => if k = 0 then next m + 40#64 else r k)
      (out := storeLE 8 out (r 3) (next m)) rfl add ready low
      (grows.le (by change _ ≤ 48; omega)) ⟨rfl, rfl, rfl, rfl, rfl⟩
      ⟨[(next m, 40)] ++ ms, ?_, ?_, ?_, ?_⟩
    · intro s mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact fresh _ cell
      rcases List.mem_cons.mp mem with rfl | mem
      · exact fresh _ node
      · refine fun x hit => ⟨(able s mem x hit).1, (able s mem x hit).2.1, ?_,
          fun _ => ⟨s, mem, hit⟩⟩
        exact grows.live x (live s mem x hit)
    · refine List.forall_mem_cons.mpr ⟨fun x one two => ?_, fun t mem x one two =>
        apart _ cell t mem x two one⟩
      have one : (x - (next m + 40#64)).toNat < 1 := one
      have two : (x - next m).toNat < 40 := two
      bv_omega
    · have whole : Owned access.readable access.writable 1 (next m, 48) :=
        RV64.Chain.Model.take_owned (m := m) 1 (by decide) room
      refine Low.owned (fun x hit => wide x (cell x hit))
        ⟨⟨Nat.mod_one _, BitVec.isLt _, fun _ _ => trivial⟩, BitVec.isLt _, fun i lt => ?_⟩
      obtain rfl : i = 0 := Nat.lt_one_iff.mp lt
      change access.writable (next m + 40#64 + 0#64)
      rw [BitVec.add_zero]
      exact whole.write.2 40 (show 40 < 48 by decide)
    · intro heap' v same value small
      have lows' : ∀ s ∈ (next m + 40#64, 1) :: (next m, 40) :: ms, Low s :=
        List.forall_mem_cons.mpr ⟨fun x hit => wide x (cell x hit),
          List.forall_mem_cons.mpr ⟨fun x hit => wide x (node x hit), lows⟩⟩
      refine ⟨⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ header),
        (keyAt m (r 1) 32, v) :: l, ?_, rfl⟩, lows'⟩
      have head : readLE heap' (r 3) 8 = next m := by
        rw [(same _ (.tail _ header)).read .refl]
        exact read_eight _ _ _
      have nonzero : next m ≠ 0#64 := fun zero => by
        have := take_fresh (serve := serve) (byte := entryNode m (r 3) (r 1)) (old := []) room
          (next m) (by simp [Hits])
        rw [zero] at this
        obtain ⟨_, bad, _⟩ := this.2.2.2 (heap.nil m)
        cases bad
      have kept := same _ (.head _)
      change Entries heap' _ (r 3) (readLE heap' (r 3) 8) _
      rw [head]
      refine ⟨nonzero, List.mem_cons_of_mem _ (.head _), .head _, apart _ node _ header,
        apart _ cell _ header, ?_, value, small, ?_⟩
      · change keyAt heap' (next m + 8#64) 32 = keyAt m (r 1) 32
        refine List.map_congr_left fun i mem => ?_
        have lt := List.mem_range.mp mem
        have at_ : next m + 8#64 + BitVec.ofNat 64 i = next m + BitVec.ofNat 64 (8 + i) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        rw [at_, kept _ (hits_offset (show 8 + i < 40 by omega)), bytes _ (by omega), entryNode,
          ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
      · have copied : readLE heap' (next m) 8 = readLE m (r 3) 8 := read_copied fun i lt => by
          rw [kept _ (hits_offset (show i < 40 by omega)), bytes _ (by omega), entryNode,
            ite_eq_left (by omega)]
        rw [copied]
        refine entries.same (fun s mem apart x hit => ?_) fun s mem =>
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem)
        rw [same s (.tail _ mem) x hit]
        exact old s mem x hit fun other => apart x other hit

end BtcLean.Impl.ISA.X86.Chain.Model
