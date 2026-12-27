import BtcLean.Impl.ISA.RV64.Chain.Go.BulkBarrier
import BtcLean.Impl.ISA.RV64.Chain.Go.StateLibrary
import BtcLean.Impl.ISA.RV64.Chain.Model.Links
import BtcLean.Impl.ISA.RV64.Chain.Model.Runtime
import BtcLean.Impl.ISA.RV64.Chain.Model.Sets

/-!
  # The maps with soft fork states in the simple program

  The runtime stores such a map in a hash table. The simple library uses a linked list. The
  first word of the header points to the first node. A node has the pointer to the next node,
  the key and the state. A new entry goes to the front and hides older entries with its key.

  Checked claims:
  * `stateLibrary`: the simple library meets all contracts for these maps.
  * `bulkBarrier`: it meets the contract of the write barrier for a whole object.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Symbolic
open Go Wide

/-- The list at `a` has these entries. No node meets the header at `p`. -/
def Entries (m : Memory) (ms : List (Word × Nat)) (p : Word) :
    Word → List (List (BitVec 8) × Nat) → Prop
  | a, [] => a = 0#64
  | a, e :: rest => a ≠ 0#64 ∧ (a, 40) ∈ ms ∧ (a + 40#64, 1) ∈ ms ∧ Apart (p, 8) (a, 40) ∧
      Apart (p, 8) (a + 40#64, 1) ∧ keyAt m (a + 8#64) 32 = e.1 ∧
      readLE m (a + 40#64) 1 = BitVec.ofNat 64 e.2 ∧ e.2 < 256 ∧
      Entries m ms p (readLE m a 8) rest

/-- The map of a list. The first entry of a key wins. -/
def mapOf (l : List (List (BitVec 8) × Nat)) : Finmap fun _ : List (BitVec 8) => Nat :=
  l.foldr (fun e c => c.insert e.1 e.2) ∅

/-- The maps of the simple library. -/
def states : StateView where
  holds m p ms c := (p, 8) ∈ ms ∧ ∃ l, Entries m ms p (readLE m p 8) l ∧ c = mapOf l
  total _ := 48

variable {serve : Word → State → State} {m m' : Memory} {ms ms' : List (Word × Nat)} {p a : Word}
  {l l' : List (List (BitVec 8) × Nat)} {c c' : Finmap fun _ : List (BitVec 8) => Nat}

/-- A list has one meaning. -/
theorem Entries.unique (h : Entries m ms p a l) (h' : Entries m ms' p a l') : l = l' := by
  induction l generalizing a l' with
  | nil =>
    cases l' with
    | nil => rfl
    | cons e rest => exact absurd h h'.1
  | cons e rest ih =>
    cases l' with
    | nil => exact absurd h' h.1
    | cons e' rest' =>
      obtain ⟨-, -, -, -, -, key, value, small, next⟩ := h
      obtain ⟨-, -, -, -, -, key', value', small', next'⟩ := h'
      have same : e.2 = e'.2 := by
        have := congrArg BitVec.toNat (value.symm.trans value')
        simp only [BitVec.toNat_ofNat] at this
        omega
      rw [ih next next', Prod.ext (key.symm.trans key') same]

/-- Only the ranges of the nodes matter. -/
theorem Entries.same (h : Entries m ms p a l) (same : ∀ s ∈ ms, Apart (p, 8) s → Same s m m')
    (sub : ∀ s ∈ ms, s ∈ ms') : Entries m' ms' p a l := by
  induction l generalizing a with
  | nil => exact h
  | cons e rest ih =>
    obtain ⟨some, node, cell, far, far', key, value, small, next⟩ := h
    have one := same _ node far
    refine ⟨some, sub _ node, sub _ cell, far, far', ?_, ?_, small, ?_⟩
    · rw [← key]
      refine List.map_congr_left fun i mem => one _ ?_
      have lt := List.mem_range.mp mem
      exact part_offset (a := a) (i := 8) (j := 32) (n := 40) (by decide) (by decide) _
        (hits_offset lt)
    · rw [(same _ cell far').read .refl]
      exact value
    · rw [one.read (first_part (a := a) (by decide))]
      exact ih next

/-- Two memories with the map give the same entries. -/
theorem states_unique (h : states.holds m p ms c) (h' : states.holds m p ms' c') : c = c' := by
  obtain ⟨-, l, one, rfl⟩ := h
  obtain ⟨-, l', two, rfl⟩ := h'
  rw [one.unique two]

/-- There is a cell with the state of a key of the map. -/
theorem state_cell (h : Entries m ms p a l) {key : List (BitVec 8)} {v : Nat}
    (look : (mapOf l).lookup key = some v) :
    ∃ b, readLE m b 1 = BitVec.ofNat 64 v := by
  induction l generalizing a with
  | nil => simp [mapOf] at look
  | cons e rest ih =>
    obtain ⟨-, -, -, -, -, -, value, -, next⟩ := h
    have step : mapOf (e :: rest) = (mapOf rest).insert e.1 e.2 := rfl
    rw [step] at look
    by_cases eq : key = e.1
    · rw [eq, Finmap.lookup_insert] at look
      exact ⟨a + 40#64, value.trans (by rw [Option.some.inj look])⟩
    · rw [Finmap.lookup_insert_of_ne _ eq] at look
      exact ih next look

/-- The key at X12 has a state in the map at X11. -/
def Stated (s : State) : Prop := ∃ ms c, states.holds s.mem (s.regs 11) ms c ∧
  (c.lookup (keyAt s.mem (s.regs 12) 32)).isSome

/-- The byte at `a` has the state of the key at X12 in the map at X11. -/
def StateCell (s : State) (a : Word) : Prop := ∀ ms c, states.holds s.mem (s.regs 11) ms c →
  ∀ v ∈ c.lookup (keyAt s.mem (s.regs 12) 32), readLE s.mem a 1 = BitVec.ofNat 64 v

open Classical in
/-- `mapaccess2` looks for a key. -/
noncomputable def findState (s : State) : State :=
  ⟨s.regs 1, fun k => if k = 10 then Classical.epsilon (StateCell s) else
    if k = 11 then if Stated s then 1#64 else 0#64 else s.regs k, s.mem⟩

/-- A new node: the pointer to the next node, the key and a zero. -/
def entryNode (m : Memory) (p key : Word) (i : Nat) : BitVec 8 :=
  if i < 8 then m (p + BitVec.ofNat 64 i) else
    if i < 40 then m (key + BitVec.ofNat 64 (i - 8)) else 0

/-- `mapassign` puts a new node in front and returns the address of its state. -/
def addState (s : State) : State :=
  ⟨s.regs 1, fun k => if k = 10 then next s.mem + 40#64 else s.regs k,
    storeLE 8 (take s.mem 48 (entryNode s.mem (s.regs 11) (s.regs 12))) (s.regs 11) (next s.mem)⟩

/-- There is a byte with the state. -/
theorem stateCell_exists (s : State) : ∃ a, StateCell s a := by
  by_cases found : Stated s
  · obtain ⟨ms, c, map, has⟩ := found
    obtain ⟨v, look⟩ := Option.isSome_iff_exists.mp has
    have map' := map
    obtain ⟨-, l, entries, rfl⟩ := map'
    obtain ⟨b, value⟩ := state_cell entries look
    refine ⟨b, fun ms' c' map' v' mem => ?_⟩
    rw [← states_unique map map', look] at mem
    rw [← Option.some.inj mem]
    exact value
  · exact ⟨0#64, fun ms c map v mem => absurd ⟨ms, c, map, Option.isSome_iff_exists.mpr ⟨v, mem⟩⟩
      found⟩

/-- The simple library meets the contract of the write barrier for a whole object. -/
theorem bulkBarrier (at_ : serve 0x2a870#64 = silent) : BulkBarrier (program serve) where
  note _ _ _ _ _ _ _ _ _ _ _ _ _ _ :=
    leads_serve at_ .refl (Grows.refl.returned rfl rfl trivial)

/-- The simple library meets the contracts for the maps with states. -/
theorem stateLibrary
    (find : ∀ s : State, s.regs 10 = statesType → serve 0x1d390#64 s = findState s)
    (add : ∀ s : State, s.regs 10 = statesType → serve 0x1d610#64 s = addState s) :
    StateLibrary (program serve) states where
  mono _ _ _ := le_rfl
  same := by
    rintro m m' p ms c ⟨header, l, entries, rfl⟩ same
    refine ⟨header, l, ?_, rfl⟩
    rw [(same _ header).read .refl]
    exact entries.same (fun s mem _ => same s mem) fun _ => id
  find S r m ms c type map ready _ := by
    have find := find ⟨0x1d390#64, r, m⟩ type
    refine leads_served find .refl (Grows.refl.returned rfl rfl ?_)
    have cell := Classical.epsilon_spec (stateCell_exists ⟨0x1d390#64, r, m⟩)
    have known : Stated ⟨0x1d390#64, r, m⟩ ↔ (c.lookup (keyAt m (r 12) 32)).isSome := by
      refine ⟨fun ⟨ms', c', map', has⟩ => ?_, fun has => ⟨ms, c, map, has⟩⟩
      rwa [states_unique map map']
    refine ⟨⟨Nat.mod_one _, BitVec.isLt _, fun _ _ => trivial⟩, ?_, ?_⟩
    · simp only [known, ite_true, Nat.reduceEqDiff, ite_false]
    · exact fun v mem => cell ms c map v mem
  assign S r m ms c type map ready able far _ := by
    have add := add ⟨0x1d610#64, r, m⟩ type
    obtain ⟨header, l, entries, rfl⟩ := map
    have room : 8 * ((48 + 7) / 8) ≤ heap.room m := ready.room
    have live : ∀ s ∈ ms, ∀ x, Hits s x → heap.live m x := fun s mem x hit =>
      (ready.shown s (.tail _ mem) x hit).live
    let out := take m 48 (entryNode m (r 11) (r 12))
    have writes : Changes [(r 11, 8)] out (storeLE 8 out (r 11) (next m)) :=
      changes_store .refl (fun _ => id) (.head _) _
    have mine : ∀ s ∈ [(r 11, 8)], ∀ x, Hits s x → access.writable x ∧ ¬heap.records x := by
      rintro s (_ | ⟨_, mem⟩) x hit
      · exact ⟨(able _ header x hit).1, (able _ header x hit).2.1⟩
      · cases mem
    have grows : Grows (r 2) ((r 2 + 8#64, 24) :: ms) (48 + 0) m
        (storeLE 8 out (r 11) (next m)) :=
      (take_grows room).trans (.writes writes mine (by
        rintro s (_ | ⟨_, mem⟩) x hit _ off
        · exact outside_iff.mp off _ (.tail _ header) hit
        · cases mem))
    have fresh : ∀ s, Part s (next m, 48) →
        Fresh (program serve) m (storeLE 8 out (r 11) (next m)) ms s := fun s part x hit => by
      have := take_fresh (serve := serve) (f := entryNode m (r 11) (r 12)) (old := ms) room x
        (part x hit)
      refine ⟨this.1, this.2.1, ?_, this.2.2.2⟩
      change heap.live _ x
      rw [(view_changes writes fun s mem x hit => (mine s mem x hit).2).1]
      exact this.2.2.1
    have node : Part (next m, 40) (next m, 48) := first_part (by decide)
    have cell : Part (next m + 40#64, 1) (next m, 48) :=
      part_offset (a := next m) (i := 40) (j := 1) (n := 48) (by decide) (by decide)
    have apart : ∀ s, Part s (next m, 48) → ∀ t ∈ ms, Apart t s := fun s part t mem x one two => by
      obtain ⟨_, bad, _⟩ := (take_fresh (serve := serve) (f := entryNode m (r 11) (r 12))
        (old := []) room x (part x two)).2.2.2 (live t mem x one)
      cases bad
    have old : ∀ s ∈ ms, ∀ x, Hits s x → ¬Hits (r 11, 8) x →
        storeLE 8 out (r 11) (next m) x = m x := fun s mem x hit off => by
      have safe : heap.Safe x m x := ⟨live s mem x hit, (able s mem x hit).2.1, .inr le_rfl⟩
      refine (writes x (outside_iff.mpr ?_)).trans
        ((take_grows (sp := x) (rs := []) room).kept x safe fun _ mem => by cases mem)
      simpa only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        using off
    have bytes : ∀ i < 48,
        storeLE 8 out (r 11) (next m) (next m + BitVec.ofNat 64 i) =
          entryNode m (r 11) (r 12) i := fun i lt => by
      have off : ¬Hits (r 11, 8) (next m + BitVec.ofNat 64 i) := fun other =>
        apart (next m, 48) .refl _ header _ other (hits_offset lt)
      refine (writes _ (outside_iff.mpr ?_)).trans (take_byte room lt)
      simpa only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        using off
    refine leads_served add ?_ ?_
    · exact grows.frozen
    refine (grows.le (by change _ ≤ 48; omega)).returned rfl rfl
      ⟨(next m, 40) :: ms, ?_, ?_, ?_, ?_⟩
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
        take_owned (m := m) 1 (by decide) room
      refine ⟨⟨Nat.mod_one _, BitVec.isLt _, fun _ _ => trivial⟩, BitVec.isLt _, fun i lt => ?_⟩
      obtain rfl : i = 0 := Nat.lt_one_iff.mp lt
      change access.writable (next m + 40#64 + 0#64)
      rw [BitVec.add_zero]
      exact whole.write.2 40 (show 40 < 48 by decide)
    · intro heap' v same value small
      refine ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ header), (keyAt m (r 12) 32, v) :: l,
        ?_, rfl⟩
      have head : readLE heap' (r 11) 8 = next m := by
        rw [(same _ (.tail _ header)).read .refl]
        exact read_eight _ _ _
      have nonzero : next m ≠ 0#64 := fun zero => by
        have := take_fresh (serve := serve) (f := entryNode m (r 11) (r 12)) (old := []) room
          (next m) (by simp [Hits])
        rw [zero] at this
        obtain ⟨_, bad, _⟩ := this.2.2.2 (heap.nil m)
        cases bad
      have kept := same _ (.head _)
      change Entries heap' _ (r 11) (readLE heap' (r 11) 8) _
      rw [head]
      refine ⟨nonzero, List.mem_cons_of_mem _ (.head _), .head _, apart _ node _ header,
        apart _ cell _ header, ?_, value, small, ?_⟩
      · change keyAt heap' (next m + 8#64) 32 = keyAt m (r 12) 32
        refine List.map_congr_left fun i mem => ?_
        have lt := List.mem_range.mp mem
        have at_ : next m + 8#64 + BitVec.ofNat 64 i = next m + BitVec.ofNat 64 (8 + i) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        rw [at_, kept _ (hits_offset (show 8 + i < 40 by omega)), bytes _ (by omega), entryNode,
          ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
      · have copied : readLE heap' (next m) 8 = readLE m (r 11) 8 := read_copied fun i lt => by
          rw [kept _ (hits_offset (show i < 40 by omega)), bytes _ (by omega), entryNode,
            ite_eq_left (by omega)]
        rw [copied]
        refine entries.same (fun s mem apart x hit => ?_) fun s mem =>
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem)
        rw [same s (.tail _ mem) x hit]
        exact old s mem x hit fun other => apart x other hit

end BtcLean.Impl.ISA.RV64.Chain.Model
