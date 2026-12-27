import BtcLean.Impl.ISA.RV64.Chain.Go.IndexLibrary
import BtcLean.Impl.ISA.RV64.Chain.Go.Slots
import BtcLean.Impl.ISA.RV64.Chain.Model.Links

/-!
  # The maps of btcd's block index in the simple program

  The runtime stores both maps in hash tables. The simple library uses linked
  lists. The map of the nodes has a header with two words. The first one points to
  the newest entry, and the second one is zero. A search without a result
  returns the address of this zero. The set of the changed nodes has a header
  with one word. An iterator has the address of the next entry in its first word.

  Checked claims:
  * `findIn_spec`: the search finds the value of the key.
  * `indexLibrary`: the simple library meets all contracts for the block index.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Symbolic
open Go Wide

/-- The value of the first entry with this key. It is zero if there is none. -/
def valueIn (m : Memory) : List Word → List (BitVec 8) → Word
  | [], _ => 0#64
  | a :: l, key => if keyAt m a 32 = key then readLE m (a + 40#64) 8 else valueIn m l key

/-- The keys of a set are the first words of its entries. -/
def keysIn (m : Memory) (l : List Word) : List Word := l.map fun a => readLE m a 8

/-- The maps of the simple library. -/
def indexMaps : IndexView where
  nodes m p ms f n := Shown access.readable 8 (p, 16) ∧ (∃ s ∈ ms, Part (p, 16) s) ∧
    readLE m (p + 8#64) 8 = 0#64 ∧
    ∃ l, Links m (Entry ms (p, 16)) (readLE m p 8) l ∧ l.length ≤ n ∧ f = valueIn m l
  marks m d hs K := d ≠ 0#64 ∧ Shown access.readable 8 (d, 8) ∧ (∃ s ∈ hs, Part (d, 8) s) ∧
    ∃ l, Links m (Entry hs (d, 8)) (readLE m d 8) l ∧ K = (keysIn m l).toFinset
  visits m a hs todo := ∃ l, Links m (Entry hs (0#64, 0)) (readLE m a 8) l ∧ todo = keysIn m l
  total _ := 48
  fails := False

/-- The value of the key at X12 in the map at X11 is at the address `a`. -/
def Finds (s : State) (a : Word) : Prop := Shown access.readable 8 (a, 8) ∧
  ∀ ms f n, indexMaps.nodes s.mem (s.regs 11) ms f n →
    readLE s.mem a 8 = f (keyAt s.mem (s.regs 12) 32)

open Classical in
/-- `mapaccess1` looks for a key. -/
noncomputable def findIn (s : State) : State :=
  ⟨s.regs 1, fun k => if k = 10 then Classical.epsilon (Finds s) else s.regs k, s.mem⟩

/-- `mapassign` adds a key and returns the address of its value. -/
def addIn (s : State) : State :=
  ⟨s.regs 1, fun k => if k = 10 then next s.mem + 40#64 else s.regs k,
    push s.mem (s.regs 11) fun i => s.mem (s.regs 12 + BitVec.ofNat 64 i)⟩

/-- `mapassign_fast64ptr` adds a word to a set. -/
def markIn (s : State) : State :=
  ⟨s.regs 1, fun k => if k = 10 then s.regs 11 else s.regs k,
    push s.mem (s.regs 11) fun i => (s.regs 12).extractLsb' (8 * i) 8⟩

/-- `makemap_small` makes an empty set. -/
def smallMap (s : State) : State :=
  ⟨s.regs 1, fun k => if k = 10 then next s.mem else s.regs k, take s.mem 8 fun _ => 0⟩

/-- `mapIterStart` starts with the first entry. -/
def startIn (s : State) : State :=
  ⟨s.regs 1, s.regs, storeLE 8 s.mem (s.regs 12) (readLE s.mem (s.regs 11) 8)⟩

/-- `mapIterNext` goes on to the next entry. -/
def nextIn (s : State) : State :=
  ⟨s.regs 1, s.regs,
    storeLE 8 s.mem (s.regs 10) (readLE s.mem (readLE s.mem (s.regs 10) 8 + 32#64) 8)⟩

variable {serve : Word → State → State} {m m' : Memory} {ms ms' hs : List (Word × Nat)}
  {q : Word × Nat} {a p : Word} {l : List Word} {key : List (BitVec 8)} {n : Nat}
  {f : List (BitVec 8) → Word} {S : Given} {r : Nat → Word} {depth cost : Nat}

/-- Memories that agree on the entries agree on the values. -/
theorem valueIn_same (same : ∀ x ∈ l, Same (x, 48) m m') :
    valueIn m' l key = valueIn m l key := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨one, all⟩ := List.forall_mem_cons.mp same
    rw [valueIn, valueIn, key_same one,
      one.read (part_at (i := 40) (j := 8) (by decide) (by decide)), ih all]

/-- An unchanged object has an unchanged first word. -/
theorem first_same (same : Same (a, n) m m') (le : 8 ≤ n) : readLE m' a 8 = readLE m a 8 :=
  same.read (first_part le)

/-- They agree on the keys of a set. -/
theorem keysIn_same (same : ∀ x ∈ l, Same (x, 48) m m') : keysIn m' l = keysIn m l :=
  List.map_congr_left fun x mem => first_same (same x mem) (by decide)

/-- They agree on the list. -/
theorem Links.ranges (h : Links m (Entry ms q) a l) (same : ∀ s ∈ ms, Same s m m')
    (sub : ∀ s ∈ ms, s ∈ ms') : Links m' (Entry ms' q) a l :=
  h.same fun _ one => ⟨one.wider sub, one.same same⟩

/-- There is an address with the value. -/
theorem valueIn_at (zero : Shown access.readable 8 (p, 8) ∧ readLE m p 8 = 0#64)
    (all : ∀ x ∈ l, Entry ms q x) :
    ∃ a, Shown access.readable 8 (a, 8) ∧ readLE m a 8 = valueIn m l key := by
  induction l with
  | nil => exact ⟨p, zero⟩
  | cons a l ih =>
    obtain ⟨one, all⟩ := List.forall_mem_cons.mp all
    by_cases eq : keyAt m a 32 = key
    · exact ⟨a + 40#64, word_shown (k := 5) (n := 6) one.shown (by decide),
        (ite_eq_left eq).symm⟩
    · obtain ⟨b, shown, value⟩ := ih all
      exact ⟨b, shown, value.trans (ite_eq_right eq).symm⟩

/-- The search finds the value of the key. -/
theorem findIn_spec (s : State) (map : indexMaps.nodes s.mem (s.regs 11) ms f n) :
    Finds s (Classical.epsilon (Finds s)) := by
  refine Classical.epsilon_spec (p := Finds s) ?_
  obtain ⟨shown, _, zero, l, links, _, rfl⟩ := map
  obtain ⟨a, shown', value⟩ := valueIn_at (key := keyAt s.mem (s.regs 12) 32)
    ⟨word_shown (k := 1) (n := 2) shown (by decide), zero⟩ links.all
  refine ⟨a, shown', fun ms' f' n' map => ?_⟩
  obtain ⟨_, _, _, l', links', _, rfl⟩ := map
  rw [value, links.unique links']

/-- The ranges of a map are in use, and the library may write them. -/
theorem used_ranges {rs : List (Word × Nat)} (sub : ∀ s ∈ hs, s ∈ ms)
    (ready : Ready (program serve) S r m rs ms depth cost)
    (able : ∀ s ∈ hs, Able (program serve) S s) (s : Word × Nat) (mem : s ∈ hs) (x : Word)
    (hit : Hits s x) : heap.live m x ∧ ¬heap.records x ∧ access.writable x :=
  ⟨(ready.shown s (sub s mem) x hit).live, (ready.shown s (sub s mem) x hit).user,
    (able s mem x hit).1⟩

/-- The simple library meets the contracts for the block index. -/
theorem indexLibrary (find : ∀ s : State, s.regs 10 = nodesType → serve 0x1d118#64 s = findIn s)
    (add : ∀ s : State, s.regs 10 = nodesType → serve 0x1d610#64 s = addIn s)
    (mark : serve 0x1ea78#64 = markIn) (small : serve 0x7a688#64 = smallMap)
    (start : serve 0x2a218#64 = startIn) (next : serve 0x2a260#64 = nextIn) :
    IndexLibrary (program serve) indexMaps where
  mono _ _ _ := le_rfl
  nodes_same := by
    rintro m m' p ms f n ⟨shown, ⟨s, mem, part⟩, zero, l, links, few, rfl⟩ same
    have header : Same (p, 16) m m' := fun x hit => same s mem x (part x hit)
    refine ⟨shown, ⟨s, mem, part⟩, ?_, l, ?_, few, funext fun _ =>
      (valueIn_same fun x mem => (links.all x mem).same same).symm⟩
    · rw [header.read (part_at (i := 8) (j := 8) (by decide) (by decide))]
      exact zero
    · rw [first_same header (by decide)]
      exact links.ranges same fun _ => id
  marks_same := by
    rintro m m' d hs K ⟨some, shown, ⟨s, mem, part⟩, l, links, rfl⟩ same
    refine ⟨some, shown, ⟨s, mem, part⟩, l, ?_,
      by rw [keysIn_same fun x mem => (links.all x mem).same same]⟩
    rw [read_agree fun x hit => same s mem x (part x hit)]
    exact links.ranges same fun _ => id
  visits_same := by
    rintro m m' a hs todo ⟨l, links, rfl⟩ own same
    refine ⟨l, ?_, (keysIn_same fun x mem => (links.all x mem).same same).symm⟩
    rw [first_same own (by decide)]
    exact links.ranges same fun _ => id
  count := by
    rintro m d hs K ⟨some, shown, part, l, links, rfl⟩
    refine ⟨some, shown, part, ?_⟩
    cases l with
    | nil => exact ⟨fun _ => rfl, fun _ => links⟩
    | cons a l =>
      refine ⟨fun zero => absurd (links.1.symm.trans zero) links.2.1, fun none => ?_⟩
      simp [keysIn] at none
  key := by
    rintro m a hs todo ⟨l, links, rfl⟩
    cases l with
    | nil => exact links
    | cons x l =>
      obtain ⟨at_, some, one, _⟩ := links
      dsimp only [keysIn, List.map_cons]
      rw [at_]
      exact ⟨some, words_shown (i := 1) (n := 6) one.shown (by decide), rfl⟩
  find S r m ms f n type map ready _ := by
    obtain ⟨shown, value⟩ := findIn_spec ⟨0x1d118#64, r, m⟩ map
    exact leads_served (find _ type) .refl (Grows.refl.returned rfl rfl ⟨shown, value ms f n map⟩)
  assign S r m ms f n type map ready able apart _ := by
    obtain ⟨shown, ⟨t, mem, part⟩, zero, l, links, few, rfl⟩ := map
    have room : 48 ≤ heap.room m := ready.room
    have used := used_ranges (fun _ => .tail _) ready able
    have wide (x : Word) (hit : Hits (r 11, 16) x) := (used t mem x (part x hit)).1
    have narrow : Part (r 11, 8) (r 11, 16) := first_part (by decide)
    have header : Header m (r 11) := fun x hit => used t mem x (part x (narrow x hit))
    generalize out_ : push m (r 11) (fun i => m (r 12 + BitVec.ofNat 64 i)) = out
    have fresh old : Fresh (program serve) m out old (Model.next m, 48) :=
      out_ ▸ push_fresh room header
    have inner : Part (Model.next m + 40#64, 8) (Model.next m, 48) :=
      part_at (i := 40) (by decide) (by decide)
    have front : Part (Model.next m, 40) (Model.next m, 48) := first_part (by decide)
    have grows : Grows (r 2) ((r 2 + 8#64, 24) :: ms) 48 m out :=
      out_ ▸ push_grows room header ⟨t, .tail _ mem, fun x hit => part x (narrow x hit)⟩
    have owned := take_owned (n := 48) 8 rfl room
    refine leads_served (add _ type) (by rw [addIn]; dsimp only; rw [out_]; exact grows.frozen) ?_
    rw [addIn]
    dsimp only
    rw [out_]
    refine grows.returned rfl rfl
      ⟨(Model.next m, 40) :: ms, ?_, ?_, ?_, fun heap' w same value => ?_⟩
    · refine List.forall_mem_cons.mpr ⟨fun x hit => fresh ms x (inner x hit),
        List.forall_mem_cons.mpr ⟨fun x hit => fresh ms x (front x hit), fun s mem x hit => ?_⟩⟩
      obtain ⟨live, plain, write⟩ := used s mem x hit
      exact ⟨write, plain, grows.live x live, fun _ => ⟨s, mem, hit⟩⟩
    · refine away_cons (fun x one two => ?_) fun s mem x one two => ?_
      · have one : (x - (Model.next m + 40#64)).toNat < 8 := one
        have two : (x - Model.next m).toNat < 40 := two
        bv_omega
      · obtain ⟨_, mem, _⟩ := (fresh [] x (inner x one)).2.2.2 (used s mem x two).1
        cases mem
    · exact word_owned (i := 5) (n := 6) owned (by decide)
    · have here : Same (r 11, 16) out heap' := fun x hit => same t (.tail _ mem) x (part x hit)
      have second : readLE out (Model.next m + 32#64) 8 = readLE m (r 11) 8 :=
        out_ ▸ push_second room header
      have key : keyAt out (Model.next m) 32 = keyAt m (r 12) 32 := out_ ▸ push_key room header
      have both : Same (Model.next m, 40) out heap' := same _ (.head _)
      have old x (one : Entry ms (r 11, 16) x) : Same (x, 48) m heap' := fun y hit => by
        obtain ⟨s, own, at_⟩ := one.inside hit
        refine (same s (.tail _ own) y at_).trans ?_
        exact out_ ▸ push_same room (by decide)
          (fun s mem x hit => ⟨(used s mem x hit).1, (used s mem x hit).2.1⟩) one y hit
      refine ⟨shown, ⟨t, .tail _ (.tail _ mem), part⟩, ?_, Model.next m :: l,
        ⟨?_, next_some, ?_, ?_⟩, Nat.succ_le_succ few, ?_⟩
      · rw [here.read (part_at (i := 8) (j := 8) (by decide) (by decide)), ← zero]
        refine read_agree fun x hit => ?_
        have wide' := used t mem x (part x (part_at (i := 8) (by decide) (by decide) x hit))
        refine out_ ▸ push_old room wide'.1 wide'.2.1 fun other => ?_
        have hit : (x - (r 11 + 8#64)).toNat < 8 := hit
        have other : (x - r 11).toNat < 8 := other
        bv_omega
      · rw [first_same here (by decide), ← out_, push_first]
      · exact push_entry room wide ⟨_, .tail _ (.head _), fun _ => id⟩ ⟨_, .head _, fun _ => id⟩
      · rw [both.read (part_at (i := 32) (j := 8) (by decide) (by decide)), second]
        exact links.same fun x one => ⟨one.wider fun _ mem => .tail _ (.tail _ mem), old x one⟩
      · funext k
        have key' : keyAt heap' (Model.next m) 32 = keyAt m (r 12) 32 := by
          rw [← key]
          exact List.map_congr_left fun i mem => by
            have := List.mem_range.mp mem
            exact both _ (hits_offset (by omega))
        have value : readLE heap' (Model.next m + 40#64) 8 = w := value
        rw [valueIn, key', value, valueIn_same fun x mem => old x (links.all x mem),
          Function.update_apply]
        exact if_congr eq_comm rfl rfl
  mark S r m hs K type map ready able := by
    obtain ⟨some, shown, ⟨t, mem, part⟩, l, links, rfl⟩ := map
    have room : 48 ≤ heap.room m := ready.room
    have used := used_ranges (fun _ => id) ready able
    have header : Header m (r 11) := fun x hit => used t mem x (part x hit)
    generalize out_ : push m (r 11) (fun i => (r 12).extractLsb' (8 * i) 8) = out
    have fresh : Fresh (program serve) m out hs (Model.next m, 48) := out_ ▸ push_fresh room header
    have old x (one : Entry hs (r 11, 8) x) : Same (x, 48) m out := out_ ▸ push_same room le_rfl
      (fun s mem x hit => ⟨(used s mem x hit).1, (used s mem x hit).2.1⟩) one
    have grows : Grows (r 2) ((r 2 + 8#64, 24) :: hs) 48 m out :=
      out_ ▸ push_grows room header ⟨t, .tail _ mem, part⟩
    refine leads_serve mark (by rw [markIn]; dsimp only; rw [out_]; exact grows.frozen) ?_
    rw [markIn]
    dsimp only
    rw [out_]
    refine grows.returned rfl rfl ⟨⟨Nat.mod_one _, (r 11).isLt, fun _ _ => trivial⟩,
      (Model.next m, 48) :: hs, List.forall_mem_cons.mpr ⟨fresh, fun s mem x hit => ?_⟩, some,
      shown, ⟨t, .tail _ mem, part⟩, Model.next m :: l, ⟨?_, next_some, ?_, ?_⟩, ?_⟩
    · obtain ⟨live, plain, write⟩ := used s mem x hit
      exact ⟨write, plain, grows.live x live, fun _ => ⟨s, mem, hit⟩⟩
    · rw [← out_, push_first]
    · exact push_entry room (fun x hit => (header x hit).1)
        ⟨_, .head _, first_part (by decide)⟩
        ⟨_, .head _, part_at (i := 40) (by decide) (by decide)⟩
    · rw [← out_, push_second room header, out_]
      exact links.same fun x one => ⟨one.wider fun _ => .tail _, old x one⟩
    · change _ = (readLE out (Model.next m) 8 :: keysIn out l).toFinset
      rw [keysIn_same fun x mem => old x (links.all x mem), List.toFinset_cons, ← out_,
        push_word room header]
  small S r m ready := by
    have room : 8 * ((8 + 7) / 8) ≤ heap.room m := by
      have : 0x10000 ≤ heap.room m := ready.room
      omega
    generalize out_ : take m 8 (fun _ => 0) = out
    have zero : readLE out (Model.next m) 8 = 0#64 := by
      have : readLE out (Model.next m) 8 = readLE (fun _ => 0) 0 8 :=
        read_copied fun i lt => out_ ▸ take_byte room lt
      exact this.trans (by decide)
    have grows : Grows (r 2) [] 0x10000 m out := out_ ▸ (take_grows room).le (by decide)
    refine leads_serve small (by rw [smallMap]; dsimp only; rw [out_]; exact grows.frozen) ?_
    rw [smallMap]
    dsimp only
    rw [out_]
    exact grows.returned rfl rfl ⟨[(Model.next m, 8)],
      List.forall_mem_singleton.mpr (out_ ▸ take_fresh room), next_some,
      (take_owned (n := 8) 8 rfl room).toShown, ⟨_, .head _, fun _ => id⟩, [], zero, rfl⟩
  start S r m hs K type map ready own zeros := by
    obtain ⟨some, shown, ⟨t, mem, part⟩, l, links, rfl⟩ := map
    have writes : Changes [(r 12, 96)] m (storeLE 8 m (r 12) (readLE m (r 11) 8)) :=
      changes_store .refl (first_part (by decide)) (.head _) _
    have grows : Grows (r 2) [(r 2 + 8#64, 24), (r 12, 96)] 0 m
        (storeLE 8 m (r 12) (readLE m (r 11) 8)) :=
      .stores writes (fun s mem => ready.able s (.tail _ mem)) fun s mem => .tail _ mem
    have same s (mem : s ∈ hs) : Same s m (storeLE 8 m (r 12) (readLE m (r 11) 8)) :=
      same_changes same_refl writes (away_cons (fun x one two =>
        ready.separate.2.1 s mem x two one) away_nil)
    refine leads_serve start grows.frozen (grows.returned rfl rfl ⟨keysIn m l, fun x mem =>
      List.mem_toFinset.mpr mem, l, ?_, ?_⟩)
    · rw [read_eight]
      exact links.same fun x one => ⟨{ one with off := apart_empty _ _ }, one.same same⟩
    · exact (keysIn_same fun x mem => (links.all x mem).same same).symm
  next S r m hs x todo map ready own := by
    obtain ⟨l, links, eq⟩ := map
    cases l with
    | nil => cases eq
    | cons a l =>
      obtain ⟨at_, some, one, links⟩ := links
      obtain ⟨-, rfl⟩ := List.cons.inj eq
      have at_ : readLE m (r 10) 8 = a := at_
      have writes : Changes [(r 10, 96)] m (storeLE 8 m (r 10) (readLE m (a + 32#64) 8)) :=
        changes_store .refl (first_part (by decide)) (.head _) _
      have grows : Grows (r 2) [(r 2 + 8#64, 8), (r 10, 96)] 0 m
          (storeLE 8 m (r 10) (readLE m (a + 32#64) 8)) :=
        .stores writes (fun s mem => ready.able s (.tail _ mem)) fun s mem => .tail _ mem
      have same s (mem : s ∈ hs) : Same s m (storeLE 8 m (r 10) (readLE m (a + 32#64) 8)) :=
        same_changes same_refl writes (away_cons (fun x one two =>
          ready.separate.2.1 s mem x two one) away_nil)
      refine leads_serve next (by rw [nextIn]; dsimp only; rw [at_]; exact grows.frozen) ?_
      rw [nextIn]
      dsimp only
      rw [at_]
      refine grows.returned rfl rfl ⟨l, ?_, ?_⟩
      · rw [read_eight]
        exact links.ranges same fun _ => id
      · exact (keysIn_same fun x mem => (links.all x mem).same same).symm

end BtcLean.Impl.ISA.RV64.Chain.Model
