import BtcLean.Impl.ISA.RV64.Chain.Model.IndexMaps
import BtcLean.Impl.ISA.X86.Chain.Go.IndexLibrary
import BtcLean.Impl.ISA.X86.Chain.Model.Runtime

/-!
  # The maps of btcd's block index in the simple program on x86-64

  The simple library uses the linked lists of the
  [program for RV64](../../../RV64/Chain/Model/IndexMaps.lean). All ranges of a
  map have canonical addresses.

  Checked claims:
  * `findIn_spec`: the search finds the value of the key.
  * `indexLibrary`: the simple library meets all contracts for the block index.
-/

namespace BtcLean.Impl.ISA.X86.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64.Chain.Model (access heap Grows next take Links Entry Header push
  push_grows push_fresh push_second push_key push_same push_old push_first push_entry push_word
  next_some first_part part_at key_same first_same valueIn valueIn_same keysIn keysIn_same
  take_grows take_byte)
open BtcLean.Impl.ISA.RV64.Go (Able Fresh Given IndexView keyAt word_shown word_owned)
open BtcLean.Impl.ISA.Symbolic
open Go Wide

/-- The maps of the simple library. -/
def indexMaps : IndexView where
  nodes m p ms f n := RV64.Chain.Model.indexMaps.nodes m p ms f n ∧ ∀ s ∈ ms, Low s
  marks m d hs K := RV64.Chain.Model.indexMaps.marks m d hs K ∧ ∀ s ∈ hs, Low s
  visits m a hs todo := RV64.Chain.Model.indexMaps.visits m a hs todo ∧ ∀ s ∈ hs, Low s
  total _ := 48
  fails := False

/-- The value of the key at RCX in the map at RBX is at the address `a`. -/
def Finds (s : State) (a : Word) : Prop := Shown (reads access) 8 (a, 8) ∧
  ∀ ms f n, indexMaps.nodes s.mem (s.regs 3) ms f n →
    readLE s.mem a 8 = f (keyAt s.mem (s.regs 1) 32)

open Classical in
/-- `mapaccess1` looks for a key. -/
noncomputable def findIn (s : State) : State :=
  back s (fun k => if k = 0 then Classical.epsilon (Finds s) else s.regs k) s.mem

/-- `mapassign` adds a key and returns the address of its value. -/
def addIn (s : State) : State :=
  back s (fun k => if k = 0 then next s.mem + 40#64 else s.regs k)
    (push s.mem (s.regs 3) fun i => s.mem (s.regs 1 + BitVec.ofNat 64 i))

/-- `mapassign_fast64ptr` adds a word to a set. -/
def markIn (s : State) : State :=
  back s (fun k => if k = 0 then s.regs 3 else s.regs k)
    (push s.mem (s.regs 3) fun i => (s.regs 1).extractLsb' (8 * i) 8)

/-- `makemap_small` makes an empty set. -/
def smallMap (s : State) : State :=
  back s (fun k => if k = 0 then next s.mem else s.regs k) (take s.mem 8 fun _ => 0)

/-- `mapIterStart` starts with the first entry. -/
def startIn (s : State) : State :=
  back s s.regs (storeLE 8 s.mem (s.regs 1) (readLE s.mem (s.regs 3) 8))

/-- `mapIterNext` goes on to the next entry. -/
def nextIn (s : State) : State :=
  back s s.regs
    (storeLE 8 s.mem (s.regs 0) (readLE s.mem (readLE s.mem (s.regs 0) 8 + 32#64) 8))

variable {serve : Word → State → State} {m m' : Memory} {ms ms' hs : List (Word × Nat)}
  {q s : Word × Nat} {a p : Word} {l : List Word} {key : List (BitVec 8)} {n : Nat}
  {f : List (BitVec 8) → Word} {S : Given} {r : Nat → Word} {depth cost : Nat}

/-- A part of a range of canonical addresses. -/
theorem Low.part (low : Low s) (part : Part q s) : Low q := fun x hit => low x (part x hit)

/-- An entry has canonical addresses. -/
theorem entry_low (h : Entry ms q a) (low : ∀ s ∈ ms, Low s) : Low (a, 48) := fun x hit => by
  obtain ⟨s, mem, own⟩ := h.inside hit
  exact low s mem x own

/-- There is an address with the value. -/
theorem valueIn_at (zero : Shown (reads access) 8 (p, 8) ∧ readLE m p 8 = 0#64)
    (all : ∀ x ∈ l, Entry ms q x) (low : ∀ s ∈ ms, Low s) :
    ∃ a, Shown (reads access) 8 (a, 8) ∧ readLE m a 8 = valueIn m l key := by
  induction l with
  | nil => exact ⟨p, zero⟩
  | cons a l ih =>
    obtain ⟨one, all⟩ := List.forall_mem_cons.mp all
    by_cases eq : keyAt m a 32 = key
    · exact ⟨a + 40#64, word_shown (k := 5) (n := 6) ((entry_low one low).shown one.shown)
        (by decide), (ite_eq_left eq).symm⟩
    · obtain ⟨b, shown, value⟩ := ih all
      exact ⟨b, shown, value.trans (ite_eq_right eq).symm⟩

/-- The search finds the value of the key. -/
theorem findIn_spec (s : State) (map : indexMaps.nodes s.mem (s.regs 3) ms f n) :
    Finds s (Classical.epsilon (Finds s)) := by
  refine Classical.epsilon_spec (p := Finds s) ?_
  obtain ⟨⟨shown, ⟨t, mem, part⟩, zero, l, links, _, rfl⟩, low⟩ := map
  obtain ⟨a, shown', value⟩ := valueIn_at (key := keyAt s.mem (s.regs 1) 32)
    ⟨word_shown (k := 1) (n := 2) (((low t mem).part part).shown shown) (by decide), zero⟩
    links.all low
  refine ⟨a, shown', fun ms' f' n' map => ?_⟩
  obtain ⟨⟨_, _, _, l', links', _, rfl⟩, _⟩ := map
  rw [value, links.unique links']

/-- The ranges of a map are in use, and the library may write them. -/
theorem used_ranges {rs : List (Word × Nat)} (sub : ∀ s ∈ hs, s ∈ ms)
    (ready : Ready (program serve) S r m rs ms depth cost)
    (able : ∀ s ∈ hs, Able (program serve).base S s) (s : Word × Nat) (mem : s ∈ hs) (x : Word)
    (hit : Hits s x) : heap.live m x ∧ ¬heap.records x ∧ access.writable x :=
  ⟨(ready.shown s (sub s mem) x hit).live, (ready.shown s (sub s mem) x hit).user,
    (able s mem x hit).1.2⟩

/-- The program may use a new entry. -/
private theorem fresh_entry {g : Nat → BitVec 8} {old : List (Word × Nat)}
    (room : 48 ≤ heap.room m) (header : Header m p) :
    Fresh (program serve).base m (push m p g) old (next m, 48) :=
  (take_low (n := 48) room).fresh (push_fresh (serve := fun _ t => t) room header)

/-- The simple library meets the contracts for the block index. The same address also
serves the sets, which have other types. -/
theorem indexLibrary (find : serve 0x410b20#64 = findIn)
    (add : ∀ s : State, s.regs 0 = nodesType → serve 0x4110e0#64 s = addIn s)
    (mark : serve 0x4126a0#64 = markIn) (small : serve 0x486580#64 = smallMap)
    (start : serve 0x422300#64 = startIn) (next : serve 0x422360#64 = nextIn) :
    IndexLibrary (program serve) indexMaps where
  mono _ _ _ := le_rfl
  nodes_same := by
    rintro m m' p ms f n ⟨⟨shown, ⟨s, mem, part⟩, zero, l, links, few, rfl⟩, low⟩ same
    have header : Same (p, 16) m m' := fun x hit => same s mem x (part x hit)
    refine ⟨⟨shown, ⟨s, mem, part⟩, ?_, l, ?_, few, funext fun _ =>
      (valueIn_same fun x mem => (links.all x mem).same same).symm⟩, low⟩
    · rw [header.read (part_at (i := 8) (j := 8) (by decide) (by decide))]
      exact zero
    · rw [first_same header (by decide)]
      exact links.ranges same fun _ => id
  marks_same := by
    rintro m m' d hs K ⟨⟨some, shown, ⟨s, mem, part⟩, l, links, rfl⟩, low⟩ same
    refine ⟨⟨some, shown, ⟨s, mem, part⟩, l, ?_,
      by rw [keysIn_same fun x mem => (links.all x mem).same same]⟩, low⟩
    rw [read_agree fun x hit => same s mem x (part x hit)]
    exact links.ranges same fun _ => id
  visits_same := by
    rintro m m' a hs todo ⟨⟨l, links, rfl⟩, low⟩ own same
    refine ⟨⟨l, ?_, (keysIn_same fun x mem => (links.all x mem).same same).symm⟩, low⟩
    rw [first_same own (by decide)]
    exact links.ranges same fun _ => id
  count := by
    rintro m d hs K ⟨⟨some, shown, ⟨s, mem, part⟩, l, links, rfl⟩, low⟩
    refine ⟨some, ((low s mem).part part).shown shown, ⟨s, mem, part⟩, ?_⟩
    cases l with
    | nil => exact ⟨fun _ => rfl, fun _ => links⟩
    | cons a l =>
      refine ⟨fun zero => absurd (links.1.symm.trans zero) links.2.1, fun none => ?_⟩
      simp [keysIn] at none
  key := by
    rintro m a hs todo ⟨⟨l, links, rfl⟩, low⟩
    cases l with
    | nil => exact links
    | cons x l =>
      obtain ⟨at_, some, one, _⟩ := links
      dsimp only [keysIn, List.map_cons]
      rw [at_]
      exact ⟨some, RV64.Go.words_shown (i := 1) (n := 6)
        ((entry_low one low).shown one.shown) (by decide), rfl⟩
  find S r f' m fs ms f n type map ready _ := by
    obtain ⟨shown, value⟩ := findIn_spec ⟨0x410b20#64, r, f', m, fs⟩ map
    exact leads_back find rfl ready .refl ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨shown, value ms f n map⟩
  assign S r f' m fs ms f n type map ready able apart _ := by
    obtain ⟨⟨shown, ⟨t, mem, part⟩, zero, l, links, few, rfl⟩, low⟩ := map
    have room : 48 ≤ heap.room m := ready.room
    have used := used_ranges (fun _ => .tail _) ready able
    have wide (x : Word) (hit : Hits (r 3, 16) x) := (used t mem x (part x hit)).1
    have narrow : Part (r 3, 8) (r 3, 16) := first_part (by decide)
    have header : Header m (r 3) := fun x hit => used t mem x (part x (narrow x hit))
    generalize out_ : push m (r 3) (fun i => m (r 1 + BitVec.ofNat 64 i)) = out
    have fresh old : Fresh (program serve).base m out old (RV64.Chain.Model.next m, 48) :=
      out_ ▸ fresh_entry room header
    have inner : Part (RV64.Chain.Model.next m + 40#64, 8) (RV64.Chain.Model.next m, 48) :=
      part_at (i := 40) (by decide) (by decide)
    have front : Part (RV64.Chain.Model.next m, 40) (RV64.Chain.Model.next m, 48) :=
      first_part (by decide)
    have grows : Grows (r 4) ((r 4 + 8#64, 24) :: ms) 48 m out :=
      out_ ▸ push_grows room header ⟨t, .tail _ mem, fun x hit => part x (narrow x hit)⟩
    have owned := take_owned (n := 48) 8 rfl room
    have low' := take_low (n := 48) room
    refine leads_wide (out := out) (q := fun k => if k = 0 then
        RV64.Chain.Model.next m + 40#64 else r k) rfl
      ((add _ type).trans (by rw [addIn]; dsimp only; rw [out_])) ready (List.forall_mem_cons.mpr
        ⟨low_of (ready.able _ (.head _)), low⟩) grows ⟨rfl, rfl, rfl, rfl, rfl⟩
      ⟨(RV64.Chain.Model.next m, 40) :: ms, ?_, ?_, ?_, fun heap' w same value => ?_⟩
    · refine List.forall_mem_cons.mpr ⟨fun x hit => fresh ms x (inner x hit),
        List.forall_mem_cons.mpr ⟨fun x hit => fresh ms x (front x hit), fun s mem x hit => ?_⟩⟩
      obtain ⟨live, plain, write⟩ := used s mem x hit
      exact ⟨⟨low s mem x hit, write⟩, plain, grows.live x live, fun _ => ⟨s, mem, hit⟩⟩
    · refine away_cons (fun x one two => ?_) fun s mem x one two => ?_
      · have one : (x - (RV64.Chain.Model.next m + 40#64)).toNat < 8 := one
        have two : (x - RV64.Chain.Model.next m).toNat < 40 := two
        bv_omega
      · obtain ⟨_, mem, _⟩ := (fresh [] x (inner x one)).2.2.2 (used s mem x two).1
        cases mem
    · exact word_owned (i := 5) (n := 6) owned (by decide)
    · have here : Same (r 3, 16) out heap' := fun x hit => same t (.tail _ mem) x (part x hit)
      have second : readLE out (RV64.Chain.Model.next m + 32#64) 8 = readLE m (r 3) 8 :=
        out_ ▸ push_second room header
      have key : keyAt out (RV64.Chain.Model.next m) 32 = keyAt m (r 1) 32 :=
        out_ ▸ push_key room header
      have both : Same (RV64.Chain.Model.next m, 40) out heap' := same _ (.head _)
      have old x (one : Entry ms (r 3, 16) x) : Same (x, 48) m heap' := fun y hit => by
        obtain ⟨s, own, at_⟩ := one.inside hit
        refine (same s (.tail _ own) y at_).trans ?_
        exact out_ ▸ push_same room (by decide)
          (fun s mem x hit => ⟨(used s mem x hit).1, (used s mem x hit).2.1⟩) one y hit
      refine ⟨⟨shown, ⟨t, .tail _ (.tail _ mem), part⟩, ?_, RV64.Chain.Model.next m :: l,
        ⟨?_, next_some, ?_, ?_⟩, Nat.succ_le_succ few, ?_⟩, List.forall_mem_cons.mpr
          ⟨low'.part inner, List.forall_mem_cons.mpr ⟨low'.part front, low⟩⟩⟩
      · rw [here.read (part_at (i := 8) (j := 8) (by decide) (by decide)), ← zero]
        refine read_agree fun x hit => ?_
        have wide' := used t mem x (part x (part_at (i := 8) (by decide) (by decide) x hit))
        refine out_ ▸ push_old room wide'.1 wide'.2.1 fun other => ?_
        have hit : (x - (r 3 + 8#64)).toNat < 8 := hit
        have other : (x - r 3).toNat < 8 := other
        bv_omega
      · rw [first_same here (by decide), ← out_, push_first]
      · exact push_entry room wide ⟨_, .tail _ (.head _), fun _ => id⟩ ⟨_, .head _, fun _ => id⟩
      · rw [both.read (part_at (i := 32) (j := 8) (by decide) (by decide)), second]
        exact links.same fun x one => ⟨one.wider fun _ mem => .tail _ (.tail _ mem), old x one⟩
      · funext k
        have key' : keyAt heap' (RV64.Chain.Model.next m) 32 = keyAt m (r 1) 32 := by
          rw [← key]
          exact List.map_congr_left fun i mem => by
            have := List.mem_range.mp mem
            exact both _ (hits_offset (by omega))
        have value : readLE heap' (RV64.Chain.Model.next m + 40#64) 8 = w := value
        rw [valueIn, key', value, valueIn_same fun x mem => old x (links.all x mem),
          Function.update_apply]
        exact if_congr eq_comm rfl rfl
  mark S r f' m fs hs K type map ready able := by
    obtain ⟨⟨some, shown, ⟨t, mem, part⟩, l, links, rfl⟩, low⟩ := map
    have room : 48 ≤ heap.room m := ready.room
    have used := used_ranges (fun _ => id) ready able
    have header : Header m (r 3) := fun x hit => used t mem x (part x hit)
    generalize out_ : push m (r 3) (fun i => (r 1).extractLsb' (8 * i) 8) = out
    have fresh : Fresh (program serve).base m out hs (RV64.Chain.Model.next m, 48) :=
      out_ ▸ fresh_entry room header
    have old x (one : Entry hs (r 3, 8) x) : Same (x, 48) m out := out_ ▸ push_same room le_rfl
      (fun s mem x hit => ⟨(used s mem x hit).1, (used s mem x hit).2.1⟩) one
    have grows : Grows (r 4) ((r 4 + 8#64, 24) :: hs) 48 m out :=
      out_ ▸ push_grows room header ⟨t, .tail _ mem, part⟩
    have here := ((low t mem).part part).shown shown
    refine leads_wide (out := out) (q := fun k => if k = 0 then r 3 else r k) mark
      (by rw [markIn]; dsimp only; rw [out_]) ready (List.forall_mem_cons.mpr
        ⟨low_of (ready.able _ (.head _)), low⟩) grows ⟨rfl, rfl, rfl, rfl, rfl⟩
      ⟨⟨Nat.mod_one _, (r 3).isLt, fun i lt =>
        here.read.2 i (lt_of_lt_of_le (show i < 1 from lt) (Nat.le_of_ble_eq_true rfl))⟩,
        (RV64.Chain.Model.next m, 48) :: hs,
        List.forall_mem_cons.mpr ⟨fresh, fun s mem x hit => ?_⟩,
        ⟨some, shown, ⟨t, .tail _ mem, part⟩, RV64.Chain.Model.next m :: l,
          ⟨?_, next_some, ?_, ?_⟩, ?_⟩,
        List.forall_mem_cons.mpr ⟨take_low (n := 48) room, low⟩⟩
    · obtain ⟨live, plain, write⟩ := used s mem x hit
      exact ⟨⟨low s mem x hit, write⟩, plain, grows.live x live, fun _ => ⟨s, mem, hit⟩⟩
    · rw [← out_, push_first]
    · exact push_entry room (fun x hit => (header x hit).1)
        ⟨_, .head _, first_part (by decide)⟩
        ⟨_, .head _, part_at (i := 40) (by decide) (by decide)⟩
    · rw [← out_, push_second room header, out_]
      exact links.same fun x one => ⟨one.wider fun _ => .tail _, old x one⟩
    · change _ = (readLE out (RV64.Chain.Model.next m) 8 :: keysIn out l).toFinset
      rw [keysIn_same fun x mem => old x (links.all x mem), List.toFinset_cons, ← out_,
        push_word room header]
  small S r f' m fs ready := by
    have room : 8 * ((8 + 7) / 8) ≤ heap.room m := by
      have : 0x10000 ≤ heap.room m := ready.room
      omega
    generalize out_ : take m 8 (fun _ => 0) = out
    have zero : readLE out (RV64.Chain.Model.next m) 8 = 0#64 := by
      have : readLE out (RV64.Chain.Model.next m) 8 = readLE (fun _ => 0) 0 8 :=
        read_copied fun i lt => out_ ▸ take_byte room lt
      exact this.trans (by decide)
    have grows : Grows (r 4) [] 0x10000 m out := out_ ▸ (take_grows room).le (by decide)
    exact leads_back (out := out) (q := fun k => if k = 0 then RV64.Chain.Model.next m else r k)
      small (by rw [smallMap]; dsimp only; rw [out_]) ready grows ⟨rfl, rfl, rfl, rfl, rfl⟩
      ⟨[(RV64.Chain.Model.next m, 8)], List.forall_mem_singleton.mpr (out_ ▸ take_fresh room),
        ⟨next_some, (RV64.Chain.Model.take_owned (n := 8) 8 rfl room).toShown,
          ⟨_, .head _, fun _ => id⟩, [], zero, rfl⟩,
        List.forall_mem_singleton.mpr (take_low room)⟩
  start S r f' m fs hs K type map ready own zeros := by
    obtain ⟨⟨some, shown, ⟨t, mem, part⟩, l, links, rfl⟩, low⟩ := map
    have writes : Changes [(r 1, 96)] m (storeLE 8 m (r 1) (readLE m (r 3) 8)) :=
      changes_store .refl (first_part (by decide)) (.head _) _
    have same s (mem : s ∈ hs) : Same s m (storeLE 8 m (r 1) (readLE m (r 3) 8)) :=
      same_changes same_refl writes (away_cons (fun x one two =>
        ready.separate.2.1 s mem x two one) away_nil)
    refine leads_back start rfl ready (grows_stores (serve := serve) writes
      (fun s mem => ready.able s (.tail _ mem)) fun s mem => .tail _ mem)
      ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨keysIn m l, fun x mem =>
        List.mem_toFinset.mpr mem, ⟨l, ?_, ?_⟩, low⟩
    · rw [read_eight]
      exact links.same fun x one => ⟨{ one with off := apart_empty _ _ }, one.same same⟩
    · exact (keysIn_same fun x mem => (links.all x mem).same same).symm
  next S r f' m fs hs x todo map ready own := by
    obtain ⟨⟨l, links, eq⟩, low⟩ := map
    cases l with
    | nil => cases eq
    | cons a l =>
      obtain ⟨at_, some, one, links⟩ := links
      obtain ⟨-, rfl⟩ := List.cons.inj eq
      have at_ : readLE m (r 0) 8 = a := at_
      have writes : Changes [(r 0, 96)] m (storeLE 8 m (r 0) (readLE m (a + 32#64) 8)) :=
        changes_store .refl (first_part (by decide)) (.head _) _
      have same s (mem : s ∈ hs) : Same s m (storeLE 8 m (r 0) (readLE m (a + 32#64) 8)) :=
        same_changes same_refl writes (away_cons (fun x one two =>
          ready.separate.2.1 s mem x two one) away_nil)
      refine leads_back (out := storeLE 8 m (r 0) (readLE m (a + 32#64) 8)) (q := r) next
        (by rw [nextIn]; dsimp only; rw [at_]) ready (grows_stores (serve := serve) writes
          (fun s mem => ready.able s (.tail _ mem)) fun s mem => .tail _ mem)
        ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨⟨l, ?_, ?_⟩, low⟩
      · rw [read_eight]
        exact links.ranges same fun _ => id
      · exact (keysIn_same fun x mem => (links.all x mem).same same).symm

end BtcLean.Impl.ISA.X86.Chain.Model
