import BtcLean.Impl.ISA.RV64.Chain.Model.Take
import BtcLean.Impl.ISA.X86.Chain.Go.CoinCache
import BtcLean.Impl.ISA.X86.Chain.Go.ErrorLibrary
import BtcLean.Impl.ISA.X86.Chain.Go.FetchOne
import BtcLean.Impl.ISA.X86.Chain.Model.CoinMaps
import BtcLean.Impl.ISA.X86.Chain.Model.Runtime

/-!
  # The error messages and the coin lookup in the simple program on x86-64

  `fmt.Sprintf` returns an empty string, and `convTstring` puts the two words of
  a string into a new object. The simple `fetchEntries` has an empty database:
  it returns a new slice with the pointers that the cache has, which are zero for
  the outpoints that the cache does not know.

  Checked claims:
  * `errorLibrary`: the simple program meets the contracts for the messages of
    the errors.
  * `fetchLibrary`: it meets the contract of `fetchEntries` for one outpoint and
    an empty database.
  * `cacheLibrary`: it meets the contract of `fetchEntries` for a slice of
    outpoints, if the cache is empty too.
-/

namespace BtcLean.Impl.ISA.X86.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64.Chain.Model (Chained Grows access heap lookup lookup_spec next
  next_some nodesOf take take_byte take_grows)
open BtcLean.Impl.ISA.RV64.Go (CacheView Fresh Held Unseen extends_keep keep_within keyAt
  spendKey)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages BlockRules
open Go Wide

/-- The pointer that the cache at RAX has for the outpoint with the number `i` of the slice at
RBX. It is zero for an outpoint that the cache does not know. -/
noncomputable def cached (s : X86.State) (i : Nat) : Word :=
  ((lookup 36 s.mem (s.regs 0 + 24#64)
    (keyAt s.mem (s.regs 3 + BitVec.ofNat 64 (36 * i)) 36)).map fun x => readLE s.mem x 8).getD 0#64

/-- `fetchEntries` with an empty database: a new slice with the pointers that the cache has for
the RCX outpoints of the slice at RBX. -/
noncomputable def fetchEmpty (s : X86.State) : X86.State :=
  back s (fun j => if j = 0 then next s.mem else if j = 3 then s.regs 1
      else if j = 7 then 0#64 else s.regs j)
    (take s.mem (8 * (s.regs 1).toNat) fun j => (cached s (j / 8)).extractLsb' (8 * (j % 8)) 8)

/-- An empty cache over an empty database: the map of the cache at `c` has no node. -/
def emptyCache : CacheView where
  holds _ m c cs U _ :=
    U = (fun _ => none) ∧ (c + 24#64, 8) ∈ cs ∧ readLE m (c + 24#64) 8 = 0#64
  cost _ := 64
  deep := 0x1000

/-- `convTstring` for a simple heap: a new object with the two words of the string. -/
def boxString (s : X86.State) : X86.State :=
  back s (fun k => if k = 0 then next s.mem else s.regs k)
    (take s.mem 16 fun i =>
      if i < 8 then (s.regs 0).extractLsb' (8 * i) 8
      else (s.regs 3).extractLsb' (8 * (i - 8)) 8)

variable {serve : Word → X86.State → X86.State}

private theorem read_word {m : Memory} {a w : Word}
    (at_ : ∀ i < 8, m (a + BitVec.ofNat 64 i) = w.extractLsb' (8 * i) 8) :
    readLE m a 8 = w := by
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  have := at_ (i / 8) (by omega)
  rw [readLE_bit _ _ (by decide), decide_eq_true (by omega), Bool.true_and, Tokenizer.word,
    this, BitVec.getLsbD_extractLsb', decide_eq_true (Nat.mod_lt _ (by decide)), Bool.true_and,
    Nat.div_add_mod]

/-- The simple program meets the contracts for the messages of the errors. -/
theorem errorLibrary (format : serve 0x4f2660#64 = print) (box : serve 0x485ea0#64 = boxString) :
    ErrorLibrary (program serve) where
  sprintf S r f m fs l k ready _ _ _ _ _ _ :=
    leads_back format rfl ready (Grows.refl.le (Nat.zero_le _)) ⟨rfl, rfl, rfl, rfl, rfl⟩
      ⟨Nat.zero_le _, fun _ hit => absurd hit (Nat.not_lt_zero _),
        take_owned (m := m) (n := 0) 1 rfl (Nat.zero_le _)⟩
  convString S r f m fs ready := by
    have room : 8 * ((16 + 7) / 8) ≤ heap.room m := by
      have : 0x10000 ≤ heap.room m := ready.room
      omega
    generalize out_ : take m 16 (fun i => if i < 8 then (r 0).extractLsb' (8 * i) 8
      else (r 3).extractLsb' (8 * (i - 8)) 8) = out
    have eq : boxString ⟨0x485ea0#64, r, f, m, fs⟩ = back ⟨0x485ea0#64, r, f, m, fs⟩
        (fun k => if k = 0 then next m else r k) out := by
      simp only [boxString, out_]
    have bytes : ∀ i < 16, out (next m + BitVec.ofNat 64 i) =
        if i < 8 then (r 0).extractLsb' (8 * i) 8 else (r 3).extractLsb' (8 * (i - 8)) 8 :=
      fun i lt => out_ ▸ take_byte room lt
    have fresh : Fresh (program serve).base m out [] (next m, 16) := out_ ▸ take_fresh room
    have grows : Grows (r 4) [(r 4 + 8#64, 16)] 0x10000 m out :=
      out_ ▸ (take_grows room).le (by decide)
    refine leads_back box eq ready grows ⟨rfl, rfl, rfl, rfl, rfl⟩ ?_
    change next m ≠ 0#64 ∧ Held (program serve).base (r 4) out (next m, 16) ∧
      Unseen (program serve).base m (next m, 16) ∧
      Shown (reads access) 8 (next m, 16) ∧ readLE out (next m + 8#64) 8 = r 3 ∧
      (r 3 ≠ 0#64 → readLE out (next m) 8 = r 0)
    refine ⟨next_some, fun x hit => ⟨(fresh x hit).2.2.1, (fresh x hit).2.1, ?_⟩,
      fun x hit _ live => ?_, (take_owned (n := 16) 8 rfl room).toShown, ?_, fun _ => ?_⟩
    · by_contra! both
      obtain ⟨_, mem, _⟩ := (fresh x hit).2.2.2 (ready.world.stack x both.1
        (lt_of_lt_of_le both.2 ready.stack.high))
      cases mem
    · obtain ⟨_, among, _⟩ := (fresh x hit).2.2.2 live
      cases among
    · refine read_word fun i lt => ?_
      rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add,
        bytes _ (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]
    · exact read_word fun i lt => (bytes i (by omega)).trans (ite_eq_left lt)

/-- The simple program meets the contract of `fetchEntries` for an empty database. -/
theorem fetchLibrary (fetch : serve 0x7bcf40#64 = fetchEmpty) (D : Nat) :
    FetchLibrary (program serve) coinMaps D (fun _ => none) (fun _ => 64) := by
  refine ⟨fun _ _ _ => le_rfl, fun S r g m fs ms es f t n o ready able _ coins key args => ?_⟩
  have room : 8 * ((8 + 7) / 8) ≤ heap.room m := by
    have : 64 ≤ heap.room m := ready.room
    omega
  obtain ⟨value, -⟩ := lookup_spec (key := keyAt m (r 3) 36) coins.map.1
  rw [key] at value
  have first : cached ⟨0x7bcf40#64, r, g, m, fs⟩ 0 = (f (spendKey o)).getD 0#64 := by
    change ((lookup 36 m (r 0 + 24#64) (keyAt m (r 3 + 0#64) 36)).map _).getD 0#64 = _
    rw [BitVec.add_zero, key, value]
  generalize out_ : take m 8 (fun j =>
    (cached ⟨0x7bcf40#64, r, g, m, fs⟩ (j / 8)).extractLsb' (8 * (j % 8)) 8) = out
  have eq : fetchEmpty ⟨0x7bcf40#64, r, g, m, fs⟩ = back ⟨0x7bcf40#64, r, g, m, fs⟩
      (fun j => if j = 0 then next m else if j = 3 then r 1
        else if j = 7 then 0#64 else r j) out := by
    have one : (r 1).toNat = 1 := by rw [args]; rfl
    simp only [fetchEmpty, one, Nat.mul_one, out_]
  have bare : Grows (r 4) [] 64 m out := out_ ▸ (take_grows room).le (by decide)
  have grows : Grows (r 4) ([(r 4 + 8#64, 32)] ++ (ms ++ es)) 64 m out :=
    ⟨bare.frozen, bare.live, bare.room, fun x safe _ =>
      bare.kept x safe (outside_iff.mpr fun _ among => nomatch among)⟩
  have used : ∀ s ∈ ms ++ es, ∀ x, Hits s x →
      heap.live m x ∧ ¬heap.records x ∧ access.writable x := fun s mem x hit =>
    ⟨(ready.shown s (.tail _ mem) x hit).live, (ready.shown s (.tail _ mem) x hit).user,
      (able s mem x hit).1.2⟩
  have old : ∀ s ∈ ms ++ es, Fresh (program serve).base m out (ms ++ es) s := fun s mem x hit =>
    ⟨⟨low_of (able s mem) x hit, (used s mem x hit).2.2⟩, (used s mem x hit).2.1,
      grows.live x (used s mem x hit).1, fun _ => ⟨s, mem, hit⟩⟩
  have same : ∀ s ∈ ms ++ es, Same s m out := fun s mem x hit =>
    bare.kept x (ready.shown s (.tail _ mem) x hit)
      (outside_iff.mpr fun _ among => nomatch among)
  have still : Still S.I S.start out := fun x input => by
    refine (bare.kept x ⟨ready.world.live x input, ready.world.plain x input,
      (ready.world.off x input).imp id fun high => ?_⟩
      (outside_iff.mpr fun _ among => nomatch among)).trans (ready.world.still x input)
    have := ready.stack.high
    omega
  have new : Fresh (program serve).base m out [] (next m, 8) := out_ ▸ take_fresh room
  refine leads_wide (ws := [(r 4 + 8#64, 32)] ++ (ms ++ es)) rfl ((congrFun fetch _).trans eq)
    ready (fun s mem => ?_) grows ⟨rfl, rfl, rfl, rfl, rfl⟩ ?_
  · rcases List.mem_append.mp mem with mem | mem
    · obtain rfl := List.mem_singleton.mp mem
      exact low_of (ready.able _ (List.mem_cons_self ..))
    · exact low_of (able s mem)
  change r 1 = 1#64 ∧ (0#64 : Word) = 0#64 ∧ _
  refine ⟨args, rfl, ms, es, f, t, [(next m, 8)],
    fun s mem x hit => ⟨(old s (List.mem_append_left _ mem) x hit).1,
      (old s (List.mem_append_left _ mem) x hit).2.1,
      (old s (List.mem_append_left _ mem) x hit).2.2.1, fun _ => ⟨s, mem, hit⟩⟩,
    fun s mem x hit => ⟨(old s (List.mem_append_right _ mem) x hit).1,
      (old s (List.mem_append_right _ mem) x hit).2.1,
      (old s (List.mem_append_right _ mem) x hit).2.2.1, fun _ => ⟨s, mem, hit⟩⟩,
    List.forall_mem_singleton.mpr new, List.forall_mem_singleton.mpr fun s mem x one two => ?_,
    ?_, ?_, List.mem_cons_self .., ?_, ?_⟩
  · obtain ⟨_, among, _⟩ := (new x one).2.2.2 (used s mem x two).1
    cases among
  · exact (extends_keep still).coins ((coins.same coin_rules
      (fun s mem => same s (List.mem_append_left _ mem))
      fun s mem => same s (List.mem_append_right _ mem)).grow coin_rules (Nat.le_succ n))
  · by_cases none_ : t o = none
    · exact .inr ⟨none_, .inr ⟨rfl, rfl⟩⟩
    · exact .inl ⟨none_, rfl⟩
  · change Shown (reads access) 8 (next m, 8)
    exact (take_owned (n := 8) 8 rfl room).toShown
  · change readLE out (next m) 8 = (f (spendKey o)).getD 0#64
    refine read_word fun i lt => (out_ ▸ take_byte room lt).trans ?_
    rw [show i / 8 = 0 by omega, show i % 8 = i by omega, first]

/-- A map without a first node has no key. -/
private theorem lookup_zero {m : Memory} {p : Word} {key : List (BitVec 8)}
    (zero : readLE m p 8 = 0#64) : lookup 36 m p key = none := by
  have chain : Chained m (fun _ => True) (readLE m p 8) [] := zero
  have any : ∃ l, Chained m (fun _ => True) (readLE m p 8) l := ⟨[], chain⟩
  rw [lookup, nodesOf, dite_eq_left any, any.choose_spec.unique chain]
  rfl

/-- The simple program meets the contract of `fetchEntries` for a slice of outpoints, if the
cache and the database are empty. -/
theorem cacheLibrary (fetch : serve 0x7bcf40#64 = fetchEmpty) :
    CacheLibrary (program serve) emptyCache where
  mono _ _ _ := le_rfl
  deep := Nat.le_refl 0x1000
  same := by
    rintro S m m' c cs U n ⟨none_, mem, zero⟩ same
    exact ⟨none_, mem, (read_agree fun x hit => same _ mem x hit).trans zero⟩
  extend h _ := h
  fetch S r g m fs cs U n os ready able args holds outs size some_ := by
    obtain ⟨none_, header, zero⟩ := holds
    have few := outs.few
    have count : (r 1).toNat = os.length := by
      rw [size, BitVec.toNat_ofNat]
      omega
    have cost : os.length * 64 ≤ heap.room m := ready.room
    have room : 8 * ((8 * os.length + 7) / 8) ≤ heap.room m := by omega
    have empty (i : Nat) : cached ⟨0x7bcf40#64, r, g, m, fs⟩ i = 0#64 := by
      change ((lookup 36 m (r 0 + 24#64) _).map _).getD 0#64 = _
      rw [lookup_zero zero]
      rfl
    generalize out_ : take m (8 * os.length) (fun j =>
      (cached ⟨0x7bcf40#64, r, g, m, fs⟩ (j / 8)).extractLsb' (8 * (j % 8)) 8) = out
    have eq : fetchEmpty ⟨0x7bcf40#64, r, g, m, fs⟩ = back ⟨0x7bcf40#64, r, g, m, fs⟩
        (fun j => if j = 0 then next m else if j = 3 then r 1
          else if j = 7 then 0#64 else r j) out := by
      simp only [fetchEmpty, count, out_]
    have bare : Grows (r 4) [] (os.length * 64) m out :=
      out_ ▸ (take_grows room).le (by omega)
    have grows : Grows (r 4) ([(r 4 + 8#64, 32)] ++ cs) (os.length * 64) m out :=
      ⟨bare.frozen, bare.live, bare.room, fun x safe _ =>
        bare.kept x safe (outside_iff.mpr fun _ among => nomatch among)⟩
    have old : ∀ s ∈ cs, Fresh (program serve).base m out cs s := fun s mem x hit =>
      ⟨⟨low_of (able s mem) x hit, (able s mem x hit).1.2⟩, (ready.shown s mem x hit).user,
        grows.live x (ready.shown s mem x hit).live, fun _ => ⟨s, mem, hit⟩⟩
    have same : ∀ s ∈ cs, Same s m out := fun s mem x hit =>
      bare.kept x (ready.shown s mem x hit) (outside_iff.mpr fun _ among => nomatch among)
    have new : Fresh (program serve).base m out [] (next m, 8 * os.length) :=
      out_ ▸ take_fresh room
    refine leads_wide (ws := [(r 4 + 8#64, 32)] ++ cs) rfl ((congrFun fetch _).trans eq)
      ready (fun s mem => ?_) grows ⟨rfl, rfl, rfl, rfl, rfl⟩ ?_
    · rcases List.mem_append.mp mem with mem | mem
      · obtain rfl := List.mem_singleton.mp mem
        exact low_of (ready.able _ (List.mem_cons_self ..))
      · exact low_of (able s mem)
    change r 1 = BitVec.ofNat 64 os.length ∧ (0#64 : Word) = 0#64 ∧ _
    refine ⟨size, rfl, cs, [(next m, 8 * os.length)], old, List.forall_mem_singleton.mpr new,
      fun s mem q among x one two => ?_,
      ⟨none_, header, (read_agree fun x hit => same _ header x hit).trans zero⟩,
      List.mem_cons_self .., List.replicate os.length none, ?_, ?_⟩
    · obtain rfl := List.mem_singleton.mp among
      obtain ⟨_, both, _⟩ := (new x two).2.2.2 (ready.shown s mem x one).live
      cases both
    · rw [none_, List.map_replicate]
      exact List.map_const' ..
    refine ⟨?_, ?_, fun i lt => ?_, fun i lt some' => ?_⟩
    · rw [List.length_replicate]
      exact (take_owned (n := 8 * os.length) 8 rfl room).toShown
    · rw [List.length_replicate]
      exact keep_within (List.mem_cons_self ..)
    · rw [List.length_replicate] at lt
      rw [List.getElem_replicate]
      change readLE out (next m + BitVec.ofNat 64 (8 * i)) 8 = 0#64
      refine read_word fun j small => ?_
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      refine (out_ ▸ take_byte room (show 8 * i + j < 8 * os.length by omega)).trans ?_
      rw [empty]
      simp
    · rw [List.getElem_replicate] at some'
      cases some'

end BtcLean.Impl.ISA.X86.Chain.Model
