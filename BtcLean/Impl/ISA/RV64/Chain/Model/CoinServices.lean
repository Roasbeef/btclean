import BtcLean.Impl.ISA.RV64.Chain.Go.ErrorLibrary
import BtcLean.Impl.ISA.RV64.Chain.Go.FetchOne
import BtcLean.Impl.ISA.RV64.Chain.Model.CoinMaps
import BtcLean.Impl.ISA.RV64.Chain.Model.Runtime

/-!
  # The error messages and the coin lookup in the simple program

  `fmt.Sprintf` returns an empty string, and `convTstring` puts the two words of
  a string into a new object. The simple `fetchEntries` has an empty database:
  it returns a new slice with the pointer that the cache has, which is zero for
  an outpoint that the cache does not know.

  Checked claims:
  * `errorLibrary`: the simple program meets the contracts for the messages of
    the errors.
  * `fetchLibrary`: it meets the contract of `fetchEntries` for an empty
    database.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BlockRules
open Go Wide

/-- `fetchEntries` with an empty database: a new slice with the pointer of the outpoint at
X11 in the cache at X10. -/
noncomputable def fetchEmpty (s : State) : State :=
  let v := ((lookup 36 s.mem (s.regs 10 + 24#64) (keyAt s.mem (s.regs 11) 36)).map
    fun x => readLE s.mem x 8).getD 0#64
  ⟨s.regs 1,
    fun j => if j = 10 then next s.mem else if j = 11 then 1#64
      else if j = 13 then 0#64 else s.regs j,
    take s.mem 8 fun i => v.extractLsb' (8 * i) 8⟩

/-- `convTstring` for a simple heap: a new object with the two words of the string. -/
def boxString (s : State) : State :=
  ⟨s.regs 1, fun k => if k = 10 then next s.mem else s.regs k,
    take s.mem 16 fun i =>
      if i < 8 then (s.regs 10).extractLsb' (8 * i) 8
      else (s.regs 11).extractLsb' (8 * (i - 8)) 8⟩

variable {serve : Word → State → State}

private theorem read_word {m : Memory} {a w : Word}
    (at_ : ∀ i < 8, m (a + BitVec.ofNat 64 i) = w.extractLsb' (8 * i) 8) :
    readLE m a 8 = w := by
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  have := at_ (i / 8) (by omega)
  rw [readLE_bit _ _ (by decide), decide_eq_true (by omega), Bool.true_and, Tokenizer.word,
    this, BitVec.getLsbD_extractLsb', decide_eq_true (Nat.mod_lt _ (by decide)), Bool.true_and,
    Nat.div_add_mod]

/-- The simple program meets the contracts for the messages of the errors. -/
theorem errorLibrary (format : serve 0xcc9c8#64 = print) (box : serve 0x7a100#64 = boxString) :
    ErrorLibrary (program serve) where
  sprintf S r m l k ready _ _ _ _ _ _ := by
    have eq : print ⟨0xcc9c8#64, r, m⟩ =
        ⟨r 1, fun k => if k = 10 then next m else if k = 11 then 0#64 else r k, m⟩ := rfl
    have grows : Grows (r 2) [(r 2 + 8#64, 40)] 0x10000 m m := Grows.refl.le (Nat.zero_le _)
    refine leads_served ((congrFun format _).trans eq) .refl (grows.returned rfl rfl ?_)
    have : (next m).toNat < 2 ^ 64 := (next m).isLt
    change (0#64 : Word).toNat ≤ 2 ^ 16 ∧
      Fresh (program serve) m m [] (next m, (0#64 : Word).toNat) ∧
      Owned access.readable access.writable 1 (next m, (0#64 : Word).toNat)
    refine ⟨by decide, fun x hit => absurd hit (Nat.not_lt_zero _),
      ⟨⟨Nat.mod_one _, ?_, fun i lt => absurd lt (Nat.not_lt_zero _)⟩, ?_,
        fun i lt => absurd lt (Nat.not_lt_zero _)⟩⟩
    · change (next m).toNat + 0 ≤ 2 ^ 64
      omega
    · change (next m).toNat + 0 ≤ 2 ^ 64
      omega
  convString S r m ready := by
    have room : 8 * ((16 + 7) / 8) ≤ heap.room m := by
      have : 0x10000 ≤ heap.room m := ready.room
      omega
    generalize out_ : take m 16 (fun i => if i < 8 then (r 10).extractLsb' (8 * i) 8
      else (r 11).extractLsb' (8 * (i - 8)) 8) = out
    have eq : boxString ⟨0x7a100#64, r, m⟩ =
        ⟨r 1, fun k => if k = 10 then next m else r k, out⟩ := by
      simp only [boxString, out_]
    have bytes : ∀ i < 16, out (next m + BitVec.ofNat 64 i) =
        if i < 8 then (r 10).extractLsb' (8 * i) 8 else (r 11).extractLsb' (8 * (i - 8)) 8 :=
      fun i lt => out_ ▸ take_byte room lt
    have fresh : Fresh (program serve) m out [] (next m, 16) := out_ ▸ take_fresh room
    have grows : Grows (r 2) [(r 2 + 8#64, 16)] 0x10000 m out :=
      out_ ▸ (take_grows room).le (by decide)
    have low : ∀ x, Hits (next m, 16) x → x.toNat < 0x20000000 := fun x hit => by
      have := next_hits hit room
      have := used_le m
      have : 8 * ((16 + 7) / 8) ≤ 8 * (0x1000000 - used m) := room
      omega
    refine leads_served ((congrFun box _).trans eq) grows.frozen (grows.returned rfl rfl ?_)
    change next m ≠ 0#64 ∧ Held (program serve) (r 2) out (next m, 16) ∧
      Unseen (program serve) m (next m, 16) ∧
      Shown access.readable 8 (next m, 16) ∧ readLE out (next m + 8#64) 8 = r 11 ∧
      (r 11 ≠ 0#64 → readLE out (next m) 8 = r 10)
    refine ⟨next_some, fun x hit => ?_, fun x hit _ live => ?_,
      (take_owned (n := 16) 8 rfl room).toShown, ?_, fun _ => ?_⟩
    · exact ⟨(fresh x hit).2.2.1, (fresh x hit).2.1, .inl (low x hit)⟩
    · obtain ⟨_, among, _⟩ := (fresh x hit).2.2.2 live
      cases among
    · refine read_word fun i lt => ?_
      rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add,
        bytes _ (by omega), ite_eq_right (by omega),
        Nat.add_sub_cancel_left]
    · exact read_word fun i lt => (bytes i (by omega)).trans (ite_eq_left lt)

/-- The simple program meets the contract of `fetchEntries` for an empty database. -/
theorem fetchLibrary (fetch : serve 0x2efc10#64 = fetchEmpty) (D : Nat) :
    FetchLibrary (program serve) sliceMap D (fun _ => none) (fun _ => 64) := by
  refine ⟨fun _ _ _ => le_rfl, fun S r m ms es f t n o ready able args coins key _ => ?_⟩
  have room : 8 * ((8 + 7) / 8) ≤ heap.room m := by
    have : 64 ≤ heap.room m := ready.room
    omega
  obtain ⟨value, -⟩ := lookup_spec (key := keyAt m (r 11) 36) coins.map
  rw [key] at value
  generalize out_ : take m 8 (fun i => ((f (spendKey o)).getD 0#64).extractLsb' (8 * i) 8) = out
  have eq : fetchEmpty ⟨0x2efc10#64, r, m⟩ =
      ⟨r 1, fun j => if j = 10 then next m else if j = 11 then 1#64
        else if j = 13 then 0#64 else r j, out⟩ := by
    simp only [fetchEmpty, key, value, out_]
  have bare : Grows (r 2) [] 64 m out := out_ ▸ (take_grows room).le (by decide)
  have grows : Grows (r 2) ([(r 2 + 8#64, 32)] ++ (ms ++ es)) 64 m out :=
    ⟨bare.frozen, bare.live, bare.room, fun x safe _ =>
      bare.kept x safe (outside_iff.mpr fun _ among => nomatch among)⟩
  have used : ∀ s ∈ ms ++ es, ∀ x, Hits s x →
      heap.live m x ∧ ¬heap.records x ∧ access.writable x := fun s mem x hit =>
    ⟨(ready.shown s (.tail _ mem) x hit).live, (ready.shown s (.tail _ mem) x hit).user,
      (able s mem x hit).1⟩
  have old : ∀ s ∈ ms ++ es, Fresh (program serve) m out (ms ++ es) s := fun s mem x hit =>
    ⟨(used s mem x hit).2.2, (used s mem x hit).2.1, grows.live x (used s mem x hit).1,
      fun _ => ⟨s, mem, hit⟩⟩
  have same : ∀ s ∈ ms ++ es, Same s m out := fun s mem x hit =>
    bare.kept x (ready.shown s (.tail _ mem) x hit)
      (outside_iff.mpr fun _ among => nomatch among)
  have still : Still S.I S.start out := fun x input => by
    refine (bare.kept x ⟨ready.world.live x input, ready.world.plain x input,
      (ready.world.off x input).imp id fun high => ?_⟩
      (outside_iff.mpr fun _ among => nomatch among)).trans (ready.world.still x input)
    have := ready.stack.high
    omega
  have new : Fresh (program serve) m out [] (next m, 8) := out_ ▸ take_fresh room
  refine leads_served ((congrFun fetch _).trans eq) grows.frozen (grows.returned
    (ite_eq_right (by decide)) (ite_eq_right (by decide)) ?_)
  change (1#64 : Word) = 1#64 ∧ (0#64 : Word) = 0#64 ∧ _
  refine ⟨rfl, rfl, ms, es, f, t, [(next m, 8)],
    fun s mem x hit => ⟨(old s (List.mem_append_left _ mem) x hit).1,
      (old s (List.mem_append_left _ mem) x hit).2.1,
      (old s (List.mem_append_left _ mem) x hit).2.2.1, fun _ => ⟨s, mem, hit⟩⟩,
    fun s mem x hit => ⟨(old s (List.mem_append_right _ mem) x hit).1,
      (old s (List.mem_append_right _ mem) x hit).2.1,
      (old s (List.mem_append_right _ mem) x hit).2.2.1, fun _ => ⟨s, mem, hit⟩⟩,
    List.forall_mem_singleton.mpr new, List.forall_mem_singleton.mpr fun s mem x one two => ?_,
    ?_, ?_, .head _, ?_, ?_⟩
  · obtain ⟨_, among, _⟩ := (new x one).2.2.2 (used s mem x two).1
    cases among
  · exact (extends_keep still).coins ((coins.same
      { mono := fun _ _ _ => le_rfl, more := assoc_more, same := assoc_same le_rfl }
      (fun s mem => same s (List.mem_append_left _ mem))
      fun s mem => same s (List.mem_append_right _ mem)).grow
      { mono := fun _ _ _ => le_rfl, more := assoc_more, same := assoc_same le_rfl }
      (Nat.le_succ n))
  · by_cases none_ : t o = none
    · exact .inr ⟨none_, .inr ⟨rfl, rfl⟩⟩
    · exact .inl ⟨none_, rfl⟩
  · change Shown access.readable 8 (next m, 8)
    exact (take_owned (n := 8) 8 rfl room).toShown
  · change readLE out (next m) 8 = (f (spendKey o)).getD 0#64
    exact read_word fun i lt => out_ ▸ take_byte room lt

end BtcLean.Impl.ISA.RV64.Chain.Model
