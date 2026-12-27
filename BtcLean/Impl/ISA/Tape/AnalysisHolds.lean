import BtcLean.Impl.ISA.Tape.Analysis
import BtcLean.Impl.ISA.Tape.ApplyHolds

/-!
  # The analysis of a run is correct

  Checked claims:
  * The state of the analysis after a run is correct for the words of this run.
-/

namespace BtcLean.Impl.ISA.Tape

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Reflect (forceNat forceNat_eq)

/-- The state after a new word. -/
def Grows (env : List Int) (words : List Word) (s : Domain) : Prop :=
  ∃ env', Extends env env' ∧ s.Holds env' words

variable {s s' : Domain} {env : List Int} {words : List Word} {x y z : Num} {v w : Int}
  {t u : Sum} {a b c : Operand} {q : Word} {F : Calls} {Ps : List Promise}

namespace Domain

/-- An operand has the described value. -/
theorem read_holds (h : s.Holds env words) (eq : s.read a = some t) :
    ∃ v, t.Is (pick env) v ∧ a.value words = some (word v) := by
  cases a with
  | node i =>
    unfold read at eq
    dsimp only at eq
    split at eq
    · rename_i t' found
      split at eq
      · rename_i same
        cases eq
        obtain ⟨v, one, two⟩ := h.nodes.find found
        exact ⟨v, one, Nat.eq_of_beq_eq_true same ▸ two⟩
      · contradiction
    · contradiction
  | const c =>
    unfold read at eq
    dsimp only at eq
    split at eq
    · cases eq
      exact ⟨c, Num.const_is _ _, congrArg some (BitVec.ofInt_natCast _ _).symm⟩
    · rw [forceInt_eq] at eq
      cases eq
      refine ⟨_, Num.const_is _ _, congrArg some ?_⟩
      rw [← BitVec.ofInt_natCast]
      refine word_eq ?_
      change _ = ((c : Int) - 0x10000000000000000) % 2 ^ 64
      omega

/-- The state after a comparison learned something. -/
theorem compare_holds (h : s.Holds env words) (ht : t.Is (pick env) v) (hu : u.Is (pick env) w) :
    (s.compare t u).Holds env words := by
  unfold compare
  split
  · rename_i l r eq
    have := Sum.without_bounds eq ht hu.num.value
    exact learn_holds h ⟨(ht.num.sub hu.num).value, this.1, this.2⟩
  · exact h

private theorem insert_holds (h : s.Holds env words) (hx : x.Is (pick env) v)
    (ht : t.Is (pick env) v) (index : t.index = s.size) :
    (⟨(s.learn x).atoms, (s.learn x).count, (s.learn x).facts,
      (s.learn x).nodes.insert (scramble (s.learn x).size) t, (s.learn x).size + 1⟩ :
        Domain).Holds env (word v :: words) := by
  have held := learn_holds h hx
  refine ⟨held.count, congrArg (· + 1) held.size, held.atoms, held.facts, ?_⟩
  refine Tree.Every.insert (held.nodes.mono fun u ⟨v, one, two⟩ => ?_) ⟨v, ht, ?_⟩
  · exact ⟨v, one, pick_cons two⟩
  · rw [index, ← h.size]
    exact pick_last

private theorem learn_size : (s.learn x).size = s.size := by
  unfold learn
  split
  · rfl
  · split
    split
    · rfl
    · rfl
    · split
      · rfl
      · rw [Terms.force_eq]

/-- The state after a word that is no sum. -/
theorem push_holds (h : s.Holds env words) (hx : x.Is (pick env) v) :
    (s.push x).Holds env (word v :: words) :=
  insert_holds h hx (t := .one _ x) hx learn_size

/-- The state after a sum. -/
theorem pushSum_holds (h : s.Holds env words) (ht : t.Is (pick env) v) (hu : u.Is (pick env) w) :
    (s.pushSum t u).Holds env (word (v + w) :: words) := by
  unfold pushSum
  rw [Num.force_eq]
  exact insert_holds h (ht.num.add hu.num) (t := .plus _ _ t u)
    ⟨ht.num.add hu.num, v, w, ht, hu, rfl⟩ learn_size

/-- The state after the result of an operation. -/
theorem finish_holds {r : Option (Domain × Num)} (eq : finish r = some s')
    (found : ∀ {s y}, r = some (s, y) → ∃ u, Finds env words s y u ∧ word u = q) :
    Grows env (q :: words) s' := by
  unfold finish at eq
  split at eq
  · rename_i s y
    rw [Num.force_eq] at eq
    cases eq
    obtain ⟨u, ⟨env', more, held, hy⟩, rfl⟩ := found rfl
    exact ⟨env', more, push_holds held hy⟩
  · contradiction

/-- The selection. -/
theorem select_finds {a b c : Word} (h : s.Holds env words) (hz : z.Is (pick env) c.toNat)
    (hx : x.Is (pick env) a.toNat) (hy : y.Is (pick env) b.toNat) {o : Num}
    (eq : s.select z x y = some (s', o)) :
    Finds env words s' o (match c == 0 with | true => b | false => a : Word).toNat := by
  have zero (h : (c.toNat : Int) = 0) : c = 0 := BitVec.eq_of_toNat_eq (by simpa using h)
  unfold select at eq
  split at eq
  · rename_i k const
    have value := hz.constant const
    split at eq
    · rename_i none
      cases eq
      rw [zero (value.trans (eq_of_same none))]
      exact .here h hy
    · rename_i some
      cases eq
      have : (c == 0) = false := by
        rw [beq_eq_false_iff_ne]
        rintro rfl
        rw [← value] at some
        exact absurd some (by decide)
      rw [this]
      exact .here h hx
  · split at eq
    · rename_i range
      rw [Bool.and_eq_true] at range
      have low := (le_of_atMost range.1).trans hz.low
      have high := hz.high.trans (le_of_atMost range.2)
      split at eq
      · rename_i d mul
        cases eq
        have sum := hy.add (hz.mul (hx.sub hy) mul)
        obtain ⟨l1, l2⟩ := Num.least_le (v := x.low) (w := y.low)
        obtain ⟨m1, m2⟩ := Num.le_most (v := x.high) (w := y.high)
        refine .here h ?_
        have cases : c = 0 ∨ (c.toNat : Int) = 1 := by
          rcases (show (c.toNat : Int) = 0 ∨ (c.toNat : Int) = 1 by omega) with eq | eq
          · exact .inl (zero eq)
          · exact .inr eq
        rcases cases with rfl | one
        · refine ⟨sum.value.trans (congrArg some ?_), l2.trans hy.low, hy.high.trans m2⟩
          change (b.toNat : Int) + 0 * _ = b.toNat
          ring
        · have : (c == 0) = false := by
            rw [beq_eq_false_iff_ne]
            rintro rfl
            exact absurd one (by decide)
          rw [this]
          refine ⟨sum.value.trans (congrArg some ?_), l1.trans hx.low, hx.high.trans m1⟩
          rw [one]
          change (b.toNat : Int) + 1 * (a.toNat - b.toNat) = a.toNat
          ring
      · refine fresh_finds h eq ?_
        obtain ⟨m1, m2⟩ := Num.le_most (v := x.high) (w := y.high)
        split
        · exact hy.high.trans m2
        · exact hx.high.trans m1
    · exact fresh_finds h eq (top_bound _)

/-- Three reduced operands. -/
private theorem three {k : Domain → Num → Num → Num → Option (Domain × Num)} {v1 v2 v3 u : Int}
    {x1 x2 x3 : Num} (h : s.Holds env words) (h1 : x1.Is (pick env) v1)
    (h2 : x2.Is (pick env) v2) (h3 : x3.Is (pick env) v3)
    (eq : after (s.canon x1) (fun s x => after (s.canon x2) fun s y =>
      after (s.canon x3) fun s z => k s x y z) = some (s', y))
    (next : ∀ {env' s'' x y' z}, s''.Holds env' words → x.Is (pick env') (word v1).toNat →
      y'.Is (pick env') (word v2).toNat → z.Is (pick env') (word v3).toNat →
      k s'' x y' z = some (s', y) → Finds env' words s' y u) : Finds env words s' y u := by
  obtain ⟨s1, x', one, eq⟩ := of_after eq
  obtain ⟨s2, y', two, eq⟩ := of_after eq
  obtain ⟨s3, z', thr, eq⟩ := of_after eq
  exact (canon_finds h h1 one).bind fun m1 h hx => (canon_finds h (h2.mono m1) two).bind
    fun m2 h hy => (canon_finds h (h3.mono (m1.trans m2)) thr).bind fun m3 h hz =>
      next h (hx.mono (m2.trans m3)) (hy.mono m3) hz eq

/-- An operand respects its bound. -/
theorem limits_holds {high : Nat} (h : s.Holds env words) (eq : s.limits a high = true) :
    ∃ x, a.value words = some x ∧ x.toNat ≤ high := by
  unfold limits at eq
  split at eq
  · rename_i t ha
    split at eq
    · rename_i s1 x found
      obtain ⟨w, ht, va⟩ := read_holds h ha
      obtain ⟨env1, m1, h1, hx⟩ := canon_finds h ht.num found
      exact ⟨_, va, Int.ofNat_le.mp (hx.high.trans (le_of_atMost eq))⟩
    · contradiction
  · contradiction

/-- Some operands respect their bounds. -/
theorem within_holds {l : List Operand} {hs : List Nat} (h : s.Holds env words)
    (eq : s.within l hs = true) : ∃ xs, Operand.values words l = some xs ∧ Within xs hs := by
  induction l generalizing hs with
  | nil =>
    cases hs with
    | nil => exact ⟨[], rfl, .nil⟩
    | cons b hs => contradiction
  | cons a l ih =>
    cases hs with
    | nil => contradiction
    | cons b hs =>
      unfold within at eq
      split at eq
      · rename_i one
        obtain ⟨x, value, le⟩ := limits_holds h one
        obtain ⟨xs, values, rest⟩ := ih eq
        exact ⟨x :: xs, by rw [Operand.values, value, values], .cons le rest⟩
      · contradiction

/-- The state after one operation. -/
theorem step_holds {op : Operation} (h : s.Holds env words) (kept : ∀ P ∈ Ps, P.Kept F)
    (eq : s.step Ps op = some s') :
    Grows env ((op.value F words).getD 0 :: words) s' := by
  cases op with
  | binary op a b =>
    have general (eq : (match s.read a, s.read b with
        | some a, some b => finish (s.apply op a.num b.num)
        | _, _ => none) = some s') :
        Grows env (((Operation.binary op a b).value F words).getD 0 :: words) s' := by
      split at eq
      · rename_i t u ha hb
        obtain ⟨v, ht, va⟩ := read_holds h ha
        obtain ⟨w, hu, vb⟩ := read_holds h hb
        rw [Operation.value, va, vb]
        exact finish_holds eq fun eq => apply_finds h ht.num hu.num eq
      · contradiction
    cases op with
    | add =>
      unfold step at eq
      dsimp only at eq
      split at eq
      · rename_i t u ha hb
        cases eq
        obtain ⟨v, ht, va⟩ := read_holds h ha
        obtain ⟨w, hu, vb⟩ := read_holds h hb
        rw [Operation.value, va, vb]
        refine ⟨env, .refl, ?_⟩
        change (s.pushSum t u).Holds env ((word v + word w) :: words)
        rw [← BitVec.ofInt_add]
        exact pushSum_holds h ht hu
      · contradiction
    | less =>
      unfold step at eq
      dsimp only at eq
      split at eq
      · rename_i t u ha hb
        obtain ⟨v, ht, va⟩ := read_holds h ha
        obtain ⟨w, hu, vb⟩ := read_holds h hb
        rw [Operation.value, va, vb]
        exact finish_holds eq fun eq => apply_finds (compare_holds h ht hu) ht.num hu.num eq
      · contradiction
    | _ => exact general eq
  | carry a b c =>
    unfold step at eq
    dsimp only at eq
    split at eq
    · rename_i t1 t2 t3 ha hb hc
      obtain ⟨v1, h1, e1⟩ := read_holds h ha
      obtain ⟨v2, h2, e2⟩ := read_holds h hb
      obtain ⟨v3, h3, e3⟩ := read_holds h hc
      rw [Operation.value, e1, e2, e3]
      refine finish_holds eq fun eq => ⟨_, three h h1.num h2.num h3.num eq
        fun h hx hy hz eq => floor_finds h (hx.add (hy.add hz)) eq, ?_⟩
      change _ = BitVec.ofNat 64 (((word v1).toNat + (word v2).toNat + (word v3).toNat) / 2 ^ 64)
      rw [← BitVec.ofInt_natCast]
      push_cast
      rw [add_assoc]
    · contradiction
  | borrow a b c =>
    unfold step at eq
    dsimp only at eq
    split at eq
    · rename_i t1 t2 t3 ha hb hc
      obtain ⟨v1, h1, e1⟩ := read_holds h ha
      obtain ⟨v2, h2, e2⟩ := read_holds h hb
      obtain ⟨v3, h3, e3⟩ := read_holds h hc
      rw [Operation.value, e1, e2, e3]
      refine finish_holds eq fun eq => ⟨_, three h h1.num h2.num h3.num eq
        fun h hx hy hz eq => ?_, word_self _⟩
      split at eq
      · rename_i one
        have one := hz.high.trans (le_of_atMost one)
        have l1 := (word v1).isLt
        have l2 := (word v2).isLt
        have found := below_finds h (hx.sub (hy.add hz)) eq (by omega) (by omega)
        have same : decide (((word v1).toNat : Int) - ((word v2).toNat + (word v3).toNat) < 0) =
            Nat.blt (word v1).toNat ((word v2).toNat + (word v3).toNat) := by
          rw [Bool.eq_iff_iff, decide_eq_true_iff, Nat.blt_eq]
          omega
        rwa [same] at found
      · refine fresh_finds h eq ?_
        change ((bit (Nat.blt (word v1).toNat ((word v2).toNat + (word v3).toNat)) :
          Word).toNat : Int) ≤ 1
        cases Nat.blt (word v1).toNat ((word v2).toNat + (word v3).toNat) <;> decide
    · contradiction
  | choose c a b =>
    unfold step at eq
    dsimp only at eq
    split at eq
    · rename_i t1 t2 t3 ha hb hc
      obtain ⟨v1, h1, e1⟩ := read_holds h ha
      obtain ⟨v2, h2, e2⟩ := read_holds h hb
      obtain ⟨v3, h3, e3⟩ := read_holds h hc
      have same : (Operation.choose c a b).value F words =
          some (match word v1 == 0 with | true => word v3 | false => word v2) := by
        rw [Operation.value, e1, e2, e3]
        dsimp only
        cases word v1 == 0 <;> rfl
      rw [same]
      exact finish_holds eq fun eq => ⟨_, three h h1.num h2.num h3.num eq
        fun h hz hx hy eq => select_finds h hz hx hy eq, word_self _⟩
    · contradiction
  | call f args j =>
    refine finish_holds eq fun eq => ⟨_, fresh_finds h eq ?_, word_self _⟩
    unfold promised
    split
    · rename_i P found
      split
      · rename_i b at_
        split
        · rename_i fine
          obtain ⟨xs, values, fit⟩ := within_holds h fine
          obtain ⟨mem, rfl⟩ := Promise.find_mem found
          rw [Operation.value, values]
          exact Int.ofNat_le.mpr (kept P mem xs fit j b at_)
        · exact top_bound _
      · exact top_bound _
    · exact top_bound _

/-- The state after a run. -/
theorem run_holds {ops : List Operation} (h : s.Holds env words) (kept : ∀ P ∈ Ps, P.Kept F)
    (eq : s.run Ps ops = some s') :
    Grows env (Tape.words F words ops) s' := by
  induction ops generalizing s' with
  | nil =>
    cases eq
    exact ⟨env, .refl, h⟩
  | cons op rest ih =>
    unfold run at eq
    split at eq
    · rename_i t found
      obtain ⟨env', one, held⟩ := ih found
      obtain ⟨env'', two, held⟩ := step_holds held kept eq
      exact ⟨env'', one.trans two, held⟩
    · contradiction

end Domain

end BtcLean.Impl.ISA.Tape
