import BtcLean.Impl.ISA.Tape.Domain

/-!
  # Division by powers of two

  Two quotients are the same integer if the dividends differ by a multiple of the divisor that
  has a polynomial of its own. The analysis removes such multiples and common factors, and it
  looks for the rest in its list of known quotients. If it finds nothing, the quotient becomes a
  new unknown.

  Checked claims:
  * The result describes the integer part of the quotient.
-/

namespace BtcLean.Impl.ISA.Tape

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Reflect (forceNat forceNat_eq)

/-- Half of an integer, if it is even. -/
def halfInt : Int → Option Int
  | .ofNat n => match (n % 2).beq 0 with
    | true => some (.ofNat (n / 2))
    | false => none
  | .negSucc n => match (n % 2).beq 1 with
    | true => some (.negSucc (n / 2))
    | false => none

/-- Twice the half is the integer. -/
theorem halfInt_eq {x y : Int} (h : halfInt x = some y) : x = 2 * y := by
  unfold halfInt at h
  split at h
  · split at h
    · rename_i n _ even
      cases h
      have := Nat.eq_of_beq_eq_true even
      change (n : Int) = 2 * ((n / 2 : Nat) : Int)
      omega
    · contradiction
  · split at h
    · rename_i n _ odd
      cases h
      have := Nat.eq_of_beq_eq_true odd
      rw [Int.negSucc_eq, Int.negSucc_eq]
      omega
    · contradiction

namespace Terms

/-- Half of a polynomial, if all its coefficients are even. -/
def half : Terms → Option Terms
  | [] => some []
  | (k, c) :: rest => match halfInt c, half rest with
    | some d, some r => some ((k, d) :: r)
    | _, _ => none

/-- Remove common factors two of the dividend and the divisor. -/
def reduce : Nat → Terms → Nat × Terms
  | 0, p => (0, p)
  | k + 1, p => match p.half with
    | some q => q.force fun q => reduce k q
    | none => (k + 1, p)

variable {ρ : Nat → Option Int} {p q : Terms} {v : Int} {k : Nat}

/-- The value of the half. -/
theorem half_value (h : p.half = some q) (hv : p.value ρ = some v) :
    ∃ w, q.value ρ = some w ∧ v = 2 * w := by
  induction p generalizing q v with
  | nil =>
    cases h
    cases hv
    exact ⟨0, rfl, rfl⟩
  | cons t p ih =>
    unfold half at h
    split at h
    · rename_i d r eq more
      cases h
      obtain ⟨m, u, one, two, rfl⟩ := value_cons.mp hv
      obtain ⟨w, eq', rfl⟩ := ih more two
      refine ⟨_, value_cons.mpr ⟨m, w, one, eq', rfl⟩, ?_⟩
      rw [halfInt_eq eq]
      ring
    · contradiction

/-- The quotient does not change. -/
theorem reduce_value (hv : p.value ρ = some v) : ∃ w,
    (reduce k p).2.value ρ = some w ∧ w / 2 ^ (reduce k p).1 = v / 2 ^ k := by
  induction k generalizing p v with
  | zero => exact ⟨v, hv, rfl⟩
  | succ k ih =>
    unfold reduce
    split
    · rename_i q eq
      rw [force_eq]
      obtain ⟨w, hw, rfl⟩ := half_value eq hv
      obtain ⟨u, hu, same⟩ := ih hw
      refine ⟨u, hu, same.trans ?_⟩
      rw [pow_succ, mul_comm (2 ^ k), Int.mul_ediv_mul_of_pos _ _ (by decide)]
    · exact ⟨v, hv, rfl⟩

end Terms

/-- An integer lies between two bounds. -/
def Between (b : Int × Int) (x : Int) : Prop := b.1 ≤ x ∧ x ≤ b.2

namespace Domain

/-- The entry of an unknown. -/
def atom (s : Domain) (i : Nat) : Option Atom := match s.atoms.find (scramble i) with
  | some a => match a.number.beq i with
    | true => some a
    | false => none
  | none => none

/-- Bounds for an unknown or the constant 1. -/
def factor (s : Domain) : Nat → Option (Int × Int)
  | 0 => some (1, 1)
  | i + 1 => match s.atom i with
    | some a => some (a.low, a.high)
    | none => none

/-- Bounds for a monomial. -/
def monomial (s : Domain) (k : Nat) : Option (Int × Int) :=
  match Nat.blt k Terms.width with
  | true => s.factor k
  | false => match s.factor (k % Terms.width), s.factor (k / Terms.width) with
    | some a, some b => some (Num.across a.1 a.2 b.1 b.2)
    | _, _ => none

/-- Bounds for a polynomial. -/
def bounds (s : Domain) : Terms → Option (Int × Int)
  | [] => some (0, 0)
  | (k, c) :: rest => match s.monomial k, bounds s rest with
    | some a, some (l, h) => match Num.stretch c a.1 a.2 with
      | (l', h') => forceInt (l' + l) fun l => forceInt (h' + h) fun h => some (l, h)
    | _, _ => none

/-- The integer part of a quotient of an integer part. -/
def nested (s : Domain) (k : Nat) (p : Terms) : Nat × Terms := match p with
  | [(i + 1, .ofNat 1)] => match Nat.blt (i + 1) Terms.width, s.atom i with
    | true, some a => match a.terms with
      | [] => (k, p)
      | _ => forceNat (a.shift + k) fun k => (k, a.terms)
    | _, _ => (k, p)
  | _ => (k, p)

/-- The polynomial of a known quotient. -/
def recall (s : Domain) (k : Nat) (p : Terms) : Option Terms :=
  match s.facts.find (Fact.key k p) with
  | some f => match f.shift.beq k && f.terms.beq p with
    | true => some f.result
    | false => none
  | none => none

/-- A new unknown for a quotient. -/
def name (s : Domain) (k : Nat) (p : Terms) (l h : Int) : Option (Domain × Terms) :=
  forceNat (s.count + 1) fun n => match Nat.blt n Terms.width with
  | true => some (⟨s.atoms.insert (scramble s.count) ⟨s.count, l, h, k, p⟩, n,
      s.facts.insert (Fact.key k p) ⟨k, p, [(n, 1)]⟩, s.nodes, s.size⟩, [(n, 1)])
  | false => none

/-- The integer part of the quotient of a reduced polynomial. -/
def search (s : Domain) (k : Nat) (p : Terms) : Option (Domain × Terms) :=
  match p with
  | [] => some (s, [])
  | p => match s.nested k p with
    | (k, p) => match s.recall k p with
      | some q => some (s, q)
      | none => match s.bounds p with
        | none => none
        | some (l, h) => forceInt (l >>> k) fun l => forceInt (h >>> k) fun h =>
          match same l h with
          | true => some (s, Terms.put 0 l [])
          | false => s.name k p l h

/-- The integer part of the quotient of a polynomial and `2 ^ (k + 1)`. -/
def divide (s : Domain) (k : Nat) (p : Terms) : Option (Domain × Terms) :=
  match Terms.reduce (k + 1) (p.rest k) with
  | (j, r) => match s.search j r with
    | some (s', q) => ((p.quotient k).add q).force fun q => some (s', q)
    | none => none

/-- The integer part of the quotient of a number and `2 ^ k`. -/
def floor (s : Domain) (x : Num) (k : Nat) : Option (Domain × Num) :=
  forceInt (x.low >>> k) fun l => forceInt (x.high >>> k) fun h =>
  match same l h with
  | true => some (s, .const l)
  | false => match k with
    | 0 => some (s, x)
    | k + 1 => match s.divide k x.terms with
      | some (s', q) => some (s', ⟨q, l, h⟩)
      | none => none

variable {s s' : Domain} {env : List Int} {words : List Word} {k : Nat} {p q : Terms}
  {b : Int × Int} {v : Int}

private theorem shift_eq (x : Int) (k : Nat) : x >>> k = x / 2 ^ k := by
  rw [Int.shiftRight_eq_div_pow]
  norm_cast

theorem atom_holds {i : Nat} {a : Atom} (h : s.Holds env words) (eq : s.atom i = some a) :
    ∃ x, pick env i = some x ∧ a.Holds (pick env) x := by
  unfold atom at eq
  split at eq
  · rename_i a' found
    split at eq
    · rename_i same
      cases eq
      obtain ⟨x, hx⟩ := h.atoms.find found
      exact ⟨x, Nat.eq_of_beq_eq_true same ▸ hx.value, hx⟩
    · contradiction
  · contradiction

theorem factor_between {i : Nat} (h : s.Holds env words) (eq : s.factor i = some b) :
    ∃ x, Terms.unknown (pick env) i = some x ∧ Between b x := by
  cases i with
  | zero =>
    cases eq
    exact ⟨1, rfl, le_rfl, le_rfl⟩
  | succ i =>
    change (match s.atom i with
      | some a => some (a.low, a.high)
      | none => none) = some b at eq
    split at eq
    · rename_i a found
      cases eq
      obtain ⟨x, value, hx⟩ := atom_holds h found
      exact ⟨x, value, hx.low, hx.high⟩
    · contradiction

theorem monomial_between (h : s.Holds env words) (eq : s.monomial k = some b) :
    ∃ x, Terms.monomial (pick env) k = some x ∧ Between b x := by
  unfold monomial at eq
  split at eq
  · rename_i lt
    obtain ⟨x, value, hx⟩ := factor_between h eq
    exact ⟨x, (Terms.monomial_small (Nat.blt_eq.mp lt)).trans value, hx⟩
  · split at eq
    · rename_i a c one two
      obtain ⟨x, hx, bx⟩ := factor_between h one
      obtain ⟨y, hy, by_⟩ := factor_between h two
      cases eq
      exact ⟨x * y, by rw [Terms.monomial, hx, hy], Num.across_bounds bx.1 bx.2 by_.1 by_.2⟩
    · contradiction

theorem bounds_between (h : s.Holds env words) (eq : s.bounds p = some b) :
    ∃ v, p.value (pick env) = some v ∧ Between b v := by
  induction p generalizing b with
  | nil =>
    cases eq
    exact ⟨0, rfl, le_rfl, le_rfl⟩
  | cons t p ih =>
    unfold bounds at eq
    split at eq
    · rename_i a l r one two
      obtain ⟨m, hm, bm⟩ := monomial_between h one
      obtain ⟨u, hu, bu⟩ := ih two
      have bs := Num.stretch_bounds (c := t.2) bm.1 bm.2
      generalize Num.stretch t.2 a.1 a.2 = w at eq bs
      obtain ⟨l', r'⟩ := w
      dsimp only at eq
      rw [forceInt_eq, forceInt_eq] at eq
      cases eq
      exact ⟨_, Terms.value_cons.mpr ⟨m, u, hm, hu, rfl⟩, add_le_add bs.1 bu.1,
        add_le_add bs.2 bu.2⟩
    · contradiction

theorem nested_value (h : s.Holds env words) (hv : p.value (pick env) = some v) :
    ∃ w, (s.nested k p).2.value (pick env) = some w ∧ w / 2 ^ (s.nested k p).1 = v / 2 ^ k := by
  unfold nested
  split
  · rename_i i
    split
    · rename_i a small found
      split
      · exact ⟨v, hv, rfl⟩
      · rename_i ne
        rw [forceNat_eq]
        obtain ⟨x, value, hx⟩ := atom_holds h found
        obtain ⟨u, hu, div⟩ := hx.quotient ne
        refine ⟨u, hu, ?_⟩
        obtain ⟨m, z, one, two, rfl⟩ := Terms.value_cons.mp hv
        cases two
        rw [Terms.monomial_small (Nat.blt_eq.mp small)] at one
        obtain rfl : x = m := Option.some.inj (value.symm.trans one)
        change u / 2 ^ (a.shift + k) = (1 * x + 0) / 2 ^ k
        rw [one_mul, add_zero, ← div, pow_add, Int.ediv_ediv_of_nonneg (by positivity)]
    · exact ⟨v, hv, rfl⟩
  · exact ⟨v, hv, rfl⟩

theorem recall_value (h : s.Holds env words) (eq : s.recall k p = some q)
    (hv : p.value (pick env) = some v) : q.value (pick env) = some (v / 2 ^ k) := by
  unfold recall at eq
  split at eq
  · rename_i f found
    split at eq
    · rename_i both
      cases eq
      rw [Bool.and_eq_true] at both
      obtain ⟨u, w, one, two, div⟩ := h.facts.find found
      rw [Terms.eq_of_beq both.2, hv] at one
      cases one
      rw [two, ← div, Nat.eq_of_beq_eq_true both.1]
    · contradiction
  · contradiction

/-- The polynomial of one unknown. -/
theorem unit_value {n : Nat} {x : Int} (small : n + 1 < Terms.width)
    (h : pick env n = some x) : Terms.value (pick env) [(n + 1, 1)] = some x := by
  refine Terms.value_cons.mpr ⟨x, 0, (Terms.monomial_small small).trans h, rfl, ?_⟩
  ring

theorem name_holds {l r : Int} (h : s.Holds env words) (eq : s.name k p l r = some (s', q))
    (hv : p.value (pick env) = some v) (low : l ≤ v / 2 ^ k) (high : v / 2 ^ k ≤ r) :
    s'.Holds (v / 2 ^ k :: env) words ∧
      q.value (pick (v / 2 ^ k :: env)) = some (v / 2 ^ k) := by
  unfold name at eq
  rw [forceNat_eq] at eq
  split at eq
  · rename_i small
    cases eq
    have last : pick (v / 2 ^ k :: env) s.count = some (v / 2 ^ k) := h.count ▸ pick_last
    have more : Extends env (v / 2 ^ k :: env) := .cons
    have unit := unit_value (Nat.blt_eq.mp small) last
    refine ⟨⟨congrArg (· + 1) h.count, h.size, ?_, ?_, ?_⟩, unit⟩
    · exact (h.atoms.mono fun a ⟨x, hx⟩ => ⟨x, hx.mono more⟩).insert
        ⟨_, last, low, high, fun _ => ⟨v, Terms.value_mono more hv, rfl⟩⟩
    · exact (h.facts.mono fun f hf => hf.mono more).insert
        ⟨v, _, Terms.value_mono more hv, unit, rfl⟩
    · exact h.nodes.mono fun t ht => ht.mono more
  · contradiction

theorem search_holds (h : s.Holds env words) (eq : s.search k p = some (s', q))
    (hv : p.value (pick env) = some v) : ∃ env', Extends env env' ∧ s'.Holds env' words ∧
      q.value (pick env') = some (v / 2 ^ k) := by
  unfold search at eq
  split at eq
  · cases eq
    cases hv
    exact ⟨env, .refl, h, by rw [Int.zero_ediv]; rfl⟩
  · obtain ⟨w, hw, same_⟩ := nested_value (k := k) h hv
    generalize s.nested k p = both at eq hw same_
    obtain ⟨k', p'⟩ := both
    dsimp only at eq hw same_
    rw [← same_]
    split at eq
    · rename_i q' found
      cases eq
      exact ⟨env, .refl, h, recall_value h found hw⟩
    · split at eq
      · contradiction
      · rename_i l r limits
        rw [forceInt_eq, forceInt_eq] at eq
        obtain ⟨w', hw', low, high⟩ := bounds_between h limits
        obtain rfl := Option.some.inj (hw.symm.trans hw')
        have pos : (0 : Int) < 2 ^ k' := by positivity
        have low' : l >>> k' ≤ w / 2 ^ k' := shift_eq l k' ▸ Int.ediv_le_ediv pos low
        have high' : w / 2 ^ k' ≤ r >>> k' := shift_eq r k' ▸ Int.ediv_le_ediv pos high
        split at eq
        · rename_i equal
          cases eq
          have equal := eq_of_same equal
          refine ⟨env, .refl, h, ?_⟩
          exact (Num.const_is (pick env) _).value.trans
            (congrArg some (le_antisymm low' (equal ▸ high')))
        · obtain ⟨held, value⟩ := name_holds h eq hw low' high'
          exact ⟨_, .cons, held, value⟩

theorem divide_holds (h : s.Holds env words) (eq : s.divide k p = some (s', q))
    (hv : p.value (pick env) = some v) : ∃ env', Extends env env' ∧ s'.Holds env' words ∧
      q.value (pick env') = some (v / 2 ^ (k + 1)) := by
  unfold divide at eq
  obtain ⟨y, z, hy, hz, rfl⟩ := Terms.value_split (s := k) hv
  obtain ⟨w, hw, div⟩ := Terms.reduce_value (k := k + 1) hz
  generalize Terms.reduce (k + 1) (p.rest k) = both at eq hw div
  obtain ⟨j, r⟩ := both
  dsimp only at eq hw div
  split at eq
  · rename_i s'' q' found
    rw [Terms.force_eq] at eq
    cases eq
    obtain ⟨env', more, held, value⟩ := search_holds h found hw
    refine ⟨env', more, held, ?_⟩
    rw [Terms.value_add (Terms.value_mono more hy) value, div]
    congr 1
    have two : ((2 <<< k : Nat) : Int) = 2 ^ (k + 1) := by
      rw [Nat.shiftLeft_eq, pow_succ, mul_comm]
      norm_cast
    rw [two, add_comm (y * _), Int.add_mul_ediv_right _ _ (by positivity)]
    ring
  · contradiction

/-- The result describes the integer part of the quotient. -/
theorem floor_holds {x y : Num} (h : s.Holds env words) (eq : s.floor x k = some (s', y))
    (hx : x.Is (pick env) v) : ∃ env', Extends env env' ∧ s'.Holds env' words ∧
      y.Is (pick env') (v / 2 ^ k) := by
  unfold floor at eq
  rw [forceInt_eq, forceInt_eq] at eq
  have pos : (0 : Int) < 2 ^ k := by positivity
  have low : x.low >>> k ≤ v / 2 ^ k := shift_eq x.low k ▸ Int.ediv_le_ediv pos hx.low
  have high : v / 2 ^ k ≤ x.high >>> k := shift_eq x.high k ▸ Int.ediv_le_ediv pos hx.high
  split at eq
  · rename_i equal
    cases eq
    have equal := eq_of_same equal
    refine ⟨env, .refl, h, ?_⟩
    rw [show v / 2 ^ k = x.low >>> k from le_antisymm (equal ▸ high) low]
    exact Num.const_is _ _
  · split at eq
    · cases eq
      exact ⟨env, .refl, h, by simpa using hx⟩
    · split at eq
      · rename_i found
        cases eq
        obtain ⟨env', more, held, value⟩ := divide_holds h found hx.value
        exact ⟨env', more, held, value, low, high⟩
      · contradiction

end Domain

end BtcLean.Impl.ISA.Tape
