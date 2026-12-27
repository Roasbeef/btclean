import BtcLean.Impl.ISA.Tape.Terms
import BtcLean.Impl.ISA.Tape.Bounded

/-!
  # Integers with a polynomial and bounds

  Checked claims:
  * Sums, differences, multiples and products of integers have the computed polynomials and
    bounds.
-/

namespace BtcLean.Impl.ISA.Tape

namespace Num

/-- The description fits an integer. -/
structure Is (ρ : Nat → Option Int) (x : Num) (v : Int) : Prop where
  /-- The polynomial has this value. -/
  value : Terms.value ρ x.terms = some v
  /-- The lower bound. -/
  low : x.low ≤ v
  /-- The upper bound. -/
  high : v ≤ x.high

/-- Evaluate a description. -/
def force {α : Type} (x : Num) (k : Num → α) : α :=
  x.terms.force fun p => forceInt x.low fun l => forceInt x.high fun h => k ⟨p, l, h⟩

/-- Evaluation does not change the result. -/
theorem force_eq {α : Type} (x : Num) (k : Num → α) : x.force k = k x := by
  rw [force, Terms.force_eq, forceInt_eq, forceInt_eq]

/-- A constant. -/
def const (c : Int) : Num := ⟨Terms.put 0 c [], c, c⟩

/-- The sum. -/
def add (x y : Num) : Num := ⟨x.terms.add y.terms, x.low + y.low, x.high + y.high⟩

/-- The negative number. -/
def neg (x : Num) : Num := ⟨x.terms.scale (-1), -x.high, -x.low⟩

/-- The difference. -/
def sub (x y : Num) : Num :=
  ⟨x.terms.add (y.terms.scale (-1)), x.low - y.high, x.high - y.low⟩

/-- The product with a natural number. -/
def scale (c : Nat) (x : Num) : Num := ⟨x.terms.scale c, c * x.low, c * x.high⟩

/-- The known value of a constant. -/
def constant (x : Num) : Option Int := match same x.low x.high with
  | true => some x.low
  | false => none

/-- The smaller integer. -/
def least (x y : Int) : Int := match atMost x y with
  | true => x
  | false => y

/-- The larger integer. -/
def most (x y : Int) : Int := match atMost x y with
  | true => y
  | false => x

/-- Bounds for the product with a constant. -/
def stretch (c l h : Int) : Int × Int := match atMost 0 c with
  | true => (c * l, c * h)
  | false => (c * h, c * l)

/-- Bounds for a product. -/
def across (l h l' h' : Int) : Int × Int := match atMost 0 l && atMost 0 l' with
  | true => (l * l', h * h')
  | false => (least (least (l * l') (l * h')) (least (h * l') (h * h')),
      most (most (l * l') (l * h')) (most (h * l') (h * h')))

/-- The product with an integer. -/
def times (c : Int) (x : Num) : Num :=
  ⟨x.terms.scale c, (stretch c x.low x.high).1, (stretch c x.low x.high).2⟩

/-- The product, if it is linear or quadratic. -/
def mul (x y : Num) : Option Num := match x.constant, y.constant with
  | some c, _ => some (y.times c)
  | _, some c => some (x.times c)
  | _, _ => match x.terms.linear && y.terms.linear with
    | true => some ⟨x.terms.times y.terms, (across x.low x.high y.low y.high).1,
        (across x.low x.high y.low y.high).2⟩
    | false => none

variable {ρ σ : Nat → Option Int} {x y z : Num} {v w c : Int}

/-- More unknowns do not matter. -/
theorem Is.mono (h : x.Is ρ v) (more : ∀ i x, ρ i = some x → σ i = some x) : x.Is σ v :=
  ⟨Terms.value_mono more h.value, h.low, h.high⟩

/-- A constant describes itself. -/
theorem const_is (ρ : Nat → Option Int) (c : Int) : (const c).Is ρ c := by
  refine ⟨?_, le_rfl, le_rfl⟩
  rw [const, Terms.value_put (m := 1) (v := 0) (by simp [Terms.monomial, Terms.unknown]) rfl]
  simp

/-- The description of a sum. -/
theorem Is.add (hx : x.Is ρ v) (hy : y.Is ρ w) : (x.add y).Is ρ (v + w) :=
  ⟨Terms.value_add hx.value hy.value, add_le_add hx.low hy.low, add_le_add hx.high hy.high⟩

/-- The description of a negative number. -/
theorem Is.neg (hx : x.Is ρ v) : x.neg.Is ρ (-v) := by
  refine ⟨?_, neg_le_neg hx.high, neg_le_neg hx.low⟩
  rw [Num.neg, Terms.value_scale _ hx.value]
  simp

/-- The description of a difference. -/
theorem Is.sub (hx : x.Is ρ v) (hy : y.Is ρ w) : (x.sub y).Is ρ (v - w) := by
  refine ⟨?_, sub_le_sub hx.low hy.high, sub_le_sub hx.high hy.low⟩
  rw [Num.sub, Terms.value_add hx.value (Terms.value_scale _ hy.value)]
  congr 1
  ring

/-- The description of a multiple. -/
theorem Is.scale (hx : x.Is ρ v) (c : Nat) : (x.scale c).Is ρ (c * v) :=
  ⟨Terms.value_scale _ hx.value, mul_le_mul_of_nonneg_left hx.low (Int.natCast_nonneg c),
    mul_le_mul_of_nonneg_left hx.high (Int.natCast_nonneg c)⟩

/-- A constant has its value. -/
theorem Is.constant (hx : x.Is ρ v) (h : x.constant = some c) : v = c := by
  unfold Num.constant at h
  split at h
  · rename_i eq
    cases h
    have := eq_of_same eq
    exact le_antisymm (this ▸ hx.high) hx.low
  · contradiction

theorem least_le : least v w ≤ v ∧ least v w ≤ w := by
  unfold least
  split
  · exact ⟨le_rfl, le_of_atMost ‹_›⟩
  · exact ⟨le_of_not_atMost ‹_›, le_rfl⟩

theorem le_most : v ≤ most v w ∧ w ≤ most v w := by
  unfold most
  split
  · exact ⟨le_of_atMost ‹_›, le_rfl⟩
  · exact ⟨le_rfl, le_of_not_atMost ‹_›⟩

/-- The bounds hold for the product with a constant. -/
theorem stretch_bounds {l h : Int} (low : l ≤ v) (high : v ≤ h) :
    (stretch c l h).1 ≤ c * v ∧ c * v ≤ (stretch c l h).2 := by
  unfold stretch
  split
  · have := le_of_atMost ‹_›
    exact ⟨mul_le_mul_of_nonneg_left low this, mul_le_mul_of_nonneg_left high this⟩
  · have := le_of_not_atMost ‹_›
    exact ⟨mul_le_mul_of_nonpos_left high this, mul_le_mul_of_nonpos_left low this⟩

/-- A linear function lies between its values at the ends. -/
private theorem edge {l h : Int} (low : l ≤ v) (high : v ≤ h) :
    (l * w ≤ v * w ∨ h * w ≤ v * w) ∧ (v * w ≤ l * w ∨ v * w ≤ h * w) := by
  rcases le_total 0 w with pos | neg
  · exact ⟨.inl (mul_le_mul_of_nonneg_right low pos), .inr (mul_le_mul_of_nonneg_right high pos)⟩
  · exact ⟨.inr (mul_le_mul_of_nonpos_right high neg), .inl (mul_le_mul_of_nonpos_right low neg)⟩

/-- The bounds hold for the product. -/
theorem across_bounds {l h l' h' : Int} (low : l ≤ v) (high : v ≤ h) (low' : l' ≤ w)
    (high' : w ≤ h') : (across l h l' h').1 ≤ v * w ∧ v * w ≤ (across l h l' h').2 := by
  unfold across
  split
  · rename_i pos
    rw [Bool.and_eq_true] at pos
    have one := le_of_atMost pos.1
    have two := le_of_atMost pos.2
    exact ⟨mul_le_mul low low' two (one.trans low),
      mul_le_mul high high' (two.trans low') ((one.trans low).trans high)⟩
  · obtain ⟨a, b⟩ := least_le (v := least (l * l') (l * h')) (w := least (h * l') (h * h'))
    obtain ⟨a1, a2⟩ := least_le (v := l * l') (w := l * h')
    obtain ⟨b1, b2⟩ := least_le (v := h * l') (w := h * h')
    obtain ⟨c, d⟩ := le_most (v := most (l * l') (l * h')) (w := most (h * l') (h * h'))
    obtain ⟨c1, c2⟩ := le_most (v := l * l') (w := l * h')
    obtain ⟨d1, d2⟩ := le_most (v := h * l') (w := h * h')
    have side := edge (w := w) low high
    have one := edge (w := l) low' high'
    have two := edge (w := h) low' high'
    rw [mul_comm l', mul_comm h', mul_comm w] at one two
    dsimp only
    omega

/-- The description of a product with a constant. -/
theorem Is.times (hx : x.Is ρ v) (c : Int) : (x.times c).Is ρ (c * v) :=
  have := stretch_bounds (c := c) hx.low hx.high
  ⟨Terms.value_scale _ hx.value, this.1, this.2⟩

/-- The description of a product. -/
theorem Is.mul (hx : x.Is ρ v) (hy : y.Is ρ w) (h : x.mul y = some z) : z.Is ρ (v * w) := by
  unfold Num.mul at h
  split at h
  · rename_i c eq
    cases h
    obtain rfl := hx.constant eq
    exact hy.times _
  · rename_i c eq _
    cases h
    obtain rfl := hy.constant eq
    rw [mul_comm v]
    exact hx.times _
  · split at h
    · rename_i flat
      cases h
      rw [Bool.and_eq_true] at flat
      have := across_bounds hx.low hx.high hy.low hy.high
      exact ⟨Terms.value_times hx.value hy.value flat.1 flat.2, this.1, this.2⟩
    · contradiction

end Num

end BtcLean.Impl.ISA.Tape
