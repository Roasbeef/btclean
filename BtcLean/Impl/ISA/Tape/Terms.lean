import BtcLean.Impl.ISA.Tape.Integer
import Mathlib.Tactic.Ring

/-!
  # Integer polynomials for the kernel

  A polynomial is a list of monomials with integer coefficients. A monomial is a constant, one
  unknown or the product of two unknowns, and a number encodes it. The kernel computes with these
  lists, so all functions are structural.

  Checked claims:
  * The sum, the multiple, the product and the division by a power of two have the values that
    their names say.
-/

namespace BtcLean.Impl.ISA.Tape

open BtcLean.Impl.ISA.Reflect (forceNat forceNat_eq)

/-- A polynomial. The monomials increase. -/
abbrev Terms := List (Nat × Int)

namespace Terms

/-- The number of unknowns is smaller than this. -/
def width : Nat := 65536

/-- The value of an unknown. Number 0 stands for the constant 1. -/
def unknown (ρ : Nat → Option Int) : Nat → Option Int
  | 0 => some 1
  | i + 1 => ρ i

/-- The value of a monomial. -/
def monomial (ρ : Nat → Option Int) (k : Nat) : Option Int :=
  match unknown ρ (k % width), unknown ρ (k / width) with
  | some x, some y => some (x * y)
  | _, _ => none

/-- The value of a polynomial. -/
def value (ρ : Nat → Option Int) : Terms → Option Int
  | [] => some 0
  | (k, c) :: rest => match monomial ρ k, value ρ rest with
    | some x, some v => some (c * x + v)
    | _, _ => none

/-- Evaluate a polynomial. -/
def force {α : Type} : Terms → (Terms → α) → α
  | [], k => k []
  | (i, c) :: rest, k => forceNat i fun i => forceInt c fun c =>
    force rest fun rest => k ((i, c) :: rest)

/-- A monomial in front of a polynomial, unless its coefficient is zero. -/
def put (k : Nat) (c : Int) (rest : Terms) : Terms := forceInt c fun c => match c with
  | .ofNat 0 => rest
  | c => (k, c) :: rest

/-- Add one monomial. The function `rest` adds the larger ones. -/
def addOne (k : Nat) (c : Int) (rest : Terms → Terms) : Terms → Terms
  | [] => (k, c) :: rest []
  | (l, d) :: q => match Nat.blt l k with
    | true => (l, d) :: addOne k c rest q
    | false => match l.beq k with
      | true => put k (c + d) (rest q)
      | false => (k, c) :: rest ((l, d) :: q)

/-- The sum. -/
def add : Terms → Terms → Terms
  | [], q => q
  | (k, c) :: p, q => addOne k c (add p) q

/-- A multiple. -/
def scale (a : Int) : Terms → Terms
  | [] => []
  | (k, c) :: p => put k (a * c) (scale a p)

/-- The product of two unknowns or constants. -/
def join (k l : Nat) : Nat := match k, l with
  | 0, l => l
  | k, 0 => k
  | k, l => match Nat.ble k l with
    | true => l * width + k
    | false => k * width + l

/-- The product with one unknown. -/
def scaleBy (k : Nat) (a : Int) : Terms → Terms
  | [] => []
  | (l, c) :: p => put (join k l) (a * c) (scaleBy k a p)

/-- The polynomial has no products. -/
def linear (p : Terms) : Bool := p.all fun t => Nat.blt t.1 width

/-- The product of two polynomials without products. -/
def times : Terms → Terms → Terms
  | [], _ => []
  | (k, a) :: p, q => add (scaleBy k a q) (times p q)

/-- The coefficient divided by `2 ^ (s + 1)`, to the nearest integer. -/
def round (s : Nat) (c : Int) : Int := (c + (1 <<< s : Nat)) >>> (s + 1)

/-- The nearest multiple of `2 ^ (s + 1)`, divided by this power. -/
def quotient (s : Nat) : Terms → Terms
  | [] => []
  | (k, c) :: p => put k (round s c) (quotient s p)

/-- What the nearest multiple leaves. -/
def rest (s : Nat) : Terms → Terms
  | [] => []
  | (k, c) :: p => put k (c - round s c * (2 <<< s : Nat)) (rest s p)

/-- Compare two polynomials. -/
def beq : Terms → Terms → Bool
  | [], [] => true
  | (k, c) :: p, (l, d) :: q => match k.beq l with
    | true => match same c d with
      | true => beq p q
      | false => false
    | false => false
  | _, _ => false

variable {ρ σ : Nat → Option Int} {p q : Terms} {x y a c : Int} {k l s : Nat}

/-- Evaluation does not change the result. -/
theorem force_eq {α : Type} (p : Terms) (k : Terms → α) : force p k = k p := by
  induction p generalizing k with
  | nil => rfl
  | cons t rest ih => rw [force, forceNat_eq, forceInt_eq, ih]

/-- Polynomials that compare equal are equal. -/
theorem eq_of_beq : ∀ {p q : Terms}, beq p q = true → p = q
  | [], [], _ => rfl
  | [], _ :: _, h => by contradiction
  | _ :: _, [], h => by contradiction
  | (k, c) :: p, (l, d) :: q, h => by
    unfold beq at h
    split at h <;> try contradiction
    rename_i one
    rw [Nat.eq_of_beq_eq_true one]
    split at h <;> try contradiction
    rename_i two
    rw [eq_of_same two, eq_of_beq h]

/-- The value of a polynomial with a first monomial. -/
theorem value_cons : value ρ ((k, c) :: p) = some x ↔
    ∃ m v, monomial ρ k = some m ∧ value ρ p = some v ∧ x = c * m + v := by
  rw [value]
  constructor
  · intro h
    split at h
    · rename_i m v one two
      exact ⟨m, v, one, two, (Option.some.inj h).symm⟩
    · contradiction
  · rintro ⟨m, v, one, two, rfl⟩
    rw [one, two]

private theorem unknown_mono (more : ∀ i x, ρ i = some x → σ i = some x) :
    unknown ρ k = some x → unknown σ k = some x := by
  cases k with
  | zero => exact id
  | succ i => exact more i x

private theorem monomial_iff : monomial ρ k = some x ↔
    ∃ y z, unknown ρ (k % width) = some y ∧ unknown ρ (k / width) = some z ∧ x = y * z := by
  unfold monomial
  constructor
  · intro h
    split at h
    · rename_i y z one two
      exact ⟨y, z, one, two, (Option.some.inj h).symm⟩
    · contradiction
  · rintro ⟨y, z, one, two, rfl⟩
    rw [one, two]

/-- More unknowns do not change the value of a monomial. -/
theorem monomial_mono (more : ∀ i x, ρ i = some x → σ i = some x) (h : monomial ρ k = some x) :
    monomial σ k = some x := by
  obtain ⟨y, z, one, two, rfl⟩ := monomial_iff.mp h
  exact monomial_iff.mpr ⟨y, z, unknown_mono more one, unknown_mono more two, rfl⟩

/-- More unknowns do not change the value of a polynomial. -/
theorem value_mono (more : ∀ i x, ρ i = some x → σ i = some x) (h : value ρ p = some x) :
    value σ p = some x := by
  induction p generalizing x with
  | nil => exact h
  | cons t p ih =>
    obtain ⟨m, v, one, two, rfl⟩ := value_cons.mp h
    exact value_cons.mpr ⟨m, v, monomial_mono more one, ih two, rfl⟩

/-- The value with one more monomial. -/
theorem value_put {m v : Int} (one : monomial ρ k = some m) (two : value ρ p = some v) :
    value ρ (put k c p) = some (c * m + v) := by
  unfold put
  rw [forceInt_eq]
  split
  · rw [two]
    simp
  · exact value_cons.mpr ⟨m, v, one, two, rfl⟩

private theorem value_addOne {more : Terms → Terms} {m v : Int} (one : monomial ρ k = some m)
    (add : ∀ q y, value ρ q = some y → value ρ (more q) = some (v + y)) :
    ∀ {q : Terms} {y : Int}, value ρ q = some y →
      value ρ (addOne k c more q) = some (c * m + v + y)
  | [], y, h => by
    refine value_cons.mpr ⟨m, _, one, add _ _ h, ?_⟩
    ring
  | (l, d) :: q, y, h => by
    obtain ⟨n, w, two, three, rfl⟩ := value_cons.mp h
    unfold addOne
    split
    · refine value_cons.mpr ⟨n, _, two, value_addOne one add three, ?_⟩
      ring
    · split
      · rename_i same
        obtain rfl := Nat.eq_of_beq_eq_true same
        obtain rfl : n = m := Option.some.inj (two.symm.trans one)
        rw [value_put one (add _ _ three)]
        congr 1
        ring
      · refine value_cons.mpr ⟨m, _, one, add _ _ h, ?_⟩
        ring

/-- The sum has the sum of the values. -/
theorem value_add (one : value ρ p = some x) (two : value ρ q = some y) :
    value ρ (add p q) = some (x + y) := by
  induction p generalizing x q y with
  | nil =>
    obtain rfl := Option.some.inj one
    rw [Int.zero_add]
    exact two
  | cons t p ih =>
    obtain ⟨m, v, first, more, rfl⟩ := value_cons.mp one
    exact value_addOne first (fun q y => ih more) two

/-- The multiple has the multiple of the value. -/
theorem value_scale (a : Int) (one : value ρ p = some x) : value ρ (scale a p) = some (a * x) := by
  induction p generalizing x with
  | nil =>
    obtain rfl := Option.some.inj one
    rw [Int.mul_zero]
    rfl
  | cons t p ih =>
    obtain ⟨m, v, first, more, rfl⟩ := value_cons.mp one
    rw [scale, value_put first (ih more)]
    congr 1
    ring

/-- A monomial with one unknown. -/
theorem monomial_small (lt : k < width) : monomial ρ k = unknown ρ k := by
  unfold monomial
  rw [Nat.mod_eq_of_lt lt, Nat.div_eq_of_lt lt]
  cases h : unknown ρ k <;> simp [unknown]

private theorem monomial_pair {m n : Int} (one : unknown ρ k = some m) (two : unknown ρ l = some n)
    (lt : k < width) : monomial ρ (l * width + k) = some (m * n) := by
  refine monomial_iff.mpr ⟨m, n, ?_, ?_, rfl⟩
  · rwa [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt lt]
  · rwa [Nat.mul_comm, Nat.mul_add_div (by decide), Nat.div_eq_of_lt lt, Nat.add_zero]

private theorem monomial_join {m n : Int} (one : monomial ρ k = some m)
    (two : monomial ρ l = some n) (left : k < width) (right : l < width) :
    monomial ρ (join k l) = some (m * n) := by
  have u1 := (monomial_small left).symm.trans one
  have u2 := (monomial_small right).symm.trans two
  unfold join
  split
  · obtain rfl := Option.some.inj u1
    rw [Int.one_mul]
    exact two
  · obtain rfl := Option.some.inj u2
    rw [Int.mul_one]
    exact one
  · split
    · exact monomial_pair u1 u2 left
    · rw [Int.mul_comm]
      exact monomial_pair u2 u1 right

/-- Polynomials without products. -/
theorem linear_cons {t : Nat × Int} :
    linear (t :: p) = true ↔ t.1 < width ∧ linear p = true := by
  simp [linear, Nat.blt_eq]

private theorem value_scaleBy {m : Int} (one : monomial ρ k = some m) (small : k < width)
    (two : value ρ p = some x) (flat : linear p = true) :
    value ρ (scaleBy k a p) = some (a * m * x) := by
  induction p generalizing x with
  | nil =>
    obtain rfl := Option.some.inj two
    rw [Int.mul_zero]
    rfl
  | cons t p ih =>
    obtain ⟨n, v, first, more, rfl⟩ := value_cons.mp two
    obtain ⟨lt, flat⟩ := linear_cons.mp flat
    rw [scaleBy, value_put (monomial_join one first small lt) (ih more flat)]
    congr 1
    ring

/-- The product has the product of the values. -/
theorem value_times (one : value ρ p = some x) (two : value ρ q = some y)
    (left : linear p = true) (right : linear q = true) :
    value ρ (times p q) = some (x * y) := by
  induction p generalizing x with
  | nil =>
    obtain rfl := Option.some.inj one
    rw [Int.zero_mul]
    rfl
  | cons t p ih =>
    obtain ⟨m, v, first, more, rfl⟩ := value_cons.mp one
    obtain ⟨lt, left⟩ := linear_cons.mp left
    rw [times, value_add (value_scaleBy first lt two right) (ih more left)]
    congr 1
    ring

/-- The two parts of a division. -/
theorem value_split (one : value ρ p = some x) : ∃ y z, value ρ (quotient s p) = some y ∧
    value ρ (rest s p) = some z ∧ x = y * (2 <<< s : Nat) + z := by
  induction p generalizing x with
  | nil =>
    obtain rfl := Option.some.inj one
    exact ⟨0, 0, rfl, rfl, by simp⟩
  | cons t p ih =>
    obtain ⟨m, v, first, more, rfl⟩ := value_cons.mp one
    obtain ⟨y, z, left, right, rfl⟩ := ih more
    refine ⟨_, _, value_put first left, value_put first right, ?_⟩
    ring

end Terms

end BtcLean.Impl.ISA.Tape
