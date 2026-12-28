import BtcLean.Impl.ISA.Secp.Divsteps
import Mathlib.Logic.Relation

/-!
  # A batch of division steps

  libsecp256k1 does 62 division steps at once on the low bits of `f` and `g`, and keeps the matrix
  that does the same to the full numbers.

  Checked claims:
  * `Batch.start`: the state at the first cancellation, after the factors of two of `g` are gone.
  * `Batch.cancel`: one iteration of the loop keeps the matrix and its bound.
  * `Chain.gcd`, `Chain.within`: a run of steps keeps the greatest common divisor and the bounds.
-/

namespace BtcLean.Impl.ISA.Secp.Divsteps

/-- A run of division steps. -/
def Chain : State → State → Prop := Relation.ReflTransGen Step

variable {s t : State} {B n : Nat}

/-- A run of steps keeps `f` odd, the bounds of the numbers and the bounds of the counter. -/
theorem Chain.within (run : Chain s t) (h : Within B s) (small : B ≤ 2 ^ n) (kept : Kept n s) :
    Within B t ∧ Kept n t := by
  induction run with
  | refl => exact ⟨h, kept⟩
  | tail _ step ih => exact ⟨step.bound ih.1, step.kept ih.1 small ih.2⟩

/-- A run of steps keeps the greatest common divisor. -/
theorem Chain.gcd (run : Chain s t) (odd : s.f % 2 = 1) :
    t.f % 2 = 1 ∧ Int.gcd t.f t.g = Int.gcd s.f s.g := by
  induction run with
  | refl => exact ⟨odd, rfl⟩
  | tail _ step ih => exact ⟨step.odd ih.1, (step.gcd ih.1).trans ih.2⟩

/-- Factors of two of `g` go one at a time. -/
theorem halves : ∀ (z : Nat) (s : State), s.g ≠ 0 → (2 : Int) ^ z ∣ s.g →
    Chain s ⟨s.eta - z, s.f, s.g / 2 ^ z⟩
  | 0, s, _, _ => by
    have same : (⟨s.eta - (0 : Nat), s.f, s.g / 2 ^ 0⟩ : State) = s := by simp
    rw [same]
    exact .refl
  | z + 1, s, nonzero, div => by
    have two : (2 : Int) ∣ s.g := (dvd_pow_self 2 (Nat.succ_ne_zero z)).trans div
    have step : Step s ⟨s.eta - 1, s.f, s.g / 2⟩ :=
      .inl ⟨nonzero, Int.emod_eq_zero_of_dvd two, rfl⟩
    have again : s.g / 2 ≠ 0 := by
      obtain ⟨q, eq⟩ := two
      omega
    have rest : (2 : Int) ^ z ∣ s.g / 2 := by
      obtain ⟨q, eq⟩ := div
      refine ⟨q, ?_⟩
      rw [eq, pow_succ', mul_assoc, Int.mul_ediv_cancel_left _ (by decide)]
    have run := halves z ⟨s.eta - 1, s.f, s.g / 2⟩ again rest
    have same : (⟨s.eta - 1 - z, s.f, s.g / 2 / 2 ^ z⟩ : State) =
        ⟨s.eta - (z + 1 : Nat), s.f, s.g / 2 ^ (z + 1)⟩ := by
      rw [show s.eta - 1 - (z : Int) = s.eta - (z + 1 : Nat) by push_cast; ring,
        Int.ediv_ediv_of_nonneg (by decide), ← pow_succ']
    rw [← same]
    exact .head step run

/-- A batch from `s0` after `62 - i` of its steps. The state is `s`, and the matrix takes the
numbers of `s0` to those of `s`. The counter of `s` counts only while `g` is not zero. -/
structure Batch (s0 s : State) (i : Nat) (u v q r : Int) : Prop where
  /-- Division steps lead from the start to the state. -/
  run : ∃ e, Chain s0 ⟨e, s.f, s.g⟩ ∧ (s.g ≠ 0 → e = s.eta)
  /-- Steps that are left. -/
  left : i ≤ 62
  /-- The first row of the matrix is bounded. -/
  first : |u| + |v| ≤ 2 ^ (62 - i)
  /-- The second row of the matrix is bounded. -/
  second : |q| + |r| ≤ 2 ^ (62 - i)
  /-- The first row gives `f`. -/
  f : u * s0.f + v * s0.g = s.f * 2 ^ (62 - i)
  /-- The second row gives `g`. -/
  g : q * s0.f + r * s0.g = s.g * 2 ^ (62 - i)

variable {s0 : State} {i k z : Nat} {u v q r w : Int}

/-- A state with the same numbers after `z` halvings of an even `g`. -/
private theorem halved (run : ∃ e, Chain s0 ⟨e, s.f, s.g⟩ ∧ (s.g ≠ 0 → e = s.eta))
    (div : (2 : Int) ^ z ∣ s.g) :
    ∃ e, Chain s0 ⟨e, s.f, s.g / 2 ^ z⟩ ∧ (s.g / 2 ^ z ≠ 0 → e = s.eta - z) := by
  obtain ⟨e, chain, same⟩ := run
  by_cases zero : s.g = 0
  · refine ⟨e, ?_, fun nonzero => absurd (by rw [zero]; exact Int.zero_ediv _) nonzero⟩
    rw [zero, Int.zero_ediv]
    rwa [zero] at chain
  · rw [same zero] at chain
    exact ⟨_, Relation.ReflTransGen.trans chain (halves z ⟨s.eta, s.f, s.g⟩ zero div),
      fun _ => rfl⟩

/-- The first state of a batch: `z` factors of two of `g` are gone. -/
theorem Batch.start (s : State) (le : z ≤ 62) (div : (2 : Int) ^ z ∣ s.g) :
    Batch s ⟨s.eta - z, s.f, s.g / 2 ^ z⟩ (62 - z) (2 ^ z) 0 0 1 := by
  have back : 62 - (62 - z) = z := by omega
  refine ⟨?_, by omega, ?_, ?_, ?_, ?_⟩
  · exact halved (s0 := s) (s := s) ⟨s.eta, .refl, fun _ => rfl⟩ div
  · rw [back, abs_zero, add_zero, abs_of_nonneg (by positivity)]
  · rw [back, abs_zero, abs_one, zero_add]
    exact one_le_pow₀ (by decide)
  · rw [back, zero_mul, add_zero, mul_comm]
  · rw [back, zero_mul, zero_add, one_mul]
    exact (Int.ediv_mul_cancel div).symm

/-- The matrix after the numbers change places, if they do. -/
private theorem turned_matrix (h : Batch s0 s i u v q r) {u' v' q' r' : Int}
    (matrix : (u', v', q', r') = if s.eta < 0 then (q, r, -u, -v) else (u, v, q, r)) :
    |u'| + |v'| ≤ 2 ^ (62 - i) ∧ |q'| + |r'| ≤ 2 ^ (62 - i) ∧
      u' * s0.f + v' * s0.g = (turned s).f * 2 ^ (62 - i) ∧
      q' * s0.f + r' * s0.g = (turned s).g * 2 ^ (62 - i) := by
  unfold turned
  by_cases sign : s.eta < 0
  · rw [ite_eq_left sign] at matrix ⊢
    obtain ⟨rfl, rfl, rfl, rfl⟩ : u' = q ∧ v' = r ∧ q' = -u ∧ r' = -v := by
      simpa only [Prod.mk.injEq] using matrix
    refine ⟨h.second, by rw [abs_neg, abs_neg]; exact h.first, h.g, ?_⟩
    change -u * s0.f + -v * s0.g = -s.f * 2 ^ (62 - i)
    rw [neg_mul, neg_mul, neg_mul, ← neg_add, h.f]
  · rw [ite_eq_right sign] at matrix ⊢
    obtain ⟨rfl, rfl, rfl, rfl⟩ : u' = u ∧ v' = v ∧ q' = q ∧ r' = r := by
      simpa only [Prod.mk.injEq] using matrix
    exact ⟨h.first, h.second, h.f, h.g⟩

/-- One iteration of the loop: the numbers change places if the counter is negative, `w` times
`f` goes to `g` so that `k` bits become zero, and then `z` factors of two of `g` go. -/
theorem Batch.cancel (h : Batch s0 s i u v q r) (odd : s.g % 2 = 1) (one : 1 ≤ k)
    (fits : (k : Int) ≤ (turned s).eta + 1) (more : k ≤ z) (most : z ≤ i) (low : 0 ≤ w)
    (high : w < 2 ^ k) (div : (2 : Int) ^ z ∣ (turned s).g + w * (turned s).f)
    {u' v' q' r' : Int}
    (matrix : (u', v', q', r') = if s.eta < 0 then (q, r, -u, -v) else (u, v, q, r)) :
    Batch s0 ⟨(turned s).eta - z, (turned s).f, ((turned s).g + w * (turned s).f) / 2 ^ z⟩
      (i - z) (u' * 2 ^ z) (v' * 2 ^ z) (q' + w * u') (r' + w * v') := by
  obtain ⟨first, second, f, g⟩ := turned_matrix h matrix
  have left := h.left
  have steps : 62 - (i - z) = 62 - i + z := by omega
  have pos : (0 : Int) < 2 ^ z := by positivity
  refine ⟨?_, by omega, ?_, ?_, ?_, ?_⟩
  · have part : (2 : Int) ^ k ∣ (turned s).g + w * (turned s).f :=
      (pow_dvd_pow 2 more).trans div
    have split : (2 : Int) ^ z = 2 ^ k * 2 ^ (z - k) := by
      rw [← pow_add, show k + (z - k) = z by omega]
    have rest : (2 : Int) ^ (z - k) ∣ ((turned s).g + w * (turned s).f) / 2 ^ k := by
      obtain ⟨c, eq⟩ := div
      refine ⟨c, ?_⟩
      rw [eq, split, mul_assoc, Int.mul_ediv_cancel_left _ (by positivity)]
    have whole : ((turned s).g + w * (turned s).f) / 2 ^ k / 2 ^ (z - k) =
        ((turned s).g + w * (turned s).f) / 2 ^ z := by
      rw [Int.ediv_ediv_of_nonneg (by positivity), ← split]
    obtain ⟨e, chain, same⟩ := h.run
    have nonzero : s.g ≠ 0 := by omega
    rw [same nonzero] at chain
    have step : Step s ⟨(turned s).eta - k, (turned s).f,
        ((turned s).g + w * (turned s).f) / 2 ^ k⟩ :=
      .inr ⟨odd, k, w, one, fits, low, high, part, rfl⟩
    have run := halved (s0 := s0) (z := z - k)
      (s := ⟨(turned s).eta - k, (turned s).f, ((turned s).g + w * (turned s).f) / 2 ^ k⟩)
      ⟨_, Relation.ReflTransGen.tail chain step, fun _ => rfl⟩ rest
    dsimp only at run ⊢
    rw [whole, show (turned s).eta - (k : Int) - (z - k : Nat) = (turned s).eta - z by omega]
      at run
    exact run
  · rw [steps, pow_add, abs_mul, abs_mul, abs_of_pos pos, ← add_mul]
    exact mul_le_mul_of_nonneg_right first pos.le
  · rw [steps, pow_add]
    have size : |q' + w * u'| + |r' + w * v'| ≤ (|q'| + |r'|) + w * (|u'| + |v'|) := by
      have one' := abs_add_le q' (w * u')
      have two := abs_add_le r' (w * v')
      rw [abs_mul, abs_of_nonneg low] at one' two
      rw [mul_add]
      omega
    have times : w * (|u'| + |v'|) ≤ (2 ^ k - 1) * 2 ^ (62 - i) :=
      mul_le_mul (by omega) first (add_nonneg (abs_nonneg _) (abs_nonneg _))
        (by have : (0 : Int) < 2 ^ k := by positivity
            omega)
    have more' : (2 : Int) ^ k ≤ 2 ^ z := pow_le_pow_right₀ (by decide) more
    have grow := mul_le_mul_of_nonneg_left more' (show (0 : Int) ≤ 2 ^ (62 - i) by positivity)
    rw [sub_mul, one_mul] at times
    rw [mul_comm (2 ^ k : Int)] at times
    omega
  · rw [steps, pow_add, show u' * 2 ^ z * s0.f + v' * 2 ^ z * s0.g =
      (u' * s0.f + v' * s0.g) * 2 ^ z by ring, f, mul_assoc]
  · rw [steps, pow_add, show (q' + w * u') * s0.f + (r' + w * v') * s0.g =
      q' * s0.f + r' * s0.g + w * (u' * s0.f + v' * s0.g) by ring, f, g,
      show (turned s).g * 2 ^ (62 - i) + w * ((turned s).f * 2 ^ (62 - i)) =
        ((turned s).g + w * (turned s).f) * 2 ^ (62 - i) by ring]
    conv_lhs => rw [← Int.ediv_mul_cancel div]
    ring

end BtcLean.Impl.ISA.Secp.Divsteps
