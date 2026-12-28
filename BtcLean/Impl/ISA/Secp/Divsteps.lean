import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.WellFounded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
  # The division steps of the variable time modular inverse

  libsecp256k1 inverts scalars with the division steps of Bernstein and Yang. The variable time
  form does several steps at once: it removes factors of two from `g`, and it adds a small
  multiple of `f` to `g` so that the low bits become zero.

  Checked claims:
  * `terminates`: from a state with an odd `f` there is no infinite run of steps.
  * `Step.gcd`: a step keeps the greatest common divisor of `f` and `g`.
  * `Step.bound`: a step makes neither `f` nor `g` larger than the larger of the two.
  * `Step.kept`: the counter stays within the number of bits of the operands.
-/

namespace BtcLean.Impl.ISA.Secp.Divsteps

/-- The counter and the two numbers. -/
structure State where
  /-- The counter that decides when the numbers change places. -/
  eta : Int
  /-- The odd number. -/
  f : Int
  /-- The number that goes to zero. -/
  g : Int

/-- The numbers change places if the counter is negative. -/
def turned (s : State) : State :=
  if s.eta < 0 then ⟨-s.eta, s.g, -s.f⟩ else s

/-- One factor of two goes from `g`. -/
def Halve (s t : State) : Prop :=
  s.g ≠ 0 ∧ s.g % 2 = 0 ∧ t = ⟨s.eta - 1, s.f, s.g / 2⟩

/-- A small multiple of `f` is added to an odd `g` and `l` factors of two go. -/
def Cancel (s t : State) : Prop :=
  s.g % 2 = 1 ∧ ∃ (l : Nat) (w : Int), 1 ≤ l ∧ (l : Int) ≤ (turned s).eta + 1 ∧
    0 ≤ w ∧ w < 2 ^ l ∧ (2 : Int) ^ l ∣ (turned s).g + w * (turned s).f ∧
    t = ⟨(turned s).eta - l, (turned s).f, ((turned s).g + w * (turned s).f) / 2 ^ l⟩

/-- One step of the inverse. -/
def Step (s t : State) : Prop := Halve s t ∨ Cancel s t

/-- A step that the inverse can take from `s` leads to `t`. -/
def Next (t s : State) : Prop := Step s t

variable {s t : State} {B : Nat}

private theorem turned_odd (odd : s.f % 2 = 1) (g : s.g % 2 = 1) : (turned s).f % 2 = 1 := by
  unfold turned
  split <;> assumption

/-- The number `f` stays odd. -/
theorem Step.odd (h : Step s t) (odd : s.f % 2 = 1) : t.f % 2 = 1 := by
  rcases h with ⟨_, _, rfl⟩ | ⟨g, l, w, _, _, _, _, _, rfl⟩
  · exact odd
  · exact turned_odd odd g

/-- The quotient of a sum with a small multiple is no larger than the larger number. It is as
large only if the two numbers are the same. -/
private theorem reduced {a b w c : Int} {l : Nat} (some : 1 ≤ l) (low : 0 ≤ w)
    (high : w < 2 ^ l) (ha : |a| ≤ c) (hb : |b| ≤ c) (div : (2 : Int) ^ l ∣ b + w * a) :
    |(b + w * a) / 2 ^ l| ≤ c ∧ (|b| < c → |(b + w * a) / 2 ^ l| < c) ∧
      (|(b + w * a) / 2 ^ l| = c → 0 < c → b = a ∧ |a| = c) := by
  have two : (2 : Int) ≤ 2 ^ l := by
    simpa using pow_le_pow_right₀ (by omega : (1 : Int) ≤ 2) some
  have pos : (0 : Int) < 2 ^ l := by omega
  obtain ⟨q, eq⟩ := div
  rw [eq, Int.mul_ediv_cancel_left _ pos.ne']
  have size : 2 ^ l * |q| ≤ |b| + w * |a| := by
    rw [← abs_of_pos pos, ← abs_mul, ← eq]
    exact (abs_add_le _ _).trans (by rw [abs_mul, abs_of_nonneg low])
  have times : w * |a| ≤ (2 ^ l - 1) * c :=
    mul_le_mul (by omega) ha (abs_nonneg _) (by omega)
  have most : 2 ^ l * |q| ≤ 2 ^ l * c := by linarith
  refine ⟨le_of_mul_le_mul_left most pos, fun strict => ?_, fun same positive => ?_⟩
  · exact lt_of_mul_lt_mul_left (a := (2 : Int) ^ l) (by linarith) pos.le
  · rw [same] at size
    have other : |b| = c := le_antisymm hb (by linarith)
    have product : w * |a| = (2 ^ l - 1) * c := le_antisymm times (by linarith)
    have first : |a| = c := by
      refine le_antisymm ha (le_of_not_gt fun less => ?_)
      have : w * |a| ≤ w * (c - 1) := mul_le_mul_of_nonneg_left (by omega) low
      have : w * (c - 1) ≤ (2 ^ l - 1) * (c - 1) :=
        mul_le_mul_of_nonneg_right (by omega) (by omega)
      linarith
    refine ⟨?_, first⟩
    have most' : w = 2 ^ l - 1 := by
      rw [first] at product
      exact mul_right_cancel₀ positive.ne' product
    have total : |b + w * a| = 2 ^ l * c := by rw [eq, abs_mul, abs_of_pos pos, same]
    rcases (abs_eq positive.le).mp first with x | x <;>
      rcases (abs_eq positive.le).mp other with y | y
    · rw [x, y]
    · rw [x, y, most', show -c + (2 ^ l - 1) * c = (2 ^ l - 2) * c by ring,
        abs_of_nonneg (mul_nonneg (by omega) positive.le)] at total
      linarith
    · rw [x, y, most', show c + (2 ^ l - 1) * -c = -((2 ^ l - 2) * c) by ring, abs_neg,
        abs_of_nonneg (mul_nonneg (by omega) positive.le)] at total
      linarith
    · rw [x, y]

private theorem halved {g c : Int} (bound : |g| ≤ c) (some : g ≠ 0) (even : g % 2 = 0) :
    |g / 2| < c ∧ |g / 2| < |g| := by
  have : |g / 2| < |g| := by
    rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
    omega
  exact ⟨this.trans_le bound, this⟩

/-- The two numbers have this bound. -/
def Within (B : Nat) (s : State) : Prop := s.f % 2 = 1 ∧ |s.f| ≤ B ∧ |s.g| ≤ B

private theorem turned_within (h : Within B s) (g : s.g % 2 = 1) : Within B (turned s) := by
  refine ⟨turned_odd h.1 g, ?_⟩
  unfold turned
  split
  · exact ⟨h.2.2, by rw [abs_neg]; exact h.2.1⟩
  · exact h.2

/-- A step makes neither number larger than the larger of the two. -/
theorem Step.bound (step : Step s t) (h : Within B s) : Within B t := by
  refine ⟨step.odd h.1, ?_⟩
  rcases step with ⟨some, even, rfl⟩ | ⟨g, l, w, one, _, low, high, div, rfl⟩
  · exact ⟨h.2.1, (halved h.2.2 some even).1.le⟩
  · have turn := turned_within h g
    exact ⟨turn.2.1, (reduced one low high turn.2.1 turn.2.2 div).1⟩

/-- Equal numbers stay equal until `g` is zero, and the counter decides when. -/
private theorem equal_stops (s : State) (odd : s.f % 2 = 1) (same : s.g = s.f) :
    Acc Next s := by
  induction size : (s.eta + 1).toNat using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    refine Acc.intro s fun t step => ?_
    rcases step with ⟨_, even, _⟩ | ⟨_, l, w, one, fits, low, high, div, rfl⟩
    · omega
    have pos : (2 : Int) ≤ 2 ^ l := by
      simpa using pow_le_pow_right₀ (by omega : (1 : Int) ≤ 2) one
    have nonzero : s.f ≠ 0 := by omega
    have unit : ∀ x : Int, (2 : Int) ^ l ∣ x * s.f → (2 : Int) ^ l ∣ x := fun x h => by
      refine Int.dvd_of_dvd_mul_left_of_gcd_one (c := s.f) h ?_
      rw [Int.gcd_def, Int.natAbs_pow]
      exact (Nat.Coprime.pow_left l (Nat.coprime_two_left.mpr
        (Int.natAbs_odd.mpr (Int.odd_iff.mpr odd))))
    by_cases sign : s.eta < 0
    · have turn : turned s = ⟨-s.eta, s.g, -s.f⟩ := ite_eq_left sign
      rw [turn] at div ⊢
      dsimp only at div ⊢
      rw [same] at div ⊢
      have dvd : (2 : Int) ^ l ∣ w - 1 := unit _ (by
        rwa [show (w - 1) * s.f = -s.f + w * s.f by ring])
      have one' : w = 1 := by
        have := Int.eq_zero_of_abs_lt_dvd dvd (abs_lt.mpr ⟨by omega, by omega⟩)
        omega
      have zero : (-s.f + w * s.f) / 2 ^ l = 0 := by rw [one']; simp
      rw [zero]
      exact Acc.intro _ fun u next => by
        rcases next with ⟨some, _, _⟩ | ⟨g, _⟩
        · exact (some rfl).elim
        · dsimp only at g
          omega
    · have turn : turned s = s := ite_eq_right sign
      rw [turn] at div fits ⊢
      rw [same] at div ⊢
      have dvd : (2 : Int) ^ l ∣ w + 1 := unit _ (by
        rwa [show (w + 1) * s.f = s.f + w * s.f by ring])
      have most : w + 1 = 2 ^ l :=
        le_antisymm (by omega) (Int.le_of_dvd (by omega) dvd)
      have again : (s.f + w * s.f) / 2 ^ l = s.f := by
        rw [show s.f + w * s.f = 2 ^ l * s.f by rw [← most]; ring,
          Int.mul_ediv_cancel_left _ (by omega)]
      rw [again]
      exact ih _ (by change (s.eta - l + 1).toNat < n; omega) _ odd rfl rfl

/-- The measure of the steps between two exchanges. -/
private def measure (s : State) : Nat × Nat := ((s.eta + 1).toNat, s.g.natAbs)

/-- A state stops if every state that a step reaches either stops or has the property again with a
smaller measure. -/
private theorem stops (P : State → Prop)
    (next : ∀ s t, P s → Step s t → Acc Next t ∨
      P t ∧ Prod.Lex (· < ·) (· < ·) (measure t) (measure s))
    (s : State) (holds : P s) : Acc Next s := by
  induction size : measure s using (WellFounded.prod_lex Nat.lt_wfRel.wf
    Nat.lt_wfRel.wf).induction generalizing s with
  | _ n ih =>
    refine Acc.intro s fun t step => ?_
    rcases next s t holds step with done | ⟨again, less⟩
    · exact done
    · exact ih _ (size ▸ less) t again rfl

private theorem smaller {s t : State} (first : (t.eta + 1).toNat ≤ (s.eta + 1).toNat)
    (second : t.g.natAbs < s.g.natAbs) :
    Prod.Lex (· < ·) (· < ·) (measure t) (measure s) := by
  rcases lt_or_eq_of_le first with h | h
  · exact Prod.Lex.left _ _ h
  · unfold measure
    rw [h]
    exact Prod.Lex.right _ second

private theorem within_stops (B : Nat) : ∀ s, Within B s → Acc Next s := by
  induction B with
  | zero =>
    intro s h
    have := h.1
    have := abs_nonpos_iff.mp (show |s.f| ≤ 0 from h.2.1)
    omega
  | succ B ih =>
    have strict : ∀ s, s.f % 2 = 1 → |s.f| ≤ (B : Int) + 1 → |s.g| < (B : Int) + 1 →
        Acc Next s := by
      intro s odd hf hg
      refine stops (fun s => s.f % 2 = 1 ∧ |s.f| ≤ (B : Int) + 1 ∧ |s.g| < (B : Int) + 1)
        (fun s t ⟨odd, hf, hg⟩ step => ?_) s ⟨odd, hf, hg⟩
      have odd' := step.odd odd
      rcases step with ⟨some, even, rfl⟩ | ⟨g, l, w, one, fits, low, high, div, rfl⟩
      · have := halved hg.le some even
        refine .inr ⟨⟨odd', hf, this.1⟩, smaller (by dsimp only; omega) ?_⟩
        rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at this
        exact Int.ofNat_lt.mp this.2
      by_cases sign : s.eta < 0
      · have turn : turned s = ⟨-s.eta, s.g, -s.f⟩ := ite_eq_left sign
        rw [turn] at div odd' ⊢
        dsimp only at div odd' ⊢
        refine .inl (ih _ ⟨odd', show |s.g| ≤ (B : Int) by omega, ?_⟩)
        have size : |(-s.f + w * s.g) / 2 ^ l| < (B : Int) + 1 := by
          obtain ⟨q, eq⟩ := div
          have pos : (0 : Int) < 2 ^ l := by positivity
          rw [eq, Int.mul_ediv_cancel_left _ pos.ne']
          refine lt_of_mul_lt_mul_left (a := (2 : Int) ^ l) ?_ pos.le
          rw [← abs_of_pos pos, ← abs_mul, ← eq, abs_of_pos pos]
          have part : |w * s.g| ≤ (2 ^ l - 1) * (B : Int) := by
            rw [abs_mul, abs_of_nonneg low]
            exact mul_le_mul (by omega) (by omega) (abs_nonneg _) (by omega)
          have whole := abs_add_le (-s.f) (w * s.g)
          rw [abs_neg] at whole
          have : (2 : Int) ≤ 2 ^ l := by
            simpa using pow_le_pow_right₀ (by omega : (1 : Int) ≤ 2) one
          nlinarith
        change |(-s.f + w * s.g) / 2 ^ l| ≤ (B : Int)
        omega
      · have turn : turned s = s := ite_eq_right sign
        rw [turn] at div odd' fits ⊢
        have out := reduced one low high hf hg.le div
        refine .inr ⟨⟨odd', hf, out.2.1 hg⟩, Prod.Lex.left _ _ (by dsimp only [measure]; omega)⟩
    intro s h
    have bound : |s.f| ≤ (B : Int) + 1 ∧ |s.g| ≤ (B : Int) + 1 := by exact_mod_cast h.2
    refine stops (fun s => s.f % 2 = 1 ∧ |s.f| ≤ (B : Int) + 1 ∧ |s.g| ≤ (B : Int) + 1)
      (fun s t ⟨odd, hf, hg⟩ step => ?_) s ⟨h.1, bound⟩
    have odd' := step.odd odd
    rcases step with ⟨some, even, rfl⟩ | ⟨g, l, w, one, fits, low, high, div, rfl⟩
    · have := halved hg some even
      exact .inl (strict _ odd' hf this.1)
    by_cases sign : s.eta < 0
    · have turn : turned s = ⟨-s.eta, s.g, -s.f⟩ := ite_eq_left sign
      rw [turn] at div odd' ⊢
      dsimp only at div odd' ⊢
      have out := reduced one low high hg (show |-s.f| ≤ (B : Int) + 1 by rwa [abs_neg]) div
      rcases lt_or_eq_of_le out.1 with less | same
      · exact .inl (strict _ odd' hg less)
      obtain ⟨equal, size⟩ := out.2.2 same (by omega)
      refine .inl (equal_stops _ odd' ?_)
      change (-s.f + w * s.g) / 2 ^ l = s.g
      have pos : (0 : Int) < 2 ^ l := by positivity
      have flip : -s.f = s.g := equal
      rw [flip] at div ⊢
      have dvd : (2 : Int) ^ l ∣ w + 1 := by
        refine Int.dvd_of_dvd_mul_left_of_gcd_one (c := s.g)
          (by rwa [show (w + 1) * s.g = s.g + w * s.g by ring]) ?_
        rw [Int.gcd_def, Int.natAbs_pow]
        exact Nat.Coprime.pow_left l (Nat.coprime_two_left.mpr
          (Int.natAbs_odd.mpr (Int.odd_iff.mpr g)))
      have most : w + 1 = 2 ^ l := le_antisymm (by omega) (Int.le_of_dvd (by omega) dvd)
      rw [show s.g + w * s.g = 2 ^ l * s.g by rw [← most]; ring,
        Int.mul_ediv_cancel_left _ pos.ne']
    · have turn : turned s = s := ite_eq_right sign
      rw [turn] at div odd' fits ⊢
      have out := reduced one low high hf hg div
      rcases lt_or_eq_of_le out.1 with less | same
      · exact .inl (strict _ odd' hf less)
      obtain ⟨equal, size⟩ := out.2.2 same (by omega)
      refine .inr ⟨⟨odd', hf, out.1⟩, Prod.Lex.left _ _ (by dsimp only [measure]; omega)⟩

/-- From a state with an odd `f` there is no infinite run of steps. -/
theorem terminates (odd : s.f % 2 = 1) : Acc Next s := by
  refine within_stops (max s.f.natAbs s.g.natAbs) s ⟨odd, ?_, ?_⟩ <;>
    rw [Int.abs_eq_natAbs] <;> exact_mod_cast (by omega)

/-- A step keeps the greatest common divisor. -/
theorem Step.gcd (step : Step s t) (odd : s.f % 2 = 1) : Int.gcd t.f t.g = Int.gcd s.f s.g := by
  -- A power of two shares no factor with an odd number.
  have free : ∀ (l : Nat) (a b : Int), a % 2 = 1 → (2 : Int) ^ l ∣ b →
      Int.gcd a (b / 2 ^ l) = Int.gcd a b := by
    intro l a b ha ⟨q, eq⟩
    have pos : (0 : Int) < 2 ^ l := by positivity
    rw [eq, Int.mul_ediv_cancel_left _ pos.ne', Int.gcd_def, Int.gcd_def,
      Int.natAbs_mul, Int.natAbs_pow]
    refine (Nat.Coprime.gcd_mul_left_cancel_right _ ?_).symm
    exact Nat.Coprime.pow_left l (Nat.coprime_two_left.mpr
      (Int.natAbs_odd.mpr (Int.odd_iff.mpr ha)))
  rcases step with ⟨some, even, rfl⟩ | ⟨g, l, w, one, _, low, high, div, rfl⟩
  · exact free 1 s.f s.g odd (by simpa using Int.dvd_of_emod_eq_zero even)
  · have turned_gcd : Int.gcd (turned s).f (turned s).g = Int.gcd s.f s.g := by
      unfold turned
      split
      · rw [Int.gcd_neg, Int.gcd_comm]
      · rfl
    refine (free l _ _ (turned_odd odd g) div).trans (Eq.trans ?_ turned_gcd)
    exact Int.gcd_add_mul_right_right ..

/-- The counter stays within the number of bits `n` of the operands. While it is negative, `g` has
lost a factor of two for each step below `-1`. -/
def Kept (n : Nat) (s : State) : Prop :=
  s.eta ≤ n + 1 ∧ -(n : Int) - 1 ≤ s.eta ∧
    (s.g ≠ 0 → |s.g| * 2 ^ (-s.eta - 1).toNat ≤ 2 ^ n)

/-- A step keeps the counter within the number of bits of the operands. -/
theorem Step.kept {n : Nat} (step : Step s t) (h : Within B s) (small : B ≤ 2 ^ n)
    (kept : Kept n s) : Kept n t := by
  have bound := step.bound h
  have wide : (B : Int) ≤ 2 ^ n := by exact_mod_cast small
  obtain ⟨high, low, rest⟩ := kept
  have shallow (e : Int) (g : Int) (fits : g ≠ 0 → |g| * 2 ^ (-e - 1).toNat ≤ 2 ^ n)
      (nonzero : g ≠ 0) : -(n : Int) - 1 ≤ e := by
    have one : (1 : Int) ≤ |g| := Int.one_le_abs nonzero
    have all := fits nonzero
    have part : (2 : Int) ^ (-e - 1).toNat ≤ 2 ^ n :=
      le_trans (le_mul_of_one_le_left (by positivity) one) all
    have := (pow_le_pow_iff_right₀ (by omega : (1 : Int) < 2)).mp part
    omega
  rcases step with ⟨some, even, rfl⟩ | ⟨g, l, w, one, fits, lo, hi, div, rfl⟩
  · have nonzero : s.g / 2 ≠ 0 := by omega
    have half : |s.g / 2| * 2 = |s.g| := by
      rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
      omega
    have next : s.g / 2 ≠ 0 → |s.g / 2| * 2 ^ (-(s.eta - 1) - 1).toNat ≤ 2 ^ n := by
      intro _
      rcases lt_or_ge s.eta 0 with sign | sign
      · rw [show (-(s.eta - 1) - 1).toNat = (-s.eta - 1).toNat + 1 by omega, pow_succ,
          ← mul_assoc, mul_right_comm, half]
        exact rest some
      · rw [show (-(s.eta - 1) - 1).toNat = 0 by omega, pow_zero, mul_one]
        exact (halved h.2.2 some even).1.le.trans wide
    exact ⟨show s.eta - 1 ≤ n + 1 by omega, shallow _ _ next nonzero, next⟩
  · have turn : (turned s).eta ≤ n + 1 := by
      unfold turned
      split
      · next sign => exact show -s.eta ≤ (n : Int) + 1 by omega
      · exact high
    have nonneg : 0 ≤ (turned s).eta := by
      unfold turned
      split
      · next sign => exact show 0 ≤ -s.eta by omega
      · next sign => omega
    refine ⟨show (turned s).eta - l ≤ n + 1 by omega, 
      show -(n : Int) - 1 ≤ (turned s).eta - l by omega,
      fun _ => ?_⟩
    change |((turned s).g + w * (turned s).f) / 2 ^ l| * 2 ^ (-((turned s).eta - l) - 1).toNat ≤ _
    rw [show (-((turned s).eta - l) - 1).toNat = 0 by omega, pow_zero, mul_one]
    exact bound.2.2.trans wide

end BtcLean.Impl.ISA.Secp.Divsteps
