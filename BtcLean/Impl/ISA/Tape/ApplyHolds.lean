import BtcLean.Impl.ISA.Tape.Apply

/-!
  # The analysis of operations on two words is correct

  Checked claims:
  * The result of the analysis describes the result of the operation.
-/

namespace BtcLean.Impl.ISA.Tape

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Reflect (forceNat forceNat_eq)

/-- A step of the analysis ends in a correct state with a description of an integer. -/
def Finds (env : List Int) (words : List Word) (s : Domain) (y : Num) (v : Int) : Prop :=
  ∃ env', Extends env env' ∧ s.Holds env' words ∧ y.Is (pick env') v

variable {α : Type} {ρ : Nat → Option Int} {s s' : Domain} {env : List Int}
  {words : List Word} {x y z : Num} {v w : Int}
  {k c : Nat} {r : Option (Domain × Num)} {f : Domain → Num → Option α} {b : α} {a a' : Word}

theorem of_after (h : after r f = some b) : ∃ s y, r = some (s, y) ∧ f s y = some b := by
  unfold after at h
  split at h
  · exact ⟨_, _, rfl, h⟩
  · contradiction

/-- A later state still describes the same integers. -/
theorem Finds.weaken (h : Finds env words s y v) (more : ∀ {env'}, Extends env env' →
    y.Is (pick env') v → z.Is (pick env') w) : Finds env words s z w :=
  let ⟨env', one, two, three⟩ := h
  ⟨env', one, two, more one three⟩

theorem Finds.here (h : s.Holds env words) (hy : y.Is (pick env) v) : Finds env words s y v :=
  ⟨env, .refl, h, hy⟩

/-- Continue with the next step. -/
theorem Finds.bind (h : Finds env words s x v)
    (next : ∀ {env'}, Extends env env' → s.Holds env' words → x.Is (pick env') v →
      Finds env' words s' y w) : Finds env words s' y w :=
  let ⟨_, one, two, three⟩ := h
  let ⟨env'', four, five, six⟩ := next one two three
  ⟨env'', one.trans four, five, six⟩

namespace Domain

theorem floor_finds (h : s.Holds env words) (hx : x.Is (pick env) v)
    (eq : s.floor x k = some (s', y)) : Finds env words s' y (v / 2 ^ k) := floor_holds h eq hx

theorem canon_finds (h : s.Holds env words) (hx : x.Is (pick env) v)
    (eq : s.canon x = some (s', y)) : Finds env words s' y (word v).toNat := canon_holds h eq hx

theorem fresh_finds {high : Int} (h : s.Holds env words) (eq : s.fresh high = some (s', y))
    (bound : (a.toNat : Int) ≤ high) : Finds env words s' y a.toNat := fresh_holds h eq bound

theorem top_bound (a : Word) : (a.toNat : Int) ≤ top := by
  have := a.isLt
  change (a.toNat : Int) ≤ 0xffffffffffffffff
  omega

/-- The remainder. -/
theorem low_finds (h : s.Holds env words) (hx : x.Is (pick env) v)
    (eq : s.low x k = some (s', y)) : Finds env words s' y (v % 2 ^ k) := by
  obtain ⟨s'', q, one, eq⟩ := of_after eq
  cases eq
  refine (floor_finds h hx one).weaken fun more hq => ?_
  have pow : ((1 <<< k : Nat) : Int) = 2 ^ k := by
    rw [Nat.shiftLeft_eq, one_mul]
    norm_cast
  have pos : 0 < 2 ^ k := Nat.two_pow_pos k
  refine ⟨?_, Int.emod_nonneg _ (by positivity), ?_⟩
  · rw [Terms.value_add (Terms.value_mono more hx.value) (Terms.value_scale _ hq.value), pow]
    congr 1
    rw [Int.emod_def]
    ring
  · have := Int.emod_lt_of_pos v (b := 2 ^ k) (by positivity)
    change _ ≤ ((1 <<< k - 1 : Nat) : Int)
    rw [Nat.shiftLeft_eq, one_mul]
    push_cast [pos]
    omega

private theorem row_eq {h l : Nat} (eq : row c = some (h, l)) : l ≤ h ∧ c = 2 ^ h - 2 ^ l := by
  unfold row at eq
  split at eq
  · contradiction
  · rw [forceNat_eq, forceNat_eq] at eq
    split at eq
    · rename_i both
      cases eq
      rw [Bool.and_eq_true] at both
      have eq := Nat.eq_of_beq_eq_true both.1
      have pow (k : Nat) : 1 <<< k = 2 ^ k := by rw [Nat.shiftLeft_eq, one_mul]
      exact ⟨Nat.ble_eq.mp both.2, eq.trans (by rw [pow, pow])⟩
    · contradiction

/-- A mask with one row of bits. -/
private theorem and_row (n : Nat) {h l : Nat} (le : l ≤ h) :
    n &&& (2 ^ h - 2 ^ l) = n % 2 ^ h - n % 2 ^ l := by
  have split : n % 2 ^ h - n % 2 ^ l = n % 2 ^ h / 2 ^ l * 2 ^ l := by
    have := Nat.div_add_mod (n % 2 ^ h) (2 ^ l)
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 le)] at this
    rw [Nat.mul_comm]
    omega
  rw [split]
  refine Nat.eq_of_testBit_eq fun i => ?_
  have mask : 2 ^ h - 2 ^ l = (2 ^ (h - l) - 1) * 2 ^ l := by
    rw [Nat.sub_mul, one_mul, ← Nat.pow_add, Nat.sub_add_cancel le]
  rw [mask, Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow,
    Nat.testBit_two_pow_sub_one, Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow]
  by_cases one : l ≤ i
  · rw [Nat.sub_add_cancel one]
    by_cases two : i < h
    · simp [one, two, show i - l < h - l by omega]
    · simp [two, show ¬i - l < h - l by omega]
  · simp [one]

/-- The conjunction with a constant. -/
theorem mask_finds (h : s.Holds env words) (hx : x.Is (pick env) a.toNat)
    (eq : s.mask x c = some (s', y)) (small : c < 2 ^ 64) :
    Finds env words s' y (a &&& BitVec.ofNat 64 c).toNat := by
  have at_ : (a &&& BitVec.ofNat 64 c).toNat = a.toNat &&& c := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  unfold mask at eq
  split at eq
  · rename_i hi lo found
    obtain ⟨le, rfl⟩ := row_eq found
    rw [at_, and_row _ le]
    have less : a.toNat % 2 ^ lo ≤ a.toNat % 2 ^ hi := by
      rw [← Nat.mod_mod_of_dvd a.toNat (Nat.pow_dvd_pow 2 le)]
      exact Nat.mod_le _ _
    obtain ⟨s1, u, one, eq⟩ := of_after eq
    refine (low_finds h hx one).bind fun more h hu => ?_
    split at eq
    · cases eq
      refine .here h ?_
      rw [pow_zero, Nat.mod_one, Nat.sub_zero]
      exact_mod_cast hu
    · obtain ⟨s2, t, two, eq⟩ := of_after eq
      cases eq
      refine (low_finds h (hx.mono more) two).weaken fun more ht => ?_
      have both := (hu.mono more).sub ht
      push_cast [less]
      refine ⟨both.value, ?_, ?_⟩
      · change (0 : Int) ≤ _
        have : (a.toNat : Int) % 2 ^ lo ≤ (a.toNat : Int) % 2 ^ hi := by exact_mod_cast less
        omega
      · have bound := Nat.mod_lt a.toNat (Nat.two_pow_pos hi)
        have cover : a.toNat % 2 ^ hi - a.toNat % 2 ^ lo ≤ 2 ^ hi - 2 ^ lo := by
          rw [← and_row _ le]
          exact Nat.and_le_right
        change _ ≤ ((2 ^ hi - 2 ^ lo : Nat) : Int)
        rw [← Nat.cast_ofNat (R := Int), ← Nat.cast_pow, ← Nat.cast_pow, ← Int.natCast_mod,
          ← Int.natCast_mod, ← Int.ofNat_sub less]
        exact_mod_cast cover
  · split at eq
    · cases eq
      rw [at_, Nat.and_zero]
      exact .here h (Num.const_is _ _)
    · refine fresh_finds h eq ?_
      rw [at_]
      exact Int.ofNat_le.mpr Nat.and_le_right

private theorem constant_nat (hx : x.Is (pick env) a.toNat)
    (eq : x.constant = some (.ofNat c)) : a = BitVec.ofNat 64 c ∧ c < 2 ^ 64 := by
  have := Int.ofNat.inj (hx.constant eq)
  subst this
  exact ⟨(BitVec.eq_of_toNat_eq (by simp)).symm, a.isLt⟩

/-- The conjunction. -/
theorem meet_finds (h : s.Holds env words) (hx : x.Is (pick env) a.toNat)
    (hy : y.Is (pick env) a'.toNat) (eq : s.meet x y = some (s', z)) :
    Finds env words s' z (a &&& a').toNat := by
  unfold meet at eq
  split at eq
  · rename_i c' const
    obtain ⟨rfl, small⟩ := constant_nat hy const
    exact mask_finds h hx eq small
  · rename_i c' const _
    obtain ⟨rfl, small⟩ := constant_nat hx const
    rw [BitVec.and_comm]
    exact mask_finds h hy eq small
  · refine fresh_finds h eq ?_
    rw [BitVec.toNat_and]
    unfold meet.least' Num.least
    split
    · exact (Int.ofNat_le.mpr Nat.and_le_left).trans hx.high
    · exact (Int.ofNat_le.mpr Nat.and_le_right).trans hy.high

end Domain

/-- A bound with all bits below the highest one. -/
theorem ones_bound (high : Int) :
    ∃ j, ones high = ((2 ^ j - 1 : Nat) : Int) ∧ high ≤ ones high := by
  unfold ones
  split
  · split
    · exact ⟨0, rfl, le_rfl⟩
    · rename_i n _ _
      have pow : 2 <<< n.log2 = 2 ^ (n.log2 + 1) := by
        rw [Nat.shiftLeft_eq, pow_succ, mul_comm]
      have := Nat.lt_log2_self (n := n)
      exact ⟨n.log2 + 1, by rw [pow]; rfl, Int.ofNat_le.mpr (by rw [pow]; omega)⟩
  · exact ⟨64, rfl, (Int.negSucc_lt_zero _).le.trans (by decide)⟩

/-- A number with divisible coefficients is divisible. -/
theorem Terms.divides_value {p : Terms} (h : p.divides c = true)
    (hv : p.value ρ = some v) : (c : Int) ∣ v := by
  induction p generalizing v with
  | nil =>
    cases hv
    exact dvd_zero _
  | cons t p ih =>
    unfold Terms.divides at h
    rw [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨m, u, one, two, rfl⟩ := Terms.value_cons.mp hv
    exact Int.dvd_add (Int.dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero (eq_of_same h.1)))
      (ih h.2 two)

namespace Domain

private theorem apart_sum (h : join.apart x y = true) (hx : x.Is (pick env) a.toNat)
    (hy : y.Is (pick env) a'.toNat) : a.toNat + a'.toNat = a.toNat ||| a'.toNat := by
  unfold join.apart at h
  obtain ⟨j, eq, le⟩ := ones_bound y.high
  rw [eq] at h
  change x.terms.divides (2 ^ j - 1 + 1) = true at h
  rw [Nat.sub_add_cancel (Nat.two_pow_pos j)] at h
  obtain ⟨q, div⟩ := Int.natCast_dvd_natCast.mp (Terms.divides_value h hx.value)
  have pos := Nat.two_pow_pos j
  have small : a'.toNat < 2 ^ j := by
    have := hy.high.trans (eq ▸ le)
    have := Int.ofNat_le.mp this
    omega
  rw [div, Nat.two_pow_add_eq_or_of_lt small]

private theorem most_bound (op : Nat → Nat → Nat) (fit : ∀ {m n j}, m < 2 ^ j → n < 2 ^ j →
    op m n < 2 ^ j) (hx : x.Is (pick env) a.toNat) (hy : y.Is (pick env) a'.toNat) :
    ((op a.toNat a'.toNat : Nat) : Int) ≤ ones (Num.most x.high y.high) := by
  obtain ⟨j, eq, le⟩ := ones_bound (Num.most x.high y.high)
  obtain ⟨one, two⟩ := Num.le_most (v := x.high) (w := y.high)
  have pos := Nat.two_pow_pos j
  rw [eq] at le ⊢
  have low := Int.ofNat_le.mp (hx.high.trans (one.trans le))
  have high := Int.ofNat_le.mp (hy.high.trans (two.trans le))
  have := fit (m := a.toNat) (n := a'.toNat) (j := j) (by omega) (by omega)
  exact Int.ofNat_le.mpr (by omega)

/-- The disjunction. -/
theorem join_finds (h : s.Holds env words) (hx : x.Is (pick env) a.toNat)
    (hy : y.Is (pick env) a'.toNat) (eq : s.join x y = some (s', z)) :
    Finds env words s' z (a ||| a').toNat := by
  unfold join at eq
  split at eq
  · rename_i free
    cases eq
    refine .here h ?_
    have sum : ((a ||| a').toNat : Int) = a.toNat + a'.toNat := by
      rw [BitVec.toNat_or]
      rw [Bool.or_eq_true] at free
      rcases free with free | free
      · exact_mod_cast (apart_sum free hx hy).symm
      · have := apart_sum free hy hx
        rw [Nat.or_comm] at this
        exact_mod_cast (by omega)
    rw [sum]
    exact hx.add hy
  · exact fresh_finds h eq (by
      rw [BitVec.toNat_or]
      exact most_bound (· ||| ·) Nat.or_lt_two_pow hx hy)

private theorem full_flip (h : flip.full x y = true) (hx : x.Is (pick env) a.toNat)
    (hy : y.Is (pick env) a'.toNat) :
    a'.toNat ≤ a.toNat ∧ a.toNat ^^^ a'.toNat = a.toNat - a'.toNat := by
  have done {j : Nat} (eq : a.toNat = 2 ^ j - 1) (le : a'.toNat ≤ a.toNat) :
      a'.toNat ≤ a.toNat ∧ a.toNat ^^^ a'.toNat = a.toNat - a'.toNat := by
    refine ⟨le, ?_⟩
    have pos := Nat.two_pow_pos j
    have lt : a'.toNat < 2 ^ j := by omega
    rw [eq, show 2 ^ j - 1 - a'.toNat = 2 ^ j - (a'.toNat + 1) by omega]
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_succ lt]
    by_cases inside : i < j
    · simp [inside]
    · have : a'.toNat.testBit i = false :=
        Nat.testBit_lt_two_pow (lt.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [inside, this]
  unfold flip.full at h
  split at h
  · rename_i c const
    have const := hx.constant const
    rw [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with one | ⟨one, two⟩
    · obtain ⟨j, eq, le⟩ := ones_bound y.high
      have one := eq_of_same one
      exact done (j := j) (Int.ofNat.inj (const.trans (one.trans eq)))
        (Int.ofNat_le.mp ((hy.high.trans le).trans (const.trans one).ge))
    · obtain ⟨j, eq, -⟩ := ones_bound c
      have one := eq_of_same one
      exact done (j := j) (Int.ofNat.inj (const.trans (one.trans eq)))
        (Int.ofNat_le.mp ((hy.high.trans (le_of_atMost two)).trans const.ge))
  · contradiction

/-- The exclusive disjunction. -/
theorem flip_finds (h : s.Holds env words) (hx : x.Is (pick env) a.toNat)
    (hy : y.Is (pick env) a'.toNat) (eq : s.flip x y = some (s', z)) :
    Finds env words s' z (a ^^^ a').toNat := by
  unfold flip at eq
  split at eq
  · rename_i full
    cases eq
    obtain ⟨le, sum⟩ := full_flip full hx hy
    rw [BitVec.toNat_xor, sum, Int.ofNat_sub le]
    exact .here h (hx.sub hy)
  · rename_i full _
    cases eq
    obtain ⟨le, sum⟩ := full_flip full hy hx
    rw [BitVec.toNat_xor, Nat.xor_comm, sum, Int.ofNat_sub le]
    exact .here h (hy.sub hx)
  · exact fresh_finds h eq (by
      rw [BitVec.toNat_xor]
      exact most_bound (· ^^^ ·) Nat.xor_lt_two_pow hx hy)

/-- The sign of a difference. -/
theorem below_finds (h : s.Holds env words) (hx : x.Is (pick env) v)
    (eq : s.below x = some (s', y)) (low : -2 ^ 64 ≤ v) (high : v < 2 ^ 64) :
    Finds env words s' y (bit (decide (v < 0))).toNat := by
  obtain ⟨s'', q, one, eq⟩ := of_after eq
  cases eq
  refine (floor_finds h hx one).weaken fun more hq => ?_
  have value : ((bit (decide (v < 0))).toNat : Int) = -1 * (v / 2 ^ 64) := by
    by_cases neg : v < 0
    · rw [decide_eq_true neg]
      change (1 : Int) = _
      omega
    · rw [decide_eq_false neg]
      change (0 : Int) = _
      omega
  rw [value]
  refine ⟨Terms.value_scale _ hq.value, ?_, ?_⟩
  · change (0 : Int) ≤ _
    omega
  · change _ ≤ (1 : Int)
    omega

/-- The number with sign. -/
theorem signed_finds (h : s.Holds env words) (hx : x.Is (pick env) v)
    (eq : s.signed x = some (s', y)) : Finds env words s' y (word v).toInt := by
  obtain ⟨s'', q, one, eq⟩ := of_after eq
  cases eq
  refine (canon_finds h (hx.add (Num.const_is _ _)) one).weaken fun more hq => ?_
  have value : (word v).toInt = (word (v + 0x8000000000000000)).toNat + -0x8000000000000000 := by
    rw [word_nat, word, BitVec.toInt_ofInt, Int.bmod_def]
    split <;> omega
  rw [value]
  exact hq.add (Num.const_is _ _)

/-- The product. -/
theorem product_finds (h : s.Holds env words) (hx : x.Is (pick env) v) (hy : y.Is (pick env) w)
    (eq : s.product x y k = some (s', z)) :
    ∃ u, Finds env words s' z u ∧ word u = word (v * w / 2 ^ k) := by
  unfold product at eq
  split at eq
  · rename_i t mul
    rw [Num.force_eq] at eq
    exact ⟨_, floor_finds h (hx.mul hy mul) eq, rfl⟩
  · exact ⟨_, fresh_finds h eq (top_bound (word (v * w / 2 ^ k))), word_self _⟩

/-- The number of bits of a shift. -/
private theorem amount (hy : y.Is ρ w) (const : y.constant = some (.ofNat c)) :
    (word w).toNat % 64 = c % 64 := by
  have := word_nat w
  rw [hy.constant const] at this ⊢
  change ((word (c : Int)).toNat : Int) = (c : Int) % 2 ^ 64 at this
  change (word (c : Int)).toNat % 64 = c % 64
  omega

/-- The result of the analysis describes the result of the operation. -/
theorem apply_finds {op : Binary} (h : s.Holds env words) (hx : x.Is (pick env) v)
    (hy : y.Is (pick env) w) (eq : s.apply op x y = some (s', z)) :
    ∃ u, Finds env words s' z u ∧ word u = op.apply (word v) (word w) := by
  have done {b : Word} (found : Finds env words s' z b.toNat)
      (same : b = op.apply (word v) (word w)) :
      ∃ u, Finds env words s' z u ∧ word u = op.apply (word v) (word w) :=
    ⟨_, found, (word_self b).trans same⟩
  have both {k : Domain → Num → Num → Option (Domain × Num)} {u : Int}
      (eq : after (s.canon x) (fun s x => after (s.canon y) fun s y => k s x y) = some (s', z))
      (next : ∀ {env' s'' x' y'}, s''.Holds env' words → x'.Is (pick env') (word v).toNat →
        y'.Is (pick env') (word w).toNat → k s'' x' y' = some (s', z) →
        Finds env' words s' z u) : Finds env words s' z u := by
    obtain ⟨s1, x', one, eq⟩ := of_after eq
    obtain ⟨s2, y', two, eq⟩ := of_after eq
    exact (canon_finds h hx one).bind fun more h hx' =>
      (canon_finds h (hy.mono more) two).bind fun more' h hy' =>
        next h (hx'.mono more') hy' eq
  cases op with
  | add =>
    cases eq
    exact ⟨_, .here h (hx.add hy), BitVec.ofInt_add _ _⟩
  | sub =>
    cases eq
    refine ⟨_, .here h (hx.sub hy), ?_⟩
    change word (v - w) = word v - word w
    rw [sub_eq_add_neg, BitVec.sub_eq_add_neg, word, BitVec.ofInt_add, BitVec.ofInt_neg]
  | mul =>
    obtain ⟨s1, x', one, eq⟩ := of_after eq
    obtain ⟨s2, y', two, eq⟩ := of_after eq
    obtain ⟨env1, m1, h1, hx1⟩ := canon_finds h hx one
    obtain ⟨env2, m2, h2, hy2⟩ := canon_finds h1 (hy.mono m1) two
    obtain ⟨u, ⟨env3, m3, h3, hz⟩, same⟩ := product_finds h2 (hx1.mono m2) hy2 eq
    refine ⟨u, ⟨env3, m1.trans (m2.trans m3), h3, hz⟩, same.trans ?_⟩
    change _ = word v * word w
    rw [pow_zero, Int.ediv_one, word, BitVec.ofInt_mul]
    exact congrArg₂ (· * ·) (word_self _) (word_self _)
  | high =>
    obtain ⟨s1, x', one, eq⟩ := of_after eq
    obtain ⟨s2, y', two, eq⟩ := of_after eq
    obtain ⟨env1, m1, h1, hx1⟩ := canon_finds h hx one
    obtain ⟨env2, m2, h2, hy2⟩ := canon_finds h1 (hy.mono m1) two
    obtain ⟨u, ⟨env3, m3, h3, hz⟩, same⟩ := product_finds h2 (hx1.mono m2) hy2 eq
    refine ⟨u, ⟨env3, m1.trans (m2.trans m3), h3, hz⟩, same.trans ?_⟩
    change _ = BitVec.ofNat 64 ((word v).toNat * (word w).toNat / 2 ^ 64)
    rw [← BitVec.ofInt_natCast]
    push_cast
    rfl
  | highSigned =>
    obtain ⟨s1, x', one, eq⟩ := of_after eq
    obtain ⟨s2, y', two, eq⟩ := of_after eq
    obtain ⟨env1, m1, h1, hx1⟩ := signed_finds h hx one
    obtain ⟨env2, m2, h2, hy2⟩ := signed_finds h1 (hy.mono m1) two
    obtain ⟨u, ⟨env3, m3, h3, hz⟩, same⟩ := product_finds h2 (hx1.mono m2) hy2 eq
    exact ⟨u, ⟨env3, m1.trans (m2.trans m3), h3, hz⟩, same⟩
  | and => exact done (both eq fun h hx hy => meet_finds h hx hy) rfl
  | or => exact done (both eq fun h hx hy => join_finds h hx hy) rfl
  | xor => exact done (both eq fun h hx hy => flip_finds h hx hy) rfl
  | left =>
    unfold apply at eq
    dsimp only at eq
    split at eq
    · rename_i n const
      cases eq
      refine ⟨_, .here h (hx.times _), ?_⟩
      change word (((1 <<< (n % 64) : Nat) : Int) * v) = word v <<< ((word w).toNat % 64)
      rw [amount hy const, Nat.shiftLeft_eq, one_mul]
      apply BitVec.eq_of_toNat_eq
      apply Int.ofNat.inj
      change ((word _).toNat : Int) = ((word v <<< (n % 64)).toNat : Int)
      rw [word_nat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      push_cast
      rw [word_nat, mul_comm, Int.mul_emod, Int.mul_emod (v % 2 ^ 64)]
      congr 2
      omega
    · exact done (fresh_finds h eq (top_bound _)) rfl
  | right =>
    unfold apply at eq
    dsimp only at eq
    split at eq
    · rename_i n const
      obtain ⟨s1, x', one, eq⟩ := of_after eq
      refine done ((canon_finds h hx one).bind fun more h hx' => ?_) rfl
      have found := floor_finds h hx' eq
      change Finds _ words s' z ((word v >>> ((word w).toNat % 64)).toNat : Int)
      rw [amount hy const, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      push_cast
      exact found
    · exact done (fresh_finds h eq (top_bound _)) rfl
  | rightSigned =>
    unfold apply at eq
    dsimp only at eq
    split at eq
    · rename_i n const
      obtain ⟨s1, x', one, eq⟩ := of_after eq
      refine ⟨_, (signed_finds h hx one).bind fun more h hx' => floor_finds h hx' eq, ?_⟩
      change _ = (word v).sshiftRight ((word w).toNat % 64)
      rw [amount hy const, BitVec.sshiftRight, Int.shiftRight_eq_div_pow]
      push_cast
      rfl
    · exact done (fresh_finds h eq (top_bound _)) rfl
  | less =>
    refine done (both eq fun h hx hy eq => below_finds h (hx.sub hy) eq ?_ ?_) ?_
    all_goals
      have := (word v).isLt
      have := (word w).isLt
    · omega
    · omega
    · refine congrArg bit ?_
      rw [Bool.eq_iff_iff, decide_eq_true_iff, Nat.blt_eq]
      omega
  | lessSigned =>
    obtain ⟨s1, x', one, eq⟩ := of_after eq
    obtain ⟨s2, y', two, eq⟩ := of_after eq
    refine done ((signed_finds h hx one).bind fun more h hx' =>
      (signed_finds h (hy.mono more) two).bind fun more' h hy' =>
        below_finds h ((hx'.mono more').sub hy') eq ?_ ?_) ?_
    all_goals
      have := (word v).toInt_lt
      have := (word w).toInt_lt
      have := (word v).le_toInt
      have := (word w).le_toInt
    · omega
    · omega
    · refine congrArg bit ?_
      rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
      omega
  | equal =>
    refine done (fresh_finds h eq ?_) rfl
    change (((bit _ : Word).toNat : Nat) : Int) ≤ 1
    cases (word v == word w) <;> decide

end Domain

end BtcLean.Impl.ISA.Tape
