import BtcLean.Impl.ISA.Tape.Product
import BtcLean.Impl.ISA.Tape.Reduction

/-!
  # Functions that reduce a number

  Such a function computes a number below twice the modulus. It compares this number with the
  modulus, and it adds the complement of the modulus if the number is not smaller.

  Checked claims:
  * The function gives the remainder.
  * The number before the comparison has the right remainder.
-/

namespace BtcLean.Impl.ISA.Tape

set_option exponentiation.threshold 400

open BtcLean.Impl.Btcd.RiscV (Word)

/-- The greatest number for some bounds of the limbs. -/
def highest (b : Nat) : List Nat → Nat
  | [] => 0
  | h :: hs => h + 2 ^ b * highest b hs

/-- A number is not greater than the bound. -/
theorem limbs_le {b : Nat} : ∀ {xs : List Word} {hs : List Nat}, Within xs hs →
    limbs b xs ≤ highest b hs
  | [], _, h => by
    cases h
    exact Nat.le_refl _
  | x :: xs, _, h => by
    cases h with
    | cons one rest =>
      exact Nat.add_le_add one (Nat.mul_le_mul_left _ (limbs_le rest))

theorem sumOf_append {w : Nat → Word} {k l : List (Int × Operand)} :
    sumOf w (k ++ l) = sumOf w k + sumOf w l := by
  induction k with
  | nil => exact (zero_add _).symm
  | cons t k ih => rw [List.cons_append, sumOf, sumOf, ih, add_assoc]

/-- The equation of a reduction. The words `near` have the number before the comparison, and
word `x` has its result. -/
def Extract.reduction (e : Extract) (b M : Nat) (near : List Operand) (x : Operand) : Equation :=
  ⟨weigh b 1 e.outs ++ (weigh b (-1) near ++ [(-((2 ^ 256 - M : Nat) : Int), x)]), [], 2 ^ 256⟩

/-- The check of a reduction. The lists `bs` and `vs` have the bounds of the results and of the
number before the comparison. The lists `more` and `limit` have other facts, for example to show
that this number is small. -/
def Extract.reduces (e : Extract) (Ps : List Promise) (hs bs vs : List Nat) (b M last : Nat)
    (near : List Operand) (x : Operand) (more : List Equation) (limit : List (Operand × Nat)) :
    Bool :=
  check Ps hs e.ops (e.reduction b M near x :: more) (e.outs.zip bs ++ (near.zip vs ++ limit)) &&
    e.numbered hs.length last && e.outs.length.beq bs.length && near.length.beq vs.length &&
    Nat.blt (highest b bs) (2 ^ 256) && Nat.blt M (2 ^ 256)

/-- The facts of a checked run. -/
structure Facts (F : Calls) (e : Extract) (last : Nat) (args : List Word) (vs : List Nat)
    (near : List Operand) (more : List Equation) (limit : List (Operand × Nat)) (w : Nat → Word) :
    Prop where
  /-- The words follow the operations. -/
  trace : Trace F e last args w
  /-- The bounds of the number before the comparison. -/
  within : Within (near.map (·.of w)) vs
  /-- The equations. -/
  more : ∀ q ∈ more, (q.modulus : Int) ∣ sumOf w q.parts -
    q.target.eval (args.map fun x => (x.toNat : Int))
  /-- The bounds. -/
  limit : ∀ l ∈ limit, (l.1.of w).toNat ≤ l.2

/-- A checked function gives the remainder. The number before the comparison must be small, and
the comparison must be correct. -/
theorem Extract.remainder {e : Extract} {Ps : List Promise} {hs bs vs : List Nat} {F : Calls}
    {b M last : Nat} {near : List Operand} {x : Operand} {args : List Word}
    {more : List Equation} {limit : List (Operand × Nat)}
    (h : e.reduces Ps hs bs vs b M last near x more limit = true)
    (kept : ∀ P ∈ Ps, P.Kept F) (fit : Within args hs)
    (small : ∀ w, Facts F e last args vs near more limit w → limbs b (near.map (·.of w)) < 2 * M)
    (compare : ∀ w, Facts F e last args vs near more limit w →
      (wide b (near.map (·.of w))).ult (BitVec.ofNat 320 (2 * M)) = true →
      x.of w = bif (wide b (near.map (·.of w))).ult (BitVec.ofNat 320 M) then 0#64 else 1#64) :
    ∃ w, Facts F e last args vs near more limit w ∧
      limbs b (e.result F args) = limbs b (near.map (·.of w)) % M ∧
      Within (e.result F args) bs := by
  simp only [reduces, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨ok, numbers⟩, size⟩, size'⟩, top⟩, below⟩ := h
  obtain ⟨w, trace, eq, bound⟩ := checked_trace ok numbers kept fit
  have outs : Within (e.result F args) bs := by
    rw [trace.result]
    exact within_outs (Nat.eq_of_beq_eq_true size) fun q mem =>
      bound q (List.mem_append_left _ mem)
  have inner : Within (near.map (·.of w)) vs :=
    within_outs (Nat.eq_of_beq_eq_true size') fun q mem =>
      bound q (List.mem_append_right _ (List.mem_append_left _ mem))
  have facts : Facts F e last args vs near more limit w := ⟨trace, inner,
    fun q mem => eq q (.tail _ mem),
    fun l mem => bound l (List.mem_append_right _ (List.mem_append_right _ mem))⟩
  refine ⟨w, facts, ?_, outs⟩
  have second := eq _ (.head _)
  rw [reduction] at second
  dsimp only at second
  rw [sumOf_append, sumOf_append, sumOf_weigh, sumOf_weigh, one_mul, ← trace.result] at second
  have small := small w facts
  have below := Nat.blt_eq.mp below
  have twice : 2 * M < 2 ^ 320 := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left below
    (by decide)) (show 2 * 2 ^ 256 ≤ 2 ^ 320 from
      (Nat.pow_le_pow_iff_right (a := 2) (by decide)).mpr (show 257 ≤ 320 by decide))
  have same : (wide b (near.map (·.of w))).toNat = limbs b (near.map (·.of w)) :=
    wide_value (Nat.lt_trans small twice)
  refine reduce_once (x := (x.of w).toNat) ?_ small below.le ?_
    (Nat.lt_of_le_of_lt (limbs_le outs) (Nat.blt_eq.mp top))
  · rw [compare w facts (by
        rwa [BitVec.ult, same, BitVec.toNat_ofNat, Nat.mod_eq_of_lt twice, decide_eq_true_iff]),
      BitVec.ult, same, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : M < 2 ^ 320)]
    split <;> rename_i big
    · rw [decide_eq_false (by omega)]
      rfl
    · rw [decide_eq_true (by omega)]
      rfl
  · rw [show Terms.eval _ [] = 0 from rfl, sub_zero, sumOf, sumOf,
      Nat.cast_sub below.le] at second
    push_cast at second ⊢
    convert second using 1
    ring

/-- The check of the number before the comparison. -/
def Extract.approaches (e : Extract) (Ps : List Promise) (hs vs : List Nat) (b M last : Nat)
    (near : List Operand) (from_ : Terms) : Bool :=
  check Ps hs e.ops [⟨weigh b 1 near, from_, M⟩] (near.zip vs) && e.numbered hs.length last &&
    near.length.beq vs.length

/-- The number before the comparison has the right remainder. -/
theorem Extract.approach {e : Extract} {Ps : List Promise} {hs vs : List Nat} {F : Calls}
    {b M last t : Nat} {near : List Operand} {from_ : Terms} {args : List Word}
    (h : e.approaches Ps hs vs b M last near from_ = true) (kept : ∀ P ∈ Ps, P.Kept F)
    (fit : Within args hs) (value : from_.eval (args.map fun x => (x.toNat : Int)) = t) :
    ∃ w, Trace F e last args w ∧ Within (near.map (·.of w)) vs ∧
      limbs b (near.map (·.of w)) ≡ t [MOD M] := by
  simp only [approaches, Bool.and_eq_true] at h
  obtain ⟨w, trace, eq, bound⟩ := checked_trace h.1.1 h.1.2 kept fit
  refine ⟨w, trace, within_outs (Nat.eq_of_beq_eq_true h.2) bound, ?_⟩
  have := eq _ (.head _)
  rw [value, sumOf_weigh, one_mul] at this
  exact (Nat.modEq_iff_dvd.mpr this).symm

/-- A function that keeps the number modulo `M`. -/
theorem Extract.congruent {e : Extract} {Ps : List Promise} {hs bs : List Nat} {F : Calls}
    {b M last t : Nat} {from_ : Terms} {args : List Word}
    (h : e.approaches Ps hs bs b M last e.outs from_ = true) (kept : ∀ P ∈ Ps, P.Kept F)
    (fit : Within args hs) (value : from_.eval (args.map fun x => (x.toNat : Int)) = t) :
    Within (e.result F args) bs ∧ limbs b (e.result F args) ≡ t [MOD M] := by
  obtain ⟨w, trace, outs, eq⟩ := Extract.approach h kept fit value
  rw [trace.result]
  exact ⟨outs, eq⟩

/-- A wide comparison and subtraction give the remainder. -/
theorem wide_reduce {b M : Nat} {r v : List Word} (small : limbs b v < 2 * M)
    (big : 2 * M < 2 ^ 320) (top : limbs b r < 2 ^ 320)
    (h : wide b r = bif (wide b v).ult (BitVec.ofNat 320 M) then wide b v
      else wide b v - BitVec.ofNat 320 M) : limbs b r = limbs b v % M := by
  have hv := wide_value (Nat.lt_trans small big)
  have hm : (BitVec.ofNat 320 M).toNat = M :=
    (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (by omega))
  rw [← wide_value top, h, BitVec.ult, hv, hm]
  by_cases lt : limbs b v < M
  · rw [decide_eq_true lt, Nat.mod_eq_of_lt lt]
    exact hv
  · rw [decide_eq_false lt, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
      Bool.cond_false, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hv, hm]; omega), hv, hm]

/-- A number below twice the modulus has the remainder zero if it is zero or the modulus. -/
theorem wide_zero {b M : Nat} {v : List Word} (small : limbs b v < 2 * M)
    (big : 2 * M < 2 ^ 320) :
    limbs b v % M = 0 ↔ wide b v = 0 ∨ wide b v = BitVec.ofNat 320 M := by
  have hv := wide_value (Nat.lt_trans small big)
  have hm : (BitVec.ofNat 320 M).toNat = M :=
    (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (by omega))
  rw [← BitVec.toNat_inj, ← BitVec.toNat_inj, hv, hm]
  change _ ↔ _ = 0 ∨ _
  by_cases lt : limbs b v < M
  · rw [Nat.mod_eq_of_lt lt]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

end BtcLean.Impl.ISA.Tape
