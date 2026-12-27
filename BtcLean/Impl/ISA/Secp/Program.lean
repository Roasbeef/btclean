import BtcLean.Impl.ISA.Secp.Link

/-!
  # Computations with field elements

  Checked claims:
  * If the check of a run succeeds, all its steps hold.
-/

namespace BtcLean.Impl.ISA.Secp

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Tape
open BtcLean.Secp256k1 (fieldPrime)

/-- The field functions that a run can call. The numbers are the same for each instruction set. -/
structure FieldCalls (F : Calls) : Prop where
  /-- Function 0 multiplies. -/
  mul : Multiplies (F 0)
  /-- Function 1 squares. -/
  sqr : Squares (F 1)
  /-- Function 2 reduces completely. -/
  normal : Normalizes (F 2)
  /-- Function 3 reduces completely, in variable time. -/
  normalVar : Normalizes (F 3)
  /-- Function 4 gives small limbs. -/
  weak : Weakens (F 4)
  /-- Function 5 compares with zero. -/
  zero : TestsZero (F 5)
  /-- Function 6 compares with zero, in variable time. -/
  zeroVar : TestsZero (F 6)

/-- The bounds of the field functions. -/
def promises : List Promise :=
  [⟨0, magnitude 8 ++ magnitude 8, magnitude 1⟩, ⟨1, magnitude 8, magnitude 1⟩,
    ⟨2, magnitude 32, tight⟩, ⟨3, magnitude 32, tight⟩, ⟨4, magnitude 32, magnitude 1⟩,
    ⟨5, magnitude 32, [1]⟩, ⟨6, magnitude 32, [1]⟩]

variable {F : Calls} {e : Extract} {last : Nat} {args : List Word} {w : Nat → Word}

/-- A bound of a row is a bound of each word. -/
theorem of_row {f : Result} {n : Nat} {args : List Word} {bs : List Nat}
    (h : Within (row f n args) bs) {j b : Nat} (at_ : bs[j]? = some b) :
    (f args j).toNat ≤ b := by
  have size : bs.length = n := by
    rw [← h.length_eq, row, List.length_map, List.length_range]
  have lt : j < n := size ▸ (List.getElem?_eq_some_iff.mp at_).choose
  have := (List.forall₂_iff_get.mp h).2 j (by simpa [row] using lt) (size.symm ▸ lt)
  simp only [row, List.get_eq_getElem, List.getElem_map, List.getElem_range] at this
  exact this.trans_eq (List.getElem?_eq_some_iff.mp at_).choose_spec

private theorem split {xs : List Word} {hs ks : List Nat} (h : Within xs (hs ++ ks)) :
    ∃ a b, xs = a ++ b ∧ Within a hs ∧ Within b ks := by
  refine ⟨xs.take hs.length, xs.drop hs.length, (List.take_append_drop _ _).symm, ?_, ?_⟩
  · exact List.forall₂_take_append xs hs ks h
  · exact List.forall₂_drop_append xs hs ks h

private theorem zero_small {f : Result} (h : TestsZero f) {xs : List Word}
    (fit : Within xs (magnitude 32)) {j b : Nat} (at_ : [1][j]? = some b) :
    (f xs j).toNat ≤ b := by
  match j, at_ with
  | 0, rfl =>
    rw [h xs fit]
    split <;> decide

/-- The field functions keep the promises. -/
theorem FieldCalls.kept (h : FieldCalls F) : ∀ P ∈ promises, P.Kept F := by
  simp only [promises, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true]
  refine ⟨fun xs fit j b at_ => ?_, fun xs fit j b at_ => of_row (h.sqr xs fit).1 at_,
    fun xs fit j b at_ => of_row (h.normal xs fit).1 at_,
    fun xs fit j b at_ => of_row (h.normalVar xs fit).1 at_,
    fun xs fit j b at_ => of_row (h.weak xs fit).1 at_,
    fun xs fit j b at_ => zero_small h.zero fit at_,
    fun xs fit j b at_ => zero_small h.zeroVar fit at_⟩
  obtain ⟨a, b, rfl, ha, hb⟩ := split fit
  exact of_row (h.mul a b ha hb).1 at_

/-- The check of a run. The lists `bounds` and `more` have other facts. -/
def Extract.programmed (e : Extract) (hs : List Nat) (last : Nat) (links : List Link)
    (bounds : List (List Operand × List Nat)) (more : List Equation)
    (others : List Promise := []) : Bool :=
  let all := links.flatMap Link.bounds ++ bounds
  check (promises ++ others) hs e.ops (links.flatMap Link.equations ++ more)
      (all.flatMap fun b => b.1.zip b.2) && e.numbered hs.length last &&
    Link.fitsDown e.ops last e.ops last links.reverse && all.all fun b => b.1.length.beq b.2.length

/-- The words of a call. -/
theorem call_words (trace : Trace F e last args w) {f : Nat} {x : List Operand} :
    ∀ {z : List Operand} {j : Nat}, Link.ops e.ops last (.call f x) j z = true →
      z.map (·.of w) = (List.range' j z.length).map (F f (x.map (·.of w)))
  | [], _, _ => rfl
  | .node i :: rest, j, h => by
    simp only [Link.ops, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [List.map_cons, call_words trace h.2, List.length_cons, List.range'_succ, List.map_cons]
    exact congrArg (· :: _) (trace.step h.1.1 (Nat.le_of_ble_eq_true h.1.2))
  | .const _ :: _, _, h => by simp [Link.ops] at h

private theorem row_words (trace : Trace F e last args w) {f : Nat} {x z : List Operand}
    (h : Link.ops e.ops last (.call f x) 0 z = true) (five : z.length.beq 5 = true) :
    z.map (·.of w) = row (F f) 5 (x.map (·.of w)) := by
  rw [call_words trace h, Nat.eq_of_beq_eq_true five, row, List.range_eq_range']

/-- The words of a selection. -/
theorem pick_words (trace : Trace F e last args w) {c : Operand} :
    ∀ {x y z : List Operand}, Link.picks e.ops last c x y z = true →
      z.map (·.of w) = if c.of w = 0 then y.map (·.of w) else x.map (·.of w)
  | [], [], [], _ => by split <;> rfl
  | x :: xs, y :: ys, .node i :: zs, h => by
    simp only [Link.picks, Bool.and_eq_true, decide_eq_true_eq] at h
    have one := trace.step h.1.1 (Nat.le_of_ble_eq_true h.1.2)
    rw [List.map_cons, pick_words trace h.2, Operand.of, one, Operation.of]
    by_cases zero : c.of w = 0
    · rw [zero]
      rfl
    · rw [beq_eq_false_iff_ne.mpr zero]
      simp only [zero, ite_false, List.map_cons]
  | [], [], _ :: _, h => by simp [Link.picks] at h
  | [], _ :: _, _, h => by simp [Link.picks] at h
  | _ :: _, [], _, h => by simp [Link.picks] at h
  | _ :: _, _ :: _, [], h => by simp [Link.picks] at h
  | _ :: _, _ :: _, .const _ :: _, h => by simp [Link.picks] at h

private theorem modEq {a b : Nat} (h : a ≡ b [MOD fieldPrime]) :
    (a : ZMod fieldPrime) = (b : ZMod fieldPrime) := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h

private theorem line_value {l : List (Int × List Operand)} :
    ((sumOf w (l.flatMap fun t => weigh 52 t.1 t.2) : Int) : ZMod fieldPrime) =
      (l.map fun t => (t.1 : ZMod fieldPrime) * field w t.2).sum := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    rw [List.flatMap_cons, sumOf_append, sumOf_weigh, List.map_cons, List.sum_cons, ← ih, field,
      element]
    push_cast
    rfl

private theorem link_holds (calls : FieldCalls F) (trace : Trace F e last args w) {l : Link}
    (fits : l.fits e.ops last = true)
    (bound : ∀ b ∈ l.bounds, Within (b.1.map (·.of w)) b.2)
    (eq : ∀ q ∈ l.equations, (q.modulus : Int) ∣ sumOf w q.parts -
      q.target.eval (args.map fun x => (x.toNat : Int))) : l.Holds F w := by
  cases l with
  | mul x y z =>
    simp only [Link.fits, Bool.and_eq_true] at fits
    have := calls.mul _ _ (bound _ (.head _)) (bound _ (.tail _ (.head _)))
    rw [Link.Holds, field, row_words trace fits.1 fits.2, List.map_append, modEq this.2,
      Nat.cast_mul]
    rfl
  | sqr x z =>
    simp only [Link.fits, Bool.and_eq_true] at fits
    have := calls.sqr _ (bound _ (.head _))
    rw [Link.Holds, field, row_words trace fits.1 fits.2, modEq this.2, Nat.cast_mul]
    rfl
  | normal f x z =>
    simp only [Link.fits, Bool.and_eq_true, Bool.or_eq_true] at fits
    have calls : Normalizes (F f) := by
      rcases fits.2 with h | h <;> rw [Nat.eq_of_beq_eq_true h]
      · exact calls.normal
      · exact calls.normalVar
    have := calls _ (bound _ (.head _))
    rw [Link.Holds, field, row_words trace fits.1.1 fits.1.2, this.2]
    exact ⟨ZMod.natCast_mod _ _, Nat.mod_lt _ BtcLean.Secp256k1.fieldPrime_pos⟩
  | weak x z =>
    simp only [Link.fits, Bool.and_eq_true] at fits
    have := calls.weak _ (bound _ (.head _))
    rw [Link.Holds, field, row_words trace fits.1 fits.2, modEq this.2]
    rfl
  | zero f x z =>
    simp only [Link.fits, Bool.and_eq_true, Bool.or_eq_true] at fits
    have calls : TestsZero (F f) := by
      rcases fits.2 with h | h <;> rw [Nat.eq_of_beq_eq_true h]
      · exact calls.zero
      · exact calls.zeroVar
    have words := call_words trace fits.1
    have := calls _ (bound _ (.head _))
    rw [Link.Holds, show z.of w = F f (x.map (·.of w)) 0 from (List.cons.inj words).1, this]
    simp only [field, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
  | pick c x y z =>
    rw [Link.Holds, field, pick_words trace fits]
    split <;> rfl
  | call f x j z => exact call_words trace fits
  | line z l =>
    have := eq _ (.head _)
    rw [show Terms.eval _ [] = 0 from rfl, sub_zero, sumOf_append, sumOf_weigh] at this
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr this
    push_cast at this
    rw [line_value] at this
    rw [Link.Holds, field, element]
    linear_combination -this

/-- All steps of a checked run hold. -/
theorem Extract.program {hs : List Nat} {links : List Link}
    {bounds : List (List Operand × List Nat)} {more : List Equation} {others : List Promise}
    (h : Extract.programmed e hs last links bounds more others = true) (calls : FieldCalls F)
    (fit : Within args hs) (kept : ∀ P ∈ others, P.Kept F := by simp) :
    ∃ w, Trace F e last args w ∧ (∀ l ∈ links, l.Holds F w) ∧
      (∀ b ∈ bounds, Within (b.1.map (·.of w)) b.2) ∧
      ∀ q ∈ more, (q.modulus : Int) ∣ sumOf w q.parts -
        q.target.eval (args.map fun x => (x.toNat : Int)) := by
  simp only [Extract.programmed, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨ok, numbers⟩, down⟩, sizes⟩ := h
  have fits : ∀ l ∈ links, l.fits e.ops last = true := fun l mem =>
    Link.fitsDown_fits (l := e.ops) (le_refl last) (by rwa [Nat.sub_self, List.drop_zero]) l
      (List.mem_reverse.mpr mem)
  obtain ⟨w, trace, eq, bound⟩ := Tape.Extract.checked_trace ok numbers
    (fun P mem => (List.mem_append.mp mem).elim (calls.kept P) (kept P)) fit
  have within (b) (mem : b ∈ links.flatMap Link.bounds ++ bounds) :
      Within (b.1.map (·.of w)) b.2 :=
    within_outs (Nat.eq_of_beq_eq_true (sizes b mem)) fun q at_ =>
      bound q (List.mem_flatMap.mpr ⟨b, mem, at_⟩)
  refine ⟨w, trace, fun l mem => link_holds calls trace (fits l mem) (fun b at_ => within b
    (List.mem_append_left _ (List.mem_flatMap.mpr ⟨l, mem, at_⟩))) fun q at_ => eq q
    (List.mem_append_left _ (List.mem_flatMap.mpr ⟨l, mem, at_⟩)), fun b at_ => within b
    (List.mem_append_right _ at_), fun q at_ => eq q (List.mem_append_right _ at_)⟩

end BtcLean.Impl.ISA.Secp
