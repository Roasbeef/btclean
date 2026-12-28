import BtcLean.Impl.ISA.Tape.AnalysisHolds
import BtcLean.Impl.ISA.Tape.Equation

/-!
  # Checked equations about a run

  Checked claims:
  * A computation that succeeds proves the equations and the bounds for all inputs that respect
    their bounds.
-/

namespace BtcLean.Impl.ISA.Tape

open BtcLean.Impl.Btcd.RiscV (Word)

namespace Domain

/-- The analysis proves an equation. -/
def proves (s : Domain) (n : Nat) (e : Equation) : Bool :=
  match e.target.closed n, s.combine e.parts (e.target.scale (-1)) with
  | true, some (_, p) => p.divides e.modulus
  | _, _ => false

variable {s s' : Domain} {env : List Int} {words : List Word} {a : Operand}

private theorem nat_eq {v : Int} (h : a.value words = some (word v)) :
    a.nat words = (word v).toNat := by
  rw [Operand.nat, h]
  rfl

theorem combine_holds {parts : List (Int × Operand)} {p q : Terms} {v : Int}
    (h : s.Holds env words) (eq : s.combine parts p = some (s', q))
    (hp : p.value (pick env) = some v) : ∃ env', Extends env env' ∧ s'.Holds env' words ∧
      q.value (pick env') = some (v + total words parts) := by
  induction parts generalizing s p v env with
  | nil =>
    cases eq
    exact ⟨env, .refl, h, by rw [total, add_zero]; exact hp⟩
  | cons t rest ih =>
    obtain ⟨c, a⟩ := t
    unfold combine at eq
    split at eq
    · rename_i t ha
      split at eq
      · rename_i s1 x found
        rw [Terms.force_eq] at eq
        obtain ⟨w, ht, va⟩ := read_holds h ha
        obtain ⟨env1, m1, h1, hx⟩ := canon_finds h ht.num found
        obtain ⟨env2, m2, h2, value⟩ := ih h1 eq
          (Terms.value_add (Terms.value_mono m1 hp) (Terms.value_scale c hx.value))
        refine ⟨env2, m1.trans m2, h2, value.trans (congrArg some ?_)⟩
        rw [total, nat_eq va]
        ring
      · contradiction
    · contradiction

/-- The unknowns of the inputs come first. -/
theorem inputs_holds {xs : List Word} {hs : List Nat}
    (fit : Within xs hs) (h : s.Holds env words)
    (eq : s.inputs hs = some s') :
    s'.Holds ((xs.map fun x => (x.toNat : Int)).reverse ++ env) (xs.reverse ++ words) := by
  induction fit generalizing s env words with
  | nil =>
    cases eq
    exact h
  | cons le rest ih =>
    rename_i x high xs hs
    unfold inputs at eq
    split at eq
    · rename_i t found
      unfold input finish at found
      split at found
      · rename_i u y found'
        rw [Num.force_eq] at found
        cases found
        obtain ⟨held, hy⟩ := fresh_exact h found' (Int.ofNat_le.mpr le)
        have held := push_holds held hy
        rw [word_self] at held
        have := ih held eq
        simpa using this
      · contradiction
    · contradiction

theorem proves_holds {e : Equation} {inputs : List Int} (h : s.Holds env words)
    (agree : ∀ i, i < inputs.length → pick env i = some (inputs.getD i 0))
    (eq : s.proves inputs.length e = true) :
    (e.modulus : Int) ∣ total words e.parts - e.target.eval inputs := by
  unfold proves at eq
  split at eq
  · rename_i s1 p closed found
    obtain ⟨env1, m1, h1, value⟩ := combine_holds h found
      (Terms.value_scale (-1) (Terms.value_eval agree closed))
    have := Terms.divides_value eq value
    rwa [show -1 * e.target.eval inputs + total words e.parts =
      total words e.parts - e.target.eval inputs by ring] at this
  · contradiction

end Domain

/-- Analyse a run and check equations and bounds. -/
def check (Ps : List Promise) (hs : List Nat) (ops : List Operation) (equations : List Equation)
    (bounds : List (Operand × Nat)) : Bool :=
  match Domain.start.inputs hs with
  | some s => match s.run Ps ops with
    | some s => equations.all (s.proves hs.length) && bounds.all fun l => s.limits l.1 l.2
    | none => false
  | none => false

/-- The equations and the bounds hold for all inputs that respect their bounds. -/
theorem check_holds {Ps : List Promise} {hs : List Nat} {ops : List Operation}
    {equations : List Equation} {bounds : List (Operand × Nat)} {F : Calls}
    (h : check Ps hs ops equations bounds = true) (kept : ∀ P ∈ Ps, P.Kept F)
    {xs : List Word} (fit : Within xs hs) :
    (∀ e ∈ equations, (e.modulus : Int) ∣ total (words F xs.reverse ops) e.parts -
      e.target.eval (xs.map fun x => (x.toNat : Int))) ∧
    ∀ l ∈ bounds, l.1.nat (words F xs.reverse ops) ≤ l.2 := by
  unfold check at h
  split at h
  · rename_i s first
    split at h
    · rename_i s' second
      have one := Domain.inputs_holds fit Domain.start_holds first
      obtain ⟨env, more, held⟩ := Domain.run_holds (F := F) one kept second
      rw [List.append_nil] at held
      rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h
      have length : (xs.map fun x => (x.toNat : Int)).length = hs.length := by
        rw [List.length_map]
        exact fit.length_eq
      refine ⟨fun e mem => ?_, fun l mem => ?_⟩
      case refine_2 =>
        obtain ⟨x, value, le⟩ := Domain.limits_holds held (h.2 l mem)
        rwa [Operand.nat, value]
      refine Domain.proves_holds held (fun i lt => more _ _ ?_) (length ▸ h.1 e mem)
      rw [List.append_nil, pick, List.reverse_reverse, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem lt]
      rfl
    · contradiction
  · contradiction

end BtcLean.Impl.ISA.Tape
