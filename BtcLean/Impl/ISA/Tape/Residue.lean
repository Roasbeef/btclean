import BtcLean.Impl.ISA.Tape.Quotient

/-!
  # Words as integers

  A run computes modulo 2^64. The analysis works with the integer without the reduction as long
  as possible, because its polynomial is simpler.

  Checked claims:
  * The reduced integer is the value of the word.
  * What the analysis learns about a word is true.
-/

namespace BtcLean.Impl.ISA.Tape

open BtcLean.Impl.Btcd.RiscV (Word)

/-- The word of an integer. -/
abbrev word (v : Int) : Word := BitVec.ofInt 64 v

/-- The reduced integer is the value of the word. -/
theorem word_nat (v : Int) : ((word v).toNat : Int) = v % 2 ^ 64 := by
  rw [word, BitVec.toNat_ofInt]
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))

/-- The integer of a reduced number. -/
theorem word_mod (v : Int) : word (v % 2 ^ 64) = word v := by
  apply BitVec.eq_of_toNat_eq
  have one := word_nat (v % 2 ^ 64)
  have two := word_nat v
  omega

/-- Integers with the same word. -/
theorem word_eq {v w : Int} (h : v % 2 ^ 64 = w % 2 ^ 64) : word v = word w := by
  rw [← word_mod v, h, word_mod]

/-- The word of its own value. -/
theorem word_self (x : Word) : word x.toNat = x := by
  apply BitVec.eq_of_toNat_eq
  have := word_nat x.toNat
  have := x.isLt
  omega

namespace Domain

/-- The largest word. -/
def top : Int := .ofNat 0xffffffffffffffff

/-- The number is the value of a word. -/
def small (x : Num) : Bool := atMost 0 x.low && atMost x.high top

/-- Remember the quotient with 2^64 of a polynomial that is the value of a word. -/
def learn (s : Domain) (x : Num) : Domain := match small x with
  | false => s
  | true => match Terms.reduce 64 (x.terms.rest 63) with
    | (j, r) => match r with
      | [] => s
      | [_] => s
      | r => match s.recall j r with
        | some _ => s
        | none => ((x.terms.quotient 63).scale (-1)).force fun q =>
          ⟨s.atoms, s.count, s.facts.insert (Fact.key j r) ⟨j, r, q⟩, s.nodes, s.size⟩

/-- Reduce a number modulo 2^64. -/
def canon (s : Domain) (x : Num) : Option (Domain × Num) := match small x with
  | true => some (s, x)
  | false => match s.floor x 64 with
    | some (s', q) => (x.terms.add (q.terms.scale (-0x10000000000000000))).force fun p =>
      some (s', ⟨p, 0, top⟩)
    | none => none

variable {s s' : Domain} {env : List Int} {words : List Word} {x y : Num} {v : Int}

theorem small_bounds (h : small x = true) (hx : x.Is (pick env) v) : 0 ≤ v ∧ v < 2 ^ 64 := by
  rw [small, Bool.and_eq_true] at h
  have one := (le_of_atMost h.1).trans hx.low
  have two := hx.high.trans (le_of_atMost h.2)
  exact ⟨one, two.trans_lt (by decide)⟩

/-- What the analysis learns is true. -/
theorem learn_holds (h : s.Holds env words) (hx : x.Is (pick env) v) :
    (s.learn x).Holds env words := by
  unfold learn
  split
  · exact h
  · rename_i fit
    obtain ⟨low, high⟩ := small_bounds fit hx
    obtain ⟨y, z, hy, hz, eq⟩ := Terms.value_split (s := 63) hx.value
    obtain ⟨w, hw, div⟩ := Terms.reduce_value (k := 64) hz
    generalize Terms.reduce 64 (x.terms.rest 63) = both at hw div ⊢
    obtain ⟨j, r⟩ := both
    dsimp only at hw div ⊢
    split
    · exact h
    · exact h
    · split
      · exact h
      · rw [Terms.force_eq]
        refine ⟨h.count, h.size, h.atoms, h.facts.insert
          ⟨w, -1 * y, hw, Terms.value_scale _ hy, ?_⟩, h.nodes⟩
        rw [div]
        rw [show ((2 <<< 63 : Nat) : Int) = 2 ^ 64 from rfl] at eq
        omega

/-- The reduced number is the value of the word. -/
theorem canon_holds (h : s.Holds env words) (eq : s.canon x = some (s', y))
    (hx : x.Is (pick env) v) : ∃ env', Extends env env' ∧ s'.Holds env' words ∧
      y.Is (pick env') (word v).toNat := by
  unfold canon at eq
  rw [word_nat]
  split at eq
  · rename_i fit
    cases eq
    obtain ⟨low, high⟩ := small_bounds fit hx
    rw [Int.emod_eq_of_lt low high]
    exact ⟨env, .refl, h, hx⟩
  · split at eq
    · rename_i q found
      rw [Terms.force_eq] at eq
      cases eq
      obtain ⟨env', more, held, value⟩ := floor_holds h found hx
      refine ⟨env', more, held, ?_, Int.emod_nonneg _ (by decide), ?_⟩
      · rw [Terms.value_add (Terms.value_mono more hx.value) (Terms.value_scale _ value.value)]
        congr 1
        omega
      · have := Int.emod_lt_of_pos v (b := 2 ^ 64) (by decide)
        change v % 2 ^ 64 ≤ 0xffffffffffffffff
        omega
    · contradiction

end Domain

end BtcLean.Impl.ISA.Tape
