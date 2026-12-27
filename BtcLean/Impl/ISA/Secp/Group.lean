import BtcLean.Impl.ISA.Secp.Jacobian
import BtcLean.Impl.ISA.Secp.Program

/-!
  # What the group functions of libsecp256k1 compute

  The first ten words of a point are its coordinates `x` and `y`. A Jacobian point also has the
  coordinate `z`. The last word tells if the point is the point at infinity.
-/

namespace BtcLean.Impl.ISA.Secp

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Tape

/-- The coordinate that starts at word `k`. -/
def coordinate (xs : List Word) (k : Nat) : Fp := (element ((xs.drop k).take 5) : Fp)

/-- The bounds of a Jacobian point. -/
def gejBounds : List Nat := magnitude 4 ++ magnitude 4 ++ magnitude 1 ++ [2 ^ 32 - 1]

/-- The bounds of an affine point. -/
def geBounds : List Nat := magnitude 4 ++ magnitude 3 ++ [2 ^ 32 - 1]

/-- The words describe this point with Jacobian coordinates. -/
def IsGej (xs : List Word) (P : Group) : Prop :=
  Within xs gejBounds ∧ if xs.getD 15 0 = 0 then
    Jacobian (coordinate xs 0) (coordinate xs 5) (coordinate xs 10) P else P = 0

/-- The words describe this point with affine coordinates. -/
def IsGe (xs : List Word) (P : Group) : Prop :=
  Within xs geBounds ∧ if xs.getD 10 0 = 0 then
    ∃ h, P = .some (coordinate xs 0) (coordinate xs 5) h else P = 0

/-- The function doubles a point. -/
def Doubles (f : Result) : Prop :=
  ∀ (a : List Word) (P : Group), IsGej a P → IsGej (row f 16 a) (P + P)

/-- The function adds an affine point to a point. -/
def Adds (f : Result) : Prop :=
  ∀ (a b : List Word) (P Q : Group), IsGej a P → IsGe b Q → IsGej (row f 16 (a ++ b)) (P + Q)

/-- The function adds an affine point to a point and stores the ratio of the third coordinates.
The first point of a ratio is not the point at infinity. -/
def AddsWithRatio (f : Result) : Prop :=
  ∀ (a b c : List Word) (P Q : Group), IsGej a P → IsGe b Q → c.length = 5 →
    IsGej ((row f 21 (a ++ b ++ c)).take 16) (P + Q) ∧ (P ≠ 0 →
      Within ((row f 21 (a ++ b ++ c)).drop 16) (magnitude 8) ∧
      coordinate (row f 21 (a ++ b ++ c)) 10 =
        coordinate a 10 * coordinate (row f 21 (a ++ b ++ c)) 16)

/-- A coordinate among the arguments of a run. -/
theorem coordinate_argument {F : Calls} {e : Extract} {last : Nat} {args : List Word}
    {w : Nat → Word} (h : Trace F e last args w) {k : Nat} (lt : k + 5 ≤ args.length) :
    coordinate args k = field w (five k) := by
  rw [coordinate, field]
  refine congrArg (fun l => ((element l : Nat) : Fp)) (List.ext_getElem? fun i => ?_)
  rcases Nat.lt_or_ge i 5 with small | big
  · rw [List.getElem?_take_of_lt small, List.getElem?_drop,
      List.getElem?_eq_getElem (by omega : k + i < args.length)]
    have := h.arg (k + i) (by omega)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at this
    rw [← this]
    match i, small with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl
  · rw [List.getElem?_eq_none (by rw [List.length_take]; omega),
      List.getElem?_eq_none (by exact big)]

/-- One word within its bound. -/
theorem of_getD {xs : List Word} {hs : List Nat} (h : Within xs hs) {k b : Nat}
    (at_ : hs[k]? = some b) (small : b < 2 ^ 64 := by decide) :
    xs.getD k 0 ≤ BitVec.ofNat 64 b := by
  have lt := (List.getElem?_eq_some_iff.mp at_).choose
  have eq := (List.getElem?_eq_some_iff.mp at_).choose_spec
  have := (List.forall₂_iff_get.mp h).2 k (h.length_eq ▸ lt) lt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (h.length_eq ▸ lt), BitVec.le_def,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  exact this.trans_eq eq

/-- The first arguments of a run are the first words of the run. -/
theorem arguments_words {F : Calls} {e : Extract} {last : Nat} {args : List Word} {w : Nat → Word}
    (h : Trace F e last args w) {n : Nat} (le : n ≤ args.length) :
    (nodes (List.range n)).map (·.of w) = args.take n := by
  refine List.ext_getElem (by simp [nodes, le]) fun i small _ => ?_
  have small : i < n := by simpa [nodes] using small
  simp only [nodes, List.getElem_map, List.getElem_range, List.getElem_take, Operand.of]
  rw [h.arg i (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
    Option.getD_some]

/-- A coordinate of the first words. -/
theorem coordinate_left {a b : List Word} {k : Nat} (le : k + 5 ≤ a.length) :
    coordinate (a ++ b) k = coordinate a k := by
  rw [coordinate, coordinate, List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by rw [List.length_drop]; omega)]

/-- A coordinate of the words that follow. -/
theorem coordinate_right {a b : List Word} {n k : Nat} (size : a.length = n) :
    coordinate (a ++ b) (n + k) = coordinate b k := by
  subst size
  rw [coordinate, coordinate, List.drop_length_add_append]

/-- A coordinate among the results. -/
theorem coordinate_words {w : Nat → Word} {l : List Nat} {k : Nat} {x : List Nat}
    (h : (l.drop k).take 5 = x) : coordinate ((nodes l).map (·.of w)) k = field w (nodes x) := by
  subst h
  rw [coordinate, field]
  simp only [nodes, List.map_take, List.map_drop]

end BtcLean.Impl.ISA.Secp
