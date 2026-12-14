import BtcLean.Impl.ISA.Initial

/-!
  # Reading the operands of Core's memcmp import

  The import compares bytes in address order as unsigned integers.
  Its C result constrains the sign of the low 32 bits. The caller
  supplies the ABI, readable spans and the permitted scratch effects.

  Checked claims:
  * The sign agrees with the first differing byte.
  * Every pair of memory ranges admits a result.
  * The low word is zero exactly for equal represented byte lists.
-/

namespace BtcLean.Impl.ISA.Core.Memcmp

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open Tokenizer (word)

variable {m : Memory} {a b ret : Word} {n : Nat} {xs ys : List UInt8}

/-- Read exactly n bytes starting at the supplied address. -/
def bytes (m : Memory) (a : Word) (n : Nat) : List UInt8 :=
  List.ofFn fun i : Fin n => UInt8.ofBitVec (m (a + word i.val))

/-- The argument list is precisely the represented sequence. -/
theorem reads (length : xs.length = n)
    (input : ∀ i (hi : i < xs.length), m (a + word i) = xs[i].toBitVec) :
    bytes m a n = xs := by
  apply List.ext_getElem
  · simp only [bytes, List.length_ofFn, length]
  intro i _ hi
  simp only [bytes, List.getElem_ofFn, input i hi]

/-- The signed low word has the sign of the lexicographic unsigned
byte comparison. Neither the magnitude nor the upper bits are fixed. -/
def Result (xs ys : List UInt8) (ret : Word) : Prop :=
  compare (ret.truncate 32).toInt 0 = compare xs ys

/-- Removing any common prefix leaves the result condition unchanged. -/
theorem Result.prefix (pre : List UInt8) :
    Result (pre ++ xs) (pre ++ ys) ret ↔ Result xs ys ret := by
  induction pre with
  | nil => rfl
  | cons x pre ih =>
    rw [List.cons_append, List.cons_append, Result, List.compare_cons_cons,
      Std.compare_eq_iff_eq.mpr rfl]
    exact ih

/-- At the first distinct byte the comparison uses unsigned byte
values and places no condition on either suffix. -/
theorem Result.first {x y : UInt8} (ne : x ≠ y) :
    Result (x :: xs) (y :: ys) ret ↔
      compare (ret.truncate 32).toInt 0 = compare x.toNat y.toNat := by
  rw [Result, List.compare_cons_cons]
  have ord : compare x y = compare x.toNat y.toNat := by
    change compareOfLessAndEq x y = _
    rw [Nat.compare_eq_ite_lt, compareOfLessAndEq, ite_eq_right ne]
    have different := mt UInt8.toNat_inj.mp ne
    simp only [UInt8.lt_iff_toNat_lt]
    split
    · rfl
    rename_i ge
    exact (ite_eq_left (by omega : y.toNat < x.toNat)).symm
  rw [← ord]
  have diff := mt Std.compare_eq_iff_eq.mp ne
  cases h : compare x y with
  | eq => exact (diff h).elim
  | lt | gt => rfl

/-- The low word is zero exactly when the two byte lists agree. -/
theorem Result.zero (h : Result xs ys ret) : ret.truncate 32 = 0 ↔ xs = ys := by
  rw [← Std.compare_eq_iff_eq (a := xs) (b := ys), ← h, compare_eq_iff_eq]
  exact (BitVec.toInt_inj (x := ret.truncate 32) (y := 0)).symm

/-- The compared bytes are taken from the reached call's memory. -/
def Response (m : Memory) (a b : Word) (n : Nat) (ret : Word) : Prop :=
  Result (bytes m a n) (bytes m b n) ret

/-- Every input admits a sign-extended result, even for overlapping
or empty ranges. Each branch exhibits one representative sign. -/
theorem Response.canonical (m : Memory) (a b : Word) (n : Nat) :
    ∃ ret, Response m a b n ret ∧ (ret.truncate 32).signExtend 64 = ret := by
  unfold Response Result
  cases compare (bytes m a n) (bytes m b n) with
  | lt => exact ⟨-1, by decide⟩
  | eq => exact ⟨0, by decide⟩
  | gt => exact ⟨1, by decide⟩

/-- The comparison admits at least one result on every input. -/
theorem Response.possible (m : Memory) (a b : Word) (n : Nat) :
    ∃ ret, Response m a b n ret := by
  obtain ⟨ret, ok, _⟩ := canonical m a b n
  exact ⟨ret, ok⟩

/-- Testing the actual low word for zero compares the two
represented sequences for equality. -/
theorem Response.zero (h : Response m a b n ret) (lx : xs.length = n) (ly : ys.length = n)
    (left : ∀ i (hi : i < xs.length), m (a + word i) = xs[i].toBitVec)
    (right : ∀ i (hi : i < ys.length), m (b + word i) = ys[i].toBitVec) :
    ret.truncate 32 = 0 ↔ xs = ys := by
  rw [Response, reads lx left, reads ly right] at h
  exact h.zero

end BtcLean.Impl.ISA.Core.Memcmp
