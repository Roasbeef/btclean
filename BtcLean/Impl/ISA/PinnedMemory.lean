import BtcLean.Impl.Btcd.RiscV.Text
import Mathlib.Tactic.IntervalCases

/-!
  # A memory that holds given ranges of bytes

  Several proofs assume that parts of a binary are in memory. To show that
  such assumptions can hold together, we build one memory that has the bytes
  of each part at its address.

  Checked claims:
  * If no two ranges overlap, the memory holds every range.
  * Outside all ranges the memory is the given other memory.
  * A memory with a list of words in little-endian order gives them back.
-/

namespace BtcLean.Impl.ISA.Pinned

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)

/-- An address lies in a range. -/
def within (x : Word) (t : Word × Array (BitVec 8)) : Bool :=
  decide (t.1.toNat ≤ x.toNat ∧ x.toNat < t.1.toNat + t.2.size)

/-- The memory with the bytes of the ranges. All other bytes come from
another memory. -/
def lookup (l : List (Word × Array (BitVec 8))) (other : Memory) : Memory := fun x =>
  match l.find? (within x) with
  | some t => t.2[x.toNat - t.1.toNat]?.getD 0
  | none => other x

/-- The addresses and sizes of the ranges. -/
def sizes (l : List (Word × Array (BitVec 8))) : List (Nat × Nat) :=
  l.map fun t => (t.1.toNat, t.2.size)

/-- No two ranges overlap. -/
def Separate (l : List (Nat × Nat)) : Prop :=
  l.Pairwise fun a b => a.1 + a.2 ≤ b.1 ∨ b.1 + b.2 ≤ a.1

/-- One can compute whether ranges overlap. -/
instance (l : List (Nat × Nat)) : Decidable (Separate l) :=
  inferInstanceAs (Decidable (l.Pairwise _))

variable {l k : List (Word × Array (BitVec 8))} {t : Word × Array (BitVec 8)} {other : Memory}
  {x : Word}

private theorem find_eq : ∀ {l : List (Word × Array (BitVec 8))}, Separate (sizes l) → t ∈ l →
    within x t = true → l.find? (within x) = some t
  | [], _, mem, _ => absurd mem List.not_mem_nil
  | u :: l, pairs, mem, at_ => by
    rw [Separate, sizes, List.map_cons, List.pairwise_cons] at pairs
    rcases List.mem_cons.mp mem with rfl | rest
    · rw [List.find?_cons, at_]
    have other := pairs.1 _ (List.mem_map_of_mem rest)
    have miss : within x u = false := by
      refine decide_eq_false fun here => ?_
      have here' := of_decide_eq_true at_
      omega
    rw [List.find?_cons, miss]
    exact find_eq pairs.2 rest at_

/-- An address of a range that does not wrap. -/
theorem place {base : Word} {n i : Nat} (fits : base.toNat + n ≤ 2 ^ 64) (hi : i < n) :
    (base + BitVec.ofNat 64 i).toNat = base.toNat + i := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- Each address of a range lies in it. -/
theorem inside (fits : t.1.toNat + t.2.size ≤ 2 ^ 64) {i : Nat} (hi : i < t.2.size) :
    within (t.1 + BitVec.ofNat 64 i) t = true := by
  refine decide_eq_true ?_
  rw [place fits hi]
  omega

/-- The memory holds each range. -/
theorem mapped (pairs : Separate (sizes l)) (mem : t ∈ l)
    (fits : t.1.toNat + t.2.size ≤ 2 ^ 64) : Mapped t.1 t.2 (lookup l other) := by
  intro i hi
  rw [lookup, find_eq pairs mem (inside fits hi)]
  dsimp only
  rw [place fits hi, Nat.add_sub_cancel_left, Array.getElem?_eq_getElem hi, Option.getD_some,
    getElem!_pos t.2 i hi]

/-- Outside all ranges nothing changes. -/
theorem lookup_other (out : l.any (within x) = false) : lookup l other x = other x := by
  rw [lookup, List.find?_eq_none.mpr]
  simpa using out

/-- Ranges can be added one list after the other. -/
theorem lookup_append : lookup (l ++ k) other = lookup l (lookup k other) := by
  funext x
  simp only [lookup, List.find?_append]
  cases l.find? (within x) <;> rfl

/-- Words in little-endian order. -/
def words (l : List Word) : Array (BitVec 8) :=
  (l.flatMap fun w : Word => List.ofFn fun i : Fin 8 => (w >>> (8 * i.val)).truncate 8).toArray

/-- Each word takes eight bytes. -/
theorem words_size {l : List Word} : (words l).size = 8 * l.length := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    simp only [words, List.size_toArray, List.flatMap_cons, List.length_append,
      List.length_ofFn, List.length_cons] at ih ⊢
    omega

private theorem words_get {l : List Word} {i j : Nat} (hi : i < l.length) (hj : j < 8) :
    (words l)[8 * i + j]! = (l[i] >>> (8 * j)).truncate 8 := by
  rw [getElem!_pos _ _ (by rw [words_size]; omega)]
  induction l generalizing i with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons w l ih =>
    simp only [words, List.getElem_toArray, List.flatMap_cons] at ih ⊢
    cases i with
    | zero =>
      rw [List.getElem_append_left (by simpa using hj)]
      simp only [List.getElem_ofFn, Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
    | succ i =>
      rw [List.getElem_append_right (by simp; omega)]
      have := ih (i := i) (by simpa using hi)
      simp only [List.length_ofFn, List.getElem_cons_succ]
      rw [← this]
      congr 1
      omega

private theorem read_word (m : Memory) (a v : Word)
    (h : ∀ j : Nat, j < 8 → m (a + BitVec.ofNat 64 j) = (v >>> (8 * j)).truncate 8) :
    readLE m a 8 = v := by
  simp only [readLE, Nat.reduceMul, h 0 (by decide), h 1 (by decide), h 2 (by decide),
    h 3 (by decide), h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide)]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  interval_cases i <;> simp

/-- A memory with the words gives them back. -/
theorem read_words {a : Word} {l : List Word} {m : Memory} (held : Mapped a (words l) m)
    {i : Nat} (hi : i < l.length) : readLE m (a + BitVec.ofNat 64 (8 * i)) 8 = l[i] := by
  refine read_word _ _ _ fun j hj => ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← words_get hi hj]
  exact held _ (by rw [words_size]; omega)

end BtcLean.Impl.ISA.Pinned
