import BtcLean.Impl.ISA.Changes
import BtcLean.Impl.ISA.Initial
import BtcLean.Impl.ISA.SegwitFields

/-!
  # A list of stores to one frame

  A routine often stores several words to its frame before the next call. The
  list of these stores describes the memory after them. The offsets are
  literals, so the kernel computes which stores overlap, whatever the stored
  values are.

  Checked claims:
  * The stores change only the listed ranges.
  * The last store to a word decides its value if no later store overlaps it.
  * A word that every store avoids keeps its value.
-/

namespace BtcLean.Impl.ISA.Segwit

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The memory after these stores. The head of the list is the first one. -/
def puts (m : Memory) (sp : Word) : Fields → Memory
  | [] => m
  | q :: l => puts (storeLE q.2.1 m (sp + word q.1) q.2.2) sp l

/-- Every range lies in one of the parts. -/
def covers (parts : List (Nat × Nat)) (l : Fields) : Bool :=
  l.all fun q => parts.any fun r => Nat.ble r.1 q.1 && Nat.ble (q.1 + q.2.1) (r.1 + r.2)

/-- The range `[off, off + n)` and the range of a store do not overlap, and
both end below 2^32. -/
def misses (off n : Nat) (q : Nat × Nat × Word) : Bool :=
  (Nat.ble (q.1 + q.2.1) off || Nat.ble (off + n) q.1) && Nat.ble (q.1 + q.2.1) (2 ^ 32) &&
    Nat.ble (off + n) (2 ^ 32)

/-- The value of the word at an offset after the stores, given its value before
them. There is no answer if the last store that touches the word stores only a
part of it. -/
def look (off : Nat) : Fields → Option Word → Option Word
  | [], known => known
  | q :: l, known =>
    look off l (bif Nat.beq q.1 off && Nat.beq q.2.1 8 then some q.2.2 else
      bif misses off 8 q then known else none)

variable {m : Memory} {sp : Word} {l : Fields} {parts : List (Nat × Nat)}

/-- Two ranges at literal offsets from one base. -/
theorem gap_disjoint {b k n c : Nat} (gap : b + k ≤ c ∨ c + n ≤ b) (one : b + k ≤ 2 ^ 32)
    (two : c + n ≤ 2 ^ 32) : DisjointRead (sp + word b) k (sp + word c) n := by
  intro i hi
  have bound := sp.isLt
  rw [word, word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- The stores change only these parts. -/
theorem puts_changes (cover : covers parts l = true) :
    Changes (parts.map fun r => (sp + word r.1, r.2)) m (puts m sp l) := by
  induction l generalizing m with
  | nil => exact .refl
  | cons q l ih =>
    simp only [covers, List.all_cons, Bool.and_eq_true, List.any_eq_true, Nat.ble_eq] at cover
    obtain ⟨⟨r, mem, low, high⟩, rest⟩ := cover
    refine (Changes.store (base := sp + word r.1) (size := r.2) (off := q.1 - r.1)
      (List.mem_map.mpr ⟨r, mem, rfl⟩) (by omega) ?_ m q.2.2).trans (ih rest)
    rw [BitVec.add_assoc, word, word, ← BitVec.ofNat_add, Nat.add_sub_cancel' low]

/-- Changes in a part of a range are changes in the range. -/
theorem changes_inner {heap : Memory} {o : Word} {k n size : Nat}
    (writes : Changes [(o + word k, n)] m heap) (fits : k + n ≤ size) :
    Changes [(o, size)] m heap := by
  intro x off
  refine writes x fun r mem => ?_
  obtain rfl := List.mem_singleton.mp mem
  have far := off _ (.head _)
  have one := x.isLt
  have two := o.isLt
  dsimp only at far ⊢
  rw [BitVec.toNat_sub] at far ⊢
  rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The value of a word after the stores. -/
theorem puts_look {off : Nat} {known : Option Word} {v : Word}
    (before : ∀ u, known = some u → readLE m (sp + word off) 8 = u)
    (found : look off l known = some v) : readLE (puts m sp l) (sp + word off) 8 = v := by
  induction l generalizing m known with
  | nil => exact before v found
  | cons q l ih =>
    refine ih (fun u eq => ?_) found
    cases same : Nat.beq q.1 off && Nat.beq q.2.1 8 with
    | true =>
      rw [same, Bool.cond_true] at eq
      rw [Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at same
      rw [← Option.some.inj eq, ← same.1, same.2]
      exact Scan.read_eight _ _ _
    | false =>
      rw [same, Bool.cond_false] at eq
      cases gap : misses off 8 q with
      | false => rw [gap] at eq; cases eq
      | true =>
        rw [gap, Bool.cond_true] at eq
        simp only [misses, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at gap
        exact ((gap_disjoint gap.1.1 gap.1.2 gap.2).read_store _ _).trans (before u eq)

/-- A word that was stored last. -/
theorem puts_new {off : Nat} {v : Word} (found : look off l none = some v) :
    readLE (puts m sp l) (sp + word off) 8 = v :=
  puts_look (fun _ no => by cases no) found

/-- A range that every store avoids. -/
theorem puts_old {off n : Nat} (apart : l.all (misses off n) = true) :
    readLE (puts m sp l) (sp + word off) n = readLE m (sp + word off) n := by
  induction l generalizing m with
  | nil => rfl
  | cons q l ih =>
    simp only [List.all_cons, Bool.and_eq_true] at apart
    obtain ⟨gap, rest⟩ := apart
    simp only [misses, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at gap
    exact (ih rest).trans ((gap_disjoint gap.1.1 gap.1.2 gap.2).read_store _ _)

end BtcLean.Impl.ISA.Segwit
