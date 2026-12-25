import BtcLean.Impl.ISA.Core.StackRow
import BtcLean.Script.Spend.WitnessProgram

/-!
  # The items of a Taproot script path

  A witness is a list of rows in memory. If its last item starts with 0x50,
  that item is the annex. The last two items before it are the script and the
  control block.

  Checked claims:
  * The test on the last row tells whether the witness has an annex, and the
    other rows are a prefix of the list.
  * The items besides the annex end with the script and the control block.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Impl.ISA.Core
open BtcLean.Script.Taproot (annex? annex?_eq_some_iff stripAnnex)

variable {rows : List StackRow} {row last other : StackRow} {j n : Nat}

/-- The items besides the annex and the last two of them. -/
theorem lastTwo (scriptAt : rows[n]? = some row) (controlAt : rows[n + 1]? = some last) :
    (rows.take (n + 2)).map StackRow.bytes =
      (rows.take n).map StackRow.bytes ++ [row.bytes, last.bytes] := by
  rw [List.take_add_one, List.take_add_one, scriptAt, controlAt]
  simp

/-- The first byte of the last item decides whether the witness has an annex.
At least two of the other items remain. -/
theorem annexRows (two : 2 ≤ (stripAnnex (rows.map StackRow.bytes)).length)
    (count : rows.length = j + 2) (at_ : rows[j + 1]? = some other) :
    ∃ n, (if other.bytes.head? = some 0x50 then j + 1 else j + 2) = n + 2 ∧
      stripAnnex (rows.map StackRow.bytes) = (rows.take (n + 2)).map StackRow.bytes ∧
      annex? (rows.map StackRow.bytes) =
        (if other.bytes.head? = some 0x50 then some other.bytes else none) := by
  have final : (rows.map StackRow.bytes).getLast? = some other.bytes := by
    rw [List.getLast?_map, List.getLast?_eq_getElem?, count, show j + 2 - 1 = j + 1 by omega, at_]
    rfl
  by_cases is : other.bytes.head? = some 0x50
  · have has : annex? (rows.map StackRow.bytes) = some other.bytes :=
      (annex?_eq_some_iff _ _).mpr ⟨by simp [count], final, is⟩
    have strip := Script.Taproot.stripAnnex_of_annex?_eq_some has
    rw [strip, List.length_dropLast, List.length_map, count] at two
    refine ⟨j - 1, by rw [ite_eq_left is]; omega, ?_, by rw [has, ite_eq_left is]⟩
    rw [strip, List.dropLast_eq_take, List.length_map, count, List.map_take]
    congr 1
    omega
  · have has : annex? (rows.map StackRow.bytes) = none := by
      by_contra some
      obtain ⟨a, eq⟩ := Option.ne_none_iff_exists'.mp some
      obtain ⟨-, same, first⟩ := (annex?_eq_some_iff _ _).mp eq
      rw [final] at same
      exact is (Option.some.inj same ▸ first)
    refine ⟨j, by rw [ite_eq_right is], ?_, by rw [has, ite_eq_right is]⟩
    rw [Script.Taproot.stripAnnex_of_annex?_eq_none has, ← count, List.take_length]

end BtcLean.Impl.ISA.Spend
