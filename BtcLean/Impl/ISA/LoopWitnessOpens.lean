import BtcLean.Impl.ISA.LoopWitnessItems
import BtcLean.Impl.ISA.LoopWitnessRule

/-!
  # Which script a version-zero program starts

  The items of the witness are listed with the last one first, as the rows of a
  stack.

  Checked claims:
  * `starts_key`, `starts_hash`: the script and its stack for both kinds of program.
  * `starts_empty`, `starts_other`: these programs start no script.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.ISA.Multisig (Item)

/-- The witness of these items in the order of the transaction. -/
def sent (items : List Item) : List (List UInt8) := (items.map Item.bytes).reverse

variable {program script : List UInt8} {items rest : List Item} {x : Item}
  {stack : List (List UInt8)}

/-- A program of 20 bytes and two items. -/
theorem starts_key (size : program.length = 20) :
    Starts program (sent items) script stack ↔ items.length = 2 ∧
      script = Script.payToPubKeyHashScript program ∧ stack = items.map Item.bytes ∧
        ∀ x ∈ items, x.bytes.length ≤ 520 := by
  have long := Spend.keyHashLength size
  have back : (sent items).reverse = items.map Item.bytes := List.reverse_reverse _
  have count : (sent items).length = items.length := by simp [sent]
  unfold Starts opens
  rw [ite_eq_right (by omega), ite_eq_left size, count, back]
  constructor
  · rintro ⟨eq, -, -, all⟩
    split at eq
    · rename_i two
      simp only [Option.some.injEq, Prod.mk.injEq] at eq
      obtain ⟨rfl, rfl⟩ := eq
      exact ⟨two, rfl, rfl, fun x mem => all _ (List.mem_map_of_mem mem)⟩
    · cases eq
  · rintro ⟨two, rfl, rfl, all⟩
    refine ⟨by rw [ite_eq_left two]; rfl, by rw [long]; decide, Spend.keyHashParses size, ?_⟩
    intro y mem
    obtain ⟨x, one, rfl⟩ := List.mem_map.mp mem
    exact all x one

/-- A program of 32 bytes starts nothing without a witness. -/
theorem starts_empty (size : program.length = 32) :
    ¬Starts program (sent []) script stack := by
  rintro ⟨eq, -⟩
  unfold opens at eq
  rw [ite_eq_left size, show sent [] = [] from rfl] at eq
  cases eq

/-- A program of 32 bytes and a last item. -/
theorem starts_hash (size : program.length = 32) :
    Starts program (sent (x :: rest)) script stack ↔ Sha256.sha256 x.bytes = program ∧
      x.bytes.length ≤ 10000 ∧ Spend.Parses x.bytes ∧ script = x.bytes ∧
        stack = rest.map Item.bytes ∧ ∀ x ∈ rest, x.bytes.length ≤ 520 := by
  have whole : sent (x :: rest) = (rest.map Item.bytes).reverse ++ [x.bytes] := by
    rw [sent, List.map_cons, List.reverse_cons]
  unfold Starts opens
  rw [ite_eq_left size, whole, List.getLast?_concat, List.dropLast_concat, List.reverse_reverse]
  dsimp only
  constructor
  · rintro ⟨eq, short, parses, all⟩
    split at eq
    · rename_i hash
      simp only [Option.some.injEq, Prod.mk.injEq] at eq
      obtain ⟨rfl, rfl⟩ := eq
      exact ⟨hash, short, parses, rfl, rfl, fun x mem => all _ (List.mem_map_of_mem mem)⟩
    · cases eq
  · rintro ⟨hash, short, parses, rfl, rfl, all⟩
    refine ⟨by rw [ite_eq_left hash], short, parses, fun y mem => ?_⟩
    obtain ⟨x, one, rfl⟩ := List.mem_map.mp mem
    exact all x one

/-- A program of another length starts nothing. -/
theorem starts_other (one : program.length ≠ 20) (two : program.length ≠ 32) :
    ¬Starts program (sent items) script stack := by
  rintro ⟨eq, -⟩
  unfold opens at eq
  rw [ite_eq_right two, ite_eq_right one] at eq
  cases eq

end BtcLean.Impl.ISA.Loop
