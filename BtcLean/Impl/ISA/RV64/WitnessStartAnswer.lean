import BtcLean.Impl.ISA.LoopWitnessRule
import BtcLean.Impl.ISA.RV64.WitnessStartStarted

/-!
  # The answer of verifyWitnessProgram on RV64

  Checked claims:
  * `Ask.starts_key`, `Ask.starts_hash`: the first script and its stack for both kinds
    of program.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessStart

open BtcLean.Impl.Btcd.RiscV (State Word)
open BtcLean.Impl.ISA.Loop (Starts opens)
open BtcLean.Impl.ISA.Multisig (Item)

/-- The program starts this script on this stack. -/
abbrev Ask.Opens (A : Ask) (script : List UInt8) (stack : List (List UInt8)) : Prop :=
  Starts A.program A.witness script stack

/-- The answer after a return. Either the function returned an error, and the program
starts no script. Or it returned nil, and the script and its stack are in place. Then the stack
is within the limit. -/
def Answer (A : Ask) (cost : Nat) (t : State) : Prop :=
  (t.regs 10 ≠ 0 ∧ Leaving A.G A.f A.rs cost A.link t ∧ ∀ script stack, ¬A.Opens script stack) ∨
    ∃ K script arr capacity text size rest, rest.length ≤ 1000 ∧
      A.Opens script (rest.map Item.bytes) ∧ Started A K cost script arr capacity text size rest t

variable {A : Ask} {x : Item} {rest : List Item} {script : List UInt8}
  {stack : List (List UInt8)}

/-- A program of 20 bytes and two items. -/
theorem Ask.starts_key (size : A.program.length = 20) :
    A.Opens script stack ↔ A.items.length = 2 ∧ script = Script.payToPubKeyHashScript A.program ∧
      stack = A.items.map Item.bytes ∧ ∀ x ∈ A.items, x.bytes.length ≤ 520 := by
  have long := Spend.keyHashLength size
  have back : A.witness.reverse = A.items.map Item.bytes := List.reverse_reverse _
  have count : A.witness.length = A.items.length := by simp [Ask.witness]
  unfold Ask.Opens Starts opens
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
theorem Ask.starts_empty (size : A.program.length = 32) (none : A.items = []) :
    ¬A.Opens script stack := by
  rintro ⟨eq, -⟩
  unfold opens at eq
  rw [ite_eq_left size, show A.witness = [] by rw [Ask.witness, none]; rfl] at eq
  cases eq

/-- A program of 32 bytes and a last item. -/
theorem Ask.starts_hash (size : A.program.length = 32) (items : A.items = x :: rest) :
    A.Opens script stack ↔ Sha256.sha256 x.bytes = A.program ∧ x.bytes.length ≤ 10000 ∧
      Spend.Parses x.bytes ∧ script = x.bytes ∧ stack = rest.map Item.bytes ∧
        ∀ x ∈ rest, x.bytes.length ≤ 520 := by
  have whole : A.witness = (rest.map Item.bytes).reverse ++ [x.bytes] := by
    rw [Ask.witness, items, List.map_cons, List.reverse_cons]
  unfold Ask.Opens Starts opens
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
theorem Ask.starts_other (one : A.program.length ≠ 20) (two : A.program.length ≠ 32) :
    ¬A.Opens script stack := by
  rintro ⟨eq, -⟩
  unfold opens at eq
  rw [ite_eq_right two, ite_eq_right one] at eq
  cases eq

end BtcLean.Impl.ISA.RV64.WitnessStart
