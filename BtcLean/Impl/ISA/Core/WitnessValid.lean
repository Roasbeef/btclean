import BtcLean.Impl.ISA.Core.WitnessLimits
import BtcLean.Impl.ISA.Spend.WitnessCount

/-!
  # A valid witness has room in the concrete memory

  The concrete memory has a limit on the number and the size of the witness
  items. The rules for version 0 programs are stricter.

  Checked claims:
  * `witness_fits`: the witness of every valid P2WPKH and P2WSH spend meets the
    limits of the concrete memory.
-/

namespace BtcLean.Impl.ISA.Core.WitnessLoader

open BtcLean.Script

variable {flags : Script.Flags} {ctx : SpendContext} {program : List UInt8} {wrapped : Bool}
  {version : SigVersion} {checker : SignatureChecker} {weight : Int} {script : List UInt8}
  {stack : List (List UInt8)}

/-- A witness script before Tapscript runs only if it has at most 10,000 bytes
and no element has more than 520 bytes. -/
private theorem script_fits (old : version = .witnessV0)
    (fine : executeWitnessScript flags version checker weight script stack = .ok ()) :
    script.length ≤ 10000 ∧ ∀ item ∈ stack, item.length ≤ 520 := by
  subst old
  unfold executeWitnessScript at fine
  simp only [reduceCtorEq, false_and, ↓reduceIte] at fine
  split at fine
  · cases fine
  rename_i small
  refine ⟨?_, fun item mem => ?_⟩
  · by_contra long
    unfold eval evalState at fine
    rw [ite_eq_left (by simpa [SigVersion.isPreTapscript] using long)] at fine
    cases fine
  · by_contra long
    exact small (List.any_eq_true.mpr ⟨item, mem, by simpa using long⟩)

private theorem flat_le {items : List (List UInt8)} (small : ∀ item ∈ items, item.length ≤ 520) :
    items.flatten.length ≤ 520 * items.length := by
  induction items with
  | nil => exact le_rfl
  | cons item items ih =>
    have first := small item List.mem_cons_self
    have rest := ih fun x mem => small x (List.mem_cons_of_mem _ mem)
    rw [List.flatten_cons, List.length_append, List.length_cons]
    omega

/-- The witness of a valid spend of a version 0 program meets the limits. -/
theorem witness_fits {witness : List (List UInt8)}
    (fine : verifyWitnessProgram flags ctx witness 0 program wrapped = .ok ()) :
    WitnessLimits witness := by
  by_cases size : program.length = 32
  · have count := Spend.witness_count size fine
    rw [verifyWitnessProgram, ite_eq_left rfl, ite_eq_left size] at fine
    split at fine
    · cases fine
    rename_i script last
    split at fine
    swap
    · cases fine
    obtain ⟨short, small⟩ := script_fits rfl fine
    obtain ⟨front, rfl⟩ := List.getLast?_eq_some_iff.mp last
    rw [List.dropLast_concat] at small
    have small (item) (mem : item ∈ front) := small item (List.mem_reverse.mpr mem)
    rw [List.length_append, List.length_singleton] at count
    have flat := flat_le small
    refine ⟨by simpa using count.trans (by omega), ?_, fun item mem => ?_⟩
    · rw [List.flatten_append, List.flatten_singleton, List.length_append]
      omega
    · rcases List.mem_append.mp mem with mem | mem
      · exact (small item mem).trans (by omega)
      · exact List.mem_singleton.mp mem ▸ short.trans (by omega)
  · rw [verifyWitnessProgram, ite_eq_left rfl, ite_eq_right size] at fine
    split at fine
    swap
    · cases fine
    split at fine
    swap
    · cases fine
    rename_i two
    have small := (script_fits rfl fine).2
    have small (item) (mem : item ∈ witness) := small item (List.mem_reverse.mpr mem)
    have flat := flat_le small
    exact ⟨by omega, by omega, fun item mem => (small item mem).trans (by omega)⟩

end BtcLean.Impl.ISA.Core.WitnessLoader
