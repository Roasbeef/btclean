import BtcLean.Impl.ISA.Spend.WitnessItems
import BtcLean.Script.Spend.CheckContext

/-!
  # What the verdict of a P2WSH program tells about its script

  The proofs about Core need to know that the reference does not stop at a
  number that is too long in the witness script. This follows from the
  verdict of the program.

  Checked claims:
  * If the verdict is not the error for a number that is too long, the
    reference run of the script does not stop at such a number.
  * A witness program of version 0 is OP_0 and a push of 2 to 40 bytes.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script

variable {flags : Script.Flags} {sc : SpendChecker} {program code : List UInt8}
  {witness init : List (List UInt8)} {wrapped : Bool}

/-- The verdict in terms of the last item, the script. -/
theorem program_split (size : program.length = 32) (items : witness = init ++ [code]) :
    verifyWitnessProgramBy flags sc witness 0 program wrapped =
      if Sha256.sha256 code = program then itemsRule init.reverse
        (Script.eval flags .witnessV0 (sc.signatureChecker none none) 0 code init.reverse)
      else .error .witnessProgramMismatch := by
  rw [scriptRule_eq size, items, List.reverse_append, List.reverse_singleton, List.singleton_append,
    scriptRule, witnessResult]

/-- The reference run of the script does not stop at a number that is too
long, if the verdict is not this error. -/
theorem program_numbers (size : program.length = 32) (items : witness = init ++ [code])
    (same : Sha256.sha256 code = program) (fit : ItemsFit init)
    (numbers : verifyWitnessProgramBy flags sc witness 0 program wrapped ≠
      .error (.script .invalidNumber)) :
    Script.eval flags .witnessV0 (sc.signatureChecker none none) 0 code init.reverse ≠
      .error .invalidNumber := by
  intro bad
  refine numbers ?_
  rw [program_split size items, ite_eq_left same, itemsRule, bad, ite_eq_right]
  · rfl
  · intro long
    obtain ⟨item, mem, gt⟩ := List.any_eq_true.mp long
    exact absurd (fit item (List.mem_reverse.mp mem)) (by simpa using gt)

/-- The form of a witness program of version 0. -/
theorem witnessProgram_zero (some : witnessProgram? code = some (0, program)) :
    code = versionZeroScript program ∧ 2 ≤ program.length ∧ program.length ≤ 40 := by
  unfold witnessProgram? at some
  split at some
  case h_2 => cases some
  case h_1 op size rest =>
  split_ifs at some with good zero
  · obtain ⟨large, small, -, count⟩ := good
    obtain rfl : rest = program := (Prod.mk.inj (Option.some.inj some)).2
    subst zero
    simp only [List.length_cons] at large small count
    refine ⟨?_, by omega, by omega⟩
    rw [versionZeroScript, pushEncoding_of_length_le (by omega)]
    congr 2
    apply UInt8.toNat_inj.mp
    rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    omega
  · obtain ⟨-, -, kind, -⟩ := good
    have range := kind.resolve_left zero
    have value := (Prod.mk.inj (Option.some.inj some)).1
    omega

end BtcLean.Impl.ISA.Spend
