import BtcLean.Impl.ISA.LoopLaterRule
import BtcLean.Impl.ISA.Spend.TaprootRules

/-!
  # The kinds of Taproot spends

  A Taproot spend uses the key path or the script path, and the witness decides
  which one. The proofs for the machine code treat each path on its own.

  Checked claims:
  * A script with a version-one program of 32 bytes is OP_1 and the push of the
    program.
  * Without an annex, a witness is empty, or it has one item for the key path, or
    it has a control block and a script for the script path.
  * Script refuses a Taproot spend with an empty witness.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.ISA.Spend (versionOneScript)
open BtcLean.Script
open BtcLean.Script.Taproot (annex? stripAnnex)

variable {pk key : List UInt8} {witness : List (List UInt8)} {flags : Script.Flags}
  {ctx : SpendContext}

/-- The only script with this program. -/
theorem versionOne_shape (found : witnessProgram? pk = some (1, key)) (size : key.length = 32) :
    pk = versionOneScript key := by
  match pk with
  | [] | [_] => cases found
  | op :: len :: tail =>
    simp only [witnessProgram?] at found
    split at found
    · rename_i valid
      obtain ⟨low, high, which, eq⟩ := valid
      simp only [List.length_cons] at low high eq
      simp only [Option.some.injEq, Prod.mk.injEq] at found
      obtain ⟨one, rfl⟩ := found
      have first : op = 0x51 := by
        rcases which with rfl | range
        · simp at one
        rw [← UInt8.toNat_inj]
        change op.toNat = 81
        split at one <;> omega
      have second : len = UInt8.ofNat tail.length := by
        rw [← UInt8.toNat_inj, UInt8.toNat_ofNat_of_lt' (by unfold UInt8.size; omega)]
        omega
      rw [first, second, versionOneScript, pushEncoding_of_length_le (by omega)]
    · cases found

/-- The two opcodes of a script with a witness program of any version. -/
theorem version_shape {program : List UInt8} {n : Nat}
    (found : witnessProgram? pk = some (n, program)) :
    ∃ op, pk = op :: UInt8.ofNat program.length :: program ∧ 2 ≤ program.length ∧
      program.length ≤ 40 := by
  by_cases zero : n = 0
  · subst zero
    exact ⟨_, program_shape found⟩
  · obtain ⟨shape, -, size⟩ := later_shape found zero
    exact ⟨_, shape, size⟩

/-- The path of a witness. -/
theorem taproot_paths (witness : List (List UInt8)) :
    witness = [] ∨ (∃ sig, stripAnnex witness = [sig]) ∨
      ∃ control script inputs, (stripAnnex witness).reverse = control :: script :: inputs := by
  rcases rest : (stripAnnex witness).reverse with _ | ⟨one, _ | ⟨two, inputs⟩⟩
  · refine .inl ?_
    rw [List.reverse_eq_nil_iff] at rest
    unfold stripAnnex at rest
    split at rest
    · rename_i annex
      have short := congrArg List.length rest
      rw [List.length_dropLast, List.length_nil] at short
      by_contra some'
      have : annex? witness = none :=
        Taproot.annex?_eq_none_of_length_lt_two (by omega)
      rw [this] at annex
      cases annex
    · exact rest
  · exact .inr (.inl ⟨one, by simpa using congrArg List.reverse rest⟩)
  · exact .inr (.inr ⟨one, two, inputs, rfl⟩)

/-- A witness without items fails. -/
theorem taproot_empty : verifyTaproot flags ctx [] key = .ok () ↔ False := by
  simp [verifyTaproot, stripAnnex, annex?]

/-- The annex is an item of the witness. -/
theorem annex_mem {x : List UInt8} (found : annex? witness = some x) : x ∈ witness :=
  List.mem_of_getLast? ((Taproot.annex?_eq_some_iff _ _).mp found).2.1

/-- So is every other item that the rule reads. -/
theorem stripped_mem {x : List UInt8} (mem : x ∈ stripAnnex witness) : x ∈ witness := by
  unfold stripAnnex at mem
  split at mem
  · exact List.dropLast_subset _ mem
  · exact mem

end BtcLean.Impl.ISA.Loop
