import BtcLean.Impl.ISA.RV64.WitnessDecision

/-!
  # The represented witness program range

  The independent parser identifies a version and program. Both
  describe bytes of the original script.

  Checked claims:
  * A match has two header bytes and two through forty program bytes.
  * The version lies between zero and sixteen.
-/

namespace BtcLean.Impl.ISA.RV64.Verify.Witness

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {base sp guard data stop : Word} {r regs : Nat → Word} {m heap : Memory}
  {p : Permissions} {bytes : List UInt8}

/-- A parsed program is exactly the script after its first two bytes.
Its length is between two and forty and its version is at most sixteen. -/
theorem range {k : Nat} {program : List UInt8}
    (matchOk : BtcLean.Script.witnessProgram? bytes = some (k, program)) :
    bytes.length = program.length + 2 ∧ bytes.drop 2 = program ∧
      2 ≤ program.length ∧ program.length ≤ 40 ∧ k ≤ 16 := by
  match bytes with
  | [] | [_] => contradiction
  | op :: size :: rest =>
    simp only [BtcLean.Script.witnessProgram?] at matchOk
    split at matchOk
    · next h =>
      obtain ⟨lo, hi, valid, _⟩ := h
      simp only [Option.some.injEq, Prod.mk.injEq] at matchOk
      obtain ⟨rfl, rfl⟩ := matchOk
      simp only [List.length_cons] at lo hi
      refine ⟨rfl, rfl, by omega, by omega, ?_⟩
      split
      · decide
      · next nz => have := valid.resolve_left nz; omega
    · contradiction

end BtcLean.Impl.ISA.RV64.Verify.Witness
