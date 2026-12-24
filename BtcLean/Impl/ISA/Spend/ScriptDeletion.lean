import BtcLean.Impl.ISA.Scan
import BtcLean.Script.Interpreter.FindAndDelete

/-!
  # One pass of FindAndDelete, without a machine

  Each compiled scan copies one opcode at a time and reads the next one.
  These facts relate one such pass to the reference definition. They name
  no register or address, so every binary proof can use them.

  Checked claims:
  * A suffix that does not parse is copied unchanged.
  * A parsed token is copied whole and the deletion continues after it.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script (Token findAndDeleteFrom dropRepeatedPrefix)

variable {pattern : List UInt8}

/-- The bytes at position idx of the script code. -/
def codeSlice (code : List UInt8) (idx n : Nat) : List UInt8 := (code.drop idx).take n

theorem codeSlice_length (fit : idx + n ≤ code.length) : (codeSlice code idx n).length = n := by
  rw [codeSlice, List.length_take, List.length_drop]
  omega

/-- The deletion copies a suffix that does not parse. -/
theorem deleteFrom_none {bytes tail : List UInt8}
    (skip : dropRepeatedPrefix pattern bytes = tail) (parse : Scan.read tail = none) :
    findAndDeleteFrom pattern bytes = tail := by
  rw [findAndDeleteFrom]
  split
  · rename_i empty
    exact empty.symm.trans skip
  rename_i op rest found
  obtain rfl := found.symm.trans skip
  change Token.read op rest = none at parse
  split
  · rfl
  rename_i again
  rw [parse] at again
  cases again

/-- The deletion copies one parsed token and continues after it. -/
theorem deleteFrom_some {bytes tail rest : List UInt8} {token : Token}
    (skip : dropRepeatedPrefix pattern bytes = tail)
    (parse : Scan.read tail = some (token, rest)) :
    rest = tail.drop token.byteSize ∧ token.byteSize ≤ tail.length ∧ 0 < token.byteSize ∧
      findAndDeleteFrom pattern bytes =
        tail.take token.byteSize ++ findAndDeleteFrom pattern rest := by
  cases tail with
  | nil => cases parse
  | cons op bytes₁ =>
    change Token.read op bytes₁ = some (token, rest) at parse
    obtain ⟨_, _, suffix, count⟩ := Token.read_consumes parse
    refine ⟨suffix, by omega, by unfold Token.byteSize; omega, ?_⟩
    rw [findAndDeleteFrom]
    split
    · rename_i empty
      cases empty.symm.trans skip
    rename_i found
    cases found.symm.trans skip
    split
    · rename_i again
      rw [parse] at again
      cases again
    rename_i again
    rw [parse] at again
    cases again
    rw [show (op :: bytes₁).length - rest.length = token.byteSize by omega]

end BtcLean.Impl.ISA.Spend
