import BtcLean.Impl.ISA.Direct
import BtcLean.Script.Num

/-!
  # The result of btcd's number parser

  MakeScriptNum returns a number and an error. The limit is four bytes for the
  numeric opcodes and five for the timelock opcodes. The statement is the same
  on both processors.

  Checked claims:
  * The value of an item within the limit and nil are a right result.
  * Every error is a right result for a longer item.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Script

/-- What the number parser returns for an item: a number and nil, or an error. -/
def Parsed (limit : Nat) (bytes : List UInt8) (value err : Word) : Prop :=
  match ScriptNum.read false limit bytes with
  | some n => value = BitVec.ofInt 64 n ∧ err = 0
  | none => err ≠ 0

namespace ParsedNumber

variable {bytes : List UInt8} {k : Nat} {value err : Word}

/-- An item within the limit. -/
theorem parsed_some (few : bytes.length ≤ k)
    (h : value = BitVec.ofInt 64 (ScriptNum.decode bytes) ∧ err = 0) :
    Parsed k bytes value err := by
  unfold Parsed ScriptNum.read
  simpa [Nat.not_lt.mpr few] using h

/-- An item above the limit. -/
theorem parsed_none (long : k < bytes.length) (h : err ≠ 0) : Parsed k bytes value err := by
  unfold Parsed ScriptNum.read
  simpa [long] using h

end ParsedNumber

end BtcLean.Impl.ISA
