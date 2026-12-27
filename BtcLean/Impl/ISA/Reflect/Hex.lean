import Lean.Elab.Term

/-!
  # Machine code in source files

  `hex_bytes%` turns strings of hexadecimal digits into one numeral. The bytes
  are in the order of their address, and the first byte is the lowest one of
  the numeral.
-/

namespace BtcLean.Impl.ISA.Reflect

open Lean Elab Term

/-- The bytes of a string of hexadecimal digits. -/
private def hexBytes (s : String) : Option (List Nat) :=
  let digit (c : Char) : Option Nat :=
    if c.isDigit then some (c.toNat - '0'.toNat)
    else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
    else none
  let rec go : List Char → Option (List Nat)
    | [] => some []
    | a :: b :: rest => do
      let high ← digit a
      let low ← digit b
      return (high * 16 + low) :: (← go rest)
    | [_] => none
  go s.toList

/-- A little-endian numeral from hexadecimal strings. -/
elab "hex_bytes% " parts:str* : term => do
  let mut bytes : Array Nat := #[]
  for part in parts do
    let some more := hexBytes part.getString
      | throwErrorAt part "expected pairs of hexadecimal digits"
    bytes := bytes ++ more.toArray
  return mkRawNatLit (bytes.foldr (fun b n => n * 256 + b) 0)

end BtcLean.Impl.ISA.Reflect
