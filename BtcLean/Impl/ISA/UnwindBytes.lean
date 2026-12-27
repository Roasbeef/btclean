import Mathlib.Data.List.Basic

/-!
  # Numbers in exception tables

  The tables that a compiler emits for exceptions store numbers with a fixed
  size, numbers in the format unsigned LEB128, and addresses relative to
  their own place.
-/

namespace BtcLean.Impl.ISA.Unwind

/-- The bytes of a table from the current position. -/
abbrev Bytes := List (BitVec 8)

/-- The next `n` bytes as a number, lowest byte first. -/
def fixed : Nat → Bytes → Option (Nat × Bytes)
  | 0, rest => some (0, rest)
  | _ + 1, [] => none
  | n + 1, b :: rest => (fixed n rest).map fun r => (b.toNat + 256 * r.1, r.2)

/-- The next number in the format unsigned LEB128. -/
def uleb : Bytes → Option (Nat × Bytes)
  | [] => none
  | b :: rest => if b.toNat < 128 then some (b.toNat, rest)
    else (uleb rest).map fun r => (b.toNat - 128 + 128 * r.1, r.2)

/-- A number in the encoding `form` of an exception table: unsigned LEB128
or four bytes. -/
def field (form : Nat) (bytes : Bytes) : Option (Nat × Bytes) :=
  if form = 1 then uleb bytes else if form = 3 then fixed 4 bytes else none

/-- The address that the four bytes at `place` give relative to themselves,
as a signed distance. -/
def relative (place : Nat) (bytes : Bytes) : Option (Nat × Bytes) :=
  (fixed 4 bytes).map fun r =>
    (if r.1 < 2 ^ 31 then place + r.1 else place + r.1 - 2 ^ 32, r.2)

end BtcLean.Impl.ISA.Unwind
