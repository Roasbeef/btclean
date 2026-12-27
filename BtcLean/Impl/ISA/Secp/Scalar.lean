import BtcLean.Impl.ISA.Secp.Field

/-!
  # What the scalar functions of libsecp256k1 compute

  A scalar has four words. It is below the order of the group. These are the statements about the
  result words of the functions, for given argument words.
-/

namespace BtcLean.Impl.ISA.Secp

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Tape
open BtcLean.Secp256k1 (groupOrder)

/-- The number in some words. The first word is the lowest one. -/
abbrev scalar (xs : List Word) : Nat := limbs 64 xs

/-- The words have a scalar. -/
def IsScalar (xs : List Word) : Prop := xs.length = 4 ∧ scalar xs < groupOrder

/-- The function multiplies two numbers with 256 bits. -/
def MultipliesWide (f : Result) : Prop :=
  ∀ a b : List Word, a.length = 4 → b.length = 4 →
    scalar (row f 8 (a ++ b)) = scalar a * scalar b

/-- The function reduces a number with 512 bits. -/
def ReducesWide (f : Result) : Prop :=
  ∀ a : List Word, a.length = 8 → scalar (row f 4 a) = scalar a % groupOrder

/-- The function adds two scalars. -/
def AddsScalars (f : Result) : Prop :=
  ∀ a b : List Word, IsScalar a → IsScalar b →
    scalar (row f 4 (a ++ b)) = (scalar a + scalar b) % groupOrder

/-- The function negates a scalar. -/
def NegatesScalar (f : Result) : Prop :=
  ∀ a : List Word, IsScalar a → scalar (row f 4 a) = (groupOrder - scalar a) % groupOrder

/-- The function reads a number from 32 bytes and reduces it. -/
def ReadsScalar (f : Result) : Prop :=
  ∀ a : List Word, a.length = 4 → scalar (row f 4 a) = bigEndian a % groupOrder

/-- The function reads a number from 32 bytes and reduces it. Its fifth result tells if the number
was too large. -/
def ReadsScalarFlag (f : Result) : Prop :=
  ∀ a : List Word, a.length = 4 → scalar (row f 4 a) = bigEndian a % groupOrder ∧
    f a 4 = if bigEndian a < groupOrder then 0 else 1

/-- The function writes the 32 bytes of a number. -/
def WritesScalar (f : Result) : Prop :=
  ∀ a : List Word, a.length = 4 → bigEndian (row f 4 a) = scalar a

end BtcLean.Impl.ISA.Secp
