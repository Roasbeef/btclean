import BtcLean.Crypto.Secp256k1.Field
import BtcLean.Impl.ISA.Tape.Limbs
import Mathlib.Data.Nat.ModEq

/-!
  # What the field functions of libsecp256k1 compute

  A field element has five limbs with 52 bits. The limbs of an element with magnitude `m` can be
  `2 * m` times as large as those of a reduced element. These are the statements about the result
  words of the functions, for given argument words. They do not depend on the instruction set.
-/

namespace BtcLean.Impl.ISA.Secp

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Tape
open BtcLean.Secp256k1 (fieldPrime)

/-- A function gives result words for argument words. -/
abbrev Result := List Word → Nat → Word

/-- The first `n` result words. -/
def row (f : Result) (n : Nat) (args : List Word) : List Word := (List.range n).map (f args)

/-- The number in five limbs with 52 bits. -/
abbrev element (xs : List Word) : Nat := limbs 52 xs

/-- The bounds of the limbs of an element with magnitude `m`. -/
def magnitude (m : Nat) : List Nat :=
  [2 * m * (2 ^ 52 - 1), 2 * m * (2 ^ 52 - 1), 2 * m * (2 ^ 52 - 1), 2 * m * (2 ^ 52 - 1),
    2 * m * (2 ^ 48 - 1)]

/-- The bounds of limbs without excess. -/
def tight : List Nat := [2 ^ 52 - 1, 2 ^ 52 - 1, 2 ^ 52 - 1, 2 ^ 52 - 1, 2 ^ 48 - 1]

/-- The bytes of a word in the opposite order. -/
def swap (x : Word) : Word :=
  x <<< 56 ||| (x &&& 0xff00#64) <<< 40 ||| (x &&& 0xff0000#64) <<< 24 |||
    (x &&& 0xff000000#64) <<< 8 ||| (x >>> 8 &&& 0xff000000#64) ||| (x >>> 24 &&& 0xff0000#64) |||
    (x >>> 40 &&& 0xff00#64) ||| x >>> 56

/-- The number in words that were read from bytes with the highest byte first. -/
def bigEndian (xs : List Word) : Nat := limbs 64 (xs.reverse.map swap)

/-- The function multiplies two elements. -/
def Multiplies (f : Result) : Prop :=
  ∀ a b : List Word, Within a (magnitude 8) → Within b (magnitude 8) →
    Within (row f 5 (a ++ b)) (magnitude 1) ∧
      element (row f 5 (a ++ b)) ≡ element a * element b [MOD fieldPrime]

/-- The function squares an element. -/
def Squares (f : Result) : Prop :=
  ∀ a : List Word, Within a (magnitude 8) →
    Within (row f 5 a) (magnitude 1) ∧
      element (row f 5 a) ≡ element a * element a [MOD fieldPrime]

/-- The function reduces an element completely. -/
def Normalizes (f : Result) : Prop :=
  ∀ a : List Word, Within a (magnitude 32) →
    Within (row f 5 a) tight ∧ element (row f 5 a) = element a % fieldPrime

/-- The function gives an element with magnitude 1. -/
def Weakens (f : Result) : Prop :=
  ∀ a : List Word, Within a (magnitude 32) →
    Within (row f 5 a) (magnitude 1) ∧ element (row f 5 a) ≡ element a [MOD fieldPrime]

/-- The function decides if an element is zero. -/
def TestsZero (f : Result) : Prop :=
  ∀ a : List Word, Within a (magnitude 32) →
    f a 0 = if element a % fieldPrime = 0 then 1 else 0

/-- The function reads an element from 32 bytes. It does not reduce the number. -/
def ReadsElement (f : Result) : Prop :=
  ∀ a : List Word, a.length = 4 →
    Within (row f 5 a) tight ∧ element (row f 5 a) = bigEndian a

/-- The function writes the 32 bytes of an element. -/
def WritesElement (f : Result) : Prop :=
  ∀ a : List Word, Within a tight → bigEndian (row f 4 a) = element a

/-- The function raises an element to the power `(p + 1) / 4`, which is a square root if there is
one. It returns 1 if the square of the result is the argument. -/
def TakesRoot (f : Result) : Prop :=
  ∀ a, Within a (magnitude 8) →
    Within (row f 5 a) (magnitude 1) ∧
    (element (row f 5 a) : ZMod fieldPrime) =
      (element a : ZMod fieldPrime) ^ ((fieldPrime + 1) / 4) ∧
    f a 5 = if ((element a : ZMod fieldPrime) ^ ((fieldPrime + 1) / 4)) ^ 2 =
      (element a : ZMod fieldPrime) then 1 else 0

end BtcLean.Impl.ISA.Secp
