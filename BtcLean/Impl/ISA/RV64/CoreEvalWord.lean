import BtcLean.Impl.ISA.RV64.CoreSession

/-!
  # Constant words outside the storage of EvalScript on RV64

  The code reads a few words from fixed addresses. One of them is the
  inverse of three, with which it turns the length of a vector in bytes
  into the number of its elements.

  Checked claims:
  * Such a word keeps its value while the interpreter runs.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open CoreSpend

/-- The word of `n` bytes at `a` has the value `v`. It lies outside the
storage and the stack of the call. -/
structure StaticWord (p : Permissions) (H : Heap (Data p)) (S : Word × Nat) (base : Memory)
    (a : Word) (n : Nat) (v : Word) : Prop where
  /-- The value. -/
  value : readLE base a n = v
  /-- The word can be read. -/
  read : DataAccess p.readable a n
  /-- It is in use. -/
  owned : H.Owned base a n
  /-- It is not on the stack. -/
  away : Apart S (a, n)

variable {p : Permissions} {H : Heap (Data p)} {S : Word × Nat} {base m : Memory}
  {a v : Word} {n k : Nat} {mine : List (Word × Nat)}

/-- The word has its value at every later point. -/
theorem StaticWord.now (h : StaticWord p H S base a n v) (work : HeapWork H S base m mine k) :
    readLE m a n = v :=
  (work.read h.owned h.away.reads).trans h.value

/-- The address of the inverse of three. -/
abbrev thirdAt : Word := 9389256#64

/-- The inverse of three modulo 2^64. -/
abbrev third : Word := 12297829382473034411#64

/-- The address of the largest number of elements of the script stack. -/
abbrev mostAt : Word := 9401176#64

/-- The largest number of elements of the script stack. -/
abbrev most : Word := 384307168202282325#64

/-- The address of the constant for the distance between two headers. -/
abbrev spanAt : Word := 9389264#64

/-- The inverse of three modulo 2^61. -/
abbrev spanThird : Word := 768614336404564651#64

end BtcLean.Impl.ISA.RV64.CoreEval
