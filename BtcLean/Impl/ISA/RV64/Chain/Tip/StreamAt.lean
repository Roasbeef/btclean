import BtcLean.Impl.ISA.RV64.Chain.StringAt

/-!
  # An output stream with a string

  This file describes the object of the class `std::ostringstream` of the C++ library as far as its
  destructor needs it.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)

/-- The part of the stream at `a` that comes from the class `std::ios_base`: there are no functions
to call at the end, the array of words is inside the object, and the pointer to the data of the
language is `lang`. -/
def IosAt (lang a : Word) (m : Memory) : Prop :=
  readLE m (a + 40#64) 8 = 0#64 ∧ readLE m (a + 200#64) 8 = a + 64#64 ∧
    readLE m (a + 208#64) 8 = lang

/-- The object at `s` is a stream. Its string has the block `bs`. -/
structure StreamAt (p : Permissions) (H : Heap (Data p)) (lang s : Word) (bs : List (Word × Nat))
    (m : Memory) : Prop where
  /-- The string. -/
  text : ∃ n, StringAt p H (s + 80#64) n bs m
  /-- The pointer to the data of the language. -/
  voice : readLE m (s + 64#64) 8 = lang
  /-- The last part. -/
  base : IosAt lang (s + 112#64) m
  /-- The parts do not overlap. -/
  apart : ((s, 376) :: bs).Pairwise Apart

end BtcLean.Impl.ISA.RV64.Chain
