import BtcLean.Impl.ISA.PinnedMemory

/-!
  # The witness data of the concrete memory on RV64

  The concrete memory has room for two witness items and for the cached hashes
  of a transaction. A spend without a witness has a witness count of zero.
  This module contains no theorem.
-/

namespace BtcLean.Impl.ISA.RV64.Example

/-- Two items, the number of items that the input declares, and the 96 bytes
of the cached hashes. -/
structure Wit where
  /-- The number of items of the input. -/
  count : Fin 3
  /-- The first item. -/
  sig : List UInt8
  /-- The second item. -/
  key : List UInt8
  /-- The three hashes. -/
  sums : List UInt8
  /-- The first item is within the size limit. -/
  sigShort : sig.length ≤ 520
  /-- So is the second one. -/
  keyShort : key.length ≤ 520
  /-- Each hash has 32 bytes. -/
  full : sums.length = 96

/-- No witness. -/
def Wit.none : Wit where
  count := 0
  sig := []
  key := []
  sums := List.replicate 96 0
  sigShort := by decide
  keyShort := by decide
  full := List.length_replicate

/-- The same witness with other hashes. -/
def Wit.stamp (wit : Wit) (sums : List UInt8) (full : sums.length = 96) : Wit :=
  { wit with sums := sums, full := full }

end BtcLean.Impl.ISA.RV64.Example
