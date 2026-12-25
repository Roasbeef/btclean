import BtcLean.Impl.ISA.PinnedMemory

/-!
  # The witness data of the concrete memory on RV64

  The concrete memory has room for three witness items and for the cached hashes
  of a transaction. A spend without a witness has a witness count of zero.
  This module contains no theorem.
-/

namespace BtcLean.Impl.ISA.RV64.Example

/-- Three items, the number of items that the input declares, and at most 256
bytes of cached hashes. -/
structure Wit where
  /-- The number of items of the input. -/
  count : Fin 4
  /-- The first item. -/
  sig : List UInt8
  /-- The second item. -/
  key : List UInt8
  /-- The third item. -/
  script : List UInt8
  /-- The three hashes of BIP143, or all eight cached hashes. -/
  sums : List UInt8
  /-- The first item is within the size limit. -/
  sigShort : sig.length ≤ 520
  /-- So is the second one. -/
  keyShort : key.length ≤ 520
  /-- So is the third one. -/
  scriptShort : script.length ≤ 520
  /-- Each hash has 32 bytes. -/
  full : sums.length ≤ 256

/-- No witness. -/
def Wit.none : Wit where
  count := 0
  sig := []
  key := []
  script := []
  sums := List.replicate 96 0
  sigShort := by decide
  keyShort := by decide
  scriptShort := by decide
  full := by simp

/-- The same witness with other hashes. -/
def Wit.stamp (wit : Wit) (sums : List UInt8) (full : sums.length ≤ 256) : Wit :=
  { wit with sums := sums, full := full }

end BtcLean.Impl.ISA.RV64.Example
