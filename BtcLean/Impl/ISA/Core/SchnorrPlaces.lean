import BtcLean.Impl.Btcd.RiscV.Machine

/-!
  # The addresses in a call of Core's Schnorr check

  The checker object names the transaction and the prepared hashes. The
  caller passes the other objects itself.
-/

namespace BtcLean.Impl.ISA.Core

open BtcLean.Impl.Btcd.RiscV (Word)

/-- The objects of one call of CheckSchnorrSignature. -/
structure SchnorrPlaces where
  /-- The checker. -/
  this : Word
  /-- Its virtual table. -/
  table : Word
  /-- The signature. -/
  sig : Word
  /-- The length of the signature. -/
  len : Word
  /-- The key. -/
  key : Word
  /-- The execution data. -/
  exec : Word
  /-- The place for the error, or null. -/
  err : Word
  /-- The transaction. -/
  tx : Word
  /-- The record of the signed input. -/
  row : Word
  /-- The prepared hashes. -/
  data : Word
  /-- The record of the spent output. -/
  coin : Word
  /-- The script of the spent output. -/
  script : Word
  /-- The ranges that a lookup in the signature cache may change. A checker
  without a cache has none. -/
  idle : List (Word × Nat) := []

end BtcLean.Impl.ISA.Core
