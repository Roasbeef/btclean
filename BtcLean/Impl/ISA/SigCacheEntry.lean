import BtcLean.Impl.ISA.SliceAt

/-!
  # An entry of btcd's signature cache

  The signature cache of btcd is a Go map from a signature hash to a signature
  and a public key. The value of the map has 48 bytes: the slice header of the
  signature and then the one of the key.
-/

namespace BtcLean.Impl.ISA.SigCache

open BtcLean.Impl.Btcd.RiscV (Word Memory)

/-- The value at `a` holds this signature and this public key, whose bytes
satisfy `P`. -/
structure Entry (P : Word → Prop) (m : Memory) (a : Word) (sig key : List UInt8) : Prop where
  /-- The signature. -/
  sig : SliceAt P m a sig
  /-- The public key. -/
  key : SliceAt P m (a + 24) key

end BtcLean.Impl.ISA.SigCache
