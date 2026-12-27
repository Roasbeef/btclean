import BtcLean.Impl.ISA.SliceAt

/-!
  # The parts of a check that the signature cache of btcd reads

  A record of the type SignatureVerification describes one signature check. The
  method checkSignature of the signature cache reads the public key, the
  signature hash and a second slice for the signature, which is the one that
  the cache stores. For an ECDSA check that slice is the signature itself, and
  for a BIP340 check it is the whole witness element.
-/

namespace BtcLean.Impl.ISA.RV64.SigCache

open BtcLean.Impl.Btcd.RiscV (Word Memory)

/-- The record at `a` names these three slices. -/
structure CheckRecord (P : Word → Prop) (m : Memory) (a : Word) (key sig hash : List UInt8) :
    Prop where
  /-- The record is aligned. -/
  aligned : a.toNat % 8 = 0
  /-- The record lies in permitted memory. -/
  span : Span P a 104
  /-- The public key. -/
  key : SliceAt P m (a + 8) key
  /-- The signature for the cache. -/
  sig : SliceAt P m (a + 56) sig
  /-- The signature hash. -/
  hash : SliceAt P m (a + 80) hash

end BtcLean.Impl.ISA.RV64.SigCache
