/-!
  # How long the primitives take on a machine

  The measured inputs of the model, in picoseconds on one core. Everything
  else in this directory is arithmetic on them, so another machine, or a
  faster verifier, is another value of this type.
-/

namespace BtcLean.Script.Pq.Cost

/-- The single-core times of a machine, in picoseconds. -/
structure Platform where
  /-- The machine and libraries measured. -/
  name : String
  /-- One BIP340 verification, key parsing included. -/
  schnorr : Nat
  /-- Checking a Taproot output key against its internal key and tweak. -/
  tweak : Nat
  /-- One P-521 Schnorr verification, key parsing included. -/
  p521 : Nat
  /-- One SHA-256 compression. -/
  sha256 : Nat
  /-- One RIPEMD-160 compression. -/
  ripemd160 : Nat
  /-- Copying a short element and dropping it, the cost of cheap opcodes. -/
  copyBase : Nat
  /-- Copying 1,000 more bytes of an element. -/
  copyKilobyte : Nat
  /-- Deciding whether a short element is true. -/
  scanBase : Nat
  /-- Reading 1,000 more bytes to decide whether an element is true. -/
  scanKilobyte : Nat
  /-- Moving the bottom element of a 998-element stack to the top. -/
  roll : Nat
  deriving Repr, DecidableEq

end BtcLean.Script.Pq.Cost
