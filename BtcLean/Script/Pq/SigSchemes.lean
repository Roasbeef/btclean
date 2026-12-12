import BtcLean.Script.Pq.SigScheme

/-!
  # Signature verification as a parameter

  The base-layer rule does not implement P-521 Schnorr or SHRINCS
  verification. It takes both as functions: `verify key message signature`
  for each scheme, with no implementation and no axiom. Every definition
  and theorem of the rule is stated for an arbitrary `SigSchemes`, so it
  holds for the real schemes whatever they turn out to be, and says nothing
  about their security.

  Unforgeability is not a property of this structure. A theorem that needs
  it takes it as a hypothesis at the keys and messages it concerns, in the
  way the repository treats hash collisions (`BtcLean/Crypto/README.md`).
  No theorem in this directory needs it.
-/

namespace BtcLean.Script.Pq

/-- Verification for the two signature schemes of the base layer. -/
structure SigSchemes where
  /-- P-521 Schnorr verification of a signature on a message under a
  66-byte x-only key. -/
  verifyP521 : (key message signature : List UInt8) → Bool
  /-- SHRINCS verification of a signature on a message under a 48-byte
  key. -/
  verifyShrincs : (key message signature : List UInt8) → Bool

/-- Verification under a named scheme. -/
def SigSchemes.verify (schemes : SigSchemes) : SigScheme → (key message signature : List UInt8) →
    Bool
  | .p521 => schemes.verifyP521
  | .shrincs => schemes.verifyShrincs

end BtcLean.Script.Pq
