import BtcLean.Script.Pq.LeafKind

/-!
  # The signature schemes of the base layer

  A base-layer signature check tells the scheme from the length of the
  public key, as BIP342 leaves room for: a 66-byte key is a P-521 x-only
  key, and a 48-byte key is a SHRINCS key. A SHRINCS key is a key type only
  in a PQC leaf. Every other length is no key type at all.

  Checked claims:
  * `keyScheme?_eq_some_p521`, `keyScheme?_eq_some_shrincs`: a key is a
    P-521 key exactly when it is 66 bytes, and a SHRINCS key exactly when
    it is 48 bytes and the leaf is a PQC leaf.
  * `keyScheme?_ecc_ne_shrincs`: no key is a SHRINCS key in an ECC leaf.
-/

namespace BtcLean.Script.Pq

/-- A signature scheme of the base layer. -/
inductive SigScheme where
  /-- P-521 Schnorr: a 66-byte x-only key and a 132-byte signature. -/
  | p521
  /-- SHRINCS: a 48-byte key and a signature of variable length. -/
  | shrincs
  deriving DecidableEq, Repr

/-- The length of a scheme's public key in a script. -/
def SigScheme.keyLength : SigScheme → Nat
  | .p521 => 66
  | .shrincs => 48

/-- The scheme a public key is checked under in a leaf of a kind, by the
key's length: 66 bytes is P-521 in either kind, 48 bytes is SHRINCS in a
PQC leaf, and every other key has no scheme. -/
def keyScheme? (kind : LeafKind) (key : List UInt8) : Option SigScheme :=
  if key.length = 66 then some .p521
  else if key.length = 48 ∧ kind = .pqc then some .shrincs
  else none

/-- A key is a P-521 key, in a leaf of either kind, exactly when it is 66
bytes long. -/
theorem keyScheme?_eq_some_p521 (kind : LeafKind) (key : List UInt8) :
    keyScheme? kind key = some .p521 ↔ key.length = 66 := by
  unfold keyScheme?
  by_cases h : key.length = 66
  · simp [h]
  · by_cases h' : key.length = 48 ∧ kind = .pqc <;> simp [h, h']

/-- A key is a SHRINCS key exactly when it is 48 bytes long and the leaf is
a PQC leaf. -/
theorem keyScheme?_eq_some_shrincs (kind : LeafKind) (key : List UInt8) :
    keyScheme? kind key = some .shrincs ↔ key.length = 48 ∧ kind = .pqc := by
  unfold keyScheme?
  by_cases h : key.length = 66
  · simp [h]
  · by_cases h' : key.length = 48 ∧ kind = .pqc <;> simp [h, h']

/-- In an ECC leaf no key is a SHRINCS key. -/
theorem keyScheme?_ecc_ne_shrincs (key : List UInt8) :
    keyScheme? .ecc key ≠ some .shrincs := by
  rw [Ne, keyScheme?_eq_some_shrincs]
  simp

/-- The scheme of a key has the key's length as its key length. -/
theorem keyLength_of_keyScheme? {kind : LeafKind} {key : List UInt8} {scheme : SigScheme}
    (h : keyScheme? kind key = some scheme) : key.length = scheme.keyLength := by
  cases scheme
  · exact (keyScheme?_eq_some_p521 kind key).mp h
  · exact ((keyScheme?_eq_some_shrincs kind key).mp h).1

end BtcLean.Script.Pq
