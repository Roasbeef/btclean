/-!
  # The two kinds of base-layer leaf

  **The base layer modelled in this directory is a proposal with no BIP
  text** (`BtcLean/Script/Pq/README.md`). A leaf of a base-layer output is
  committed under one of two leaf versions. In an ECC leaf a signature
  check accepts only a P-521 key. In a PQC leaf it accepts a P-521 key or a
  SHRINCS key, each with its own check, so a leaf that checks both is a
  hybrid leaf. The leaf-version bytes themselves are parameters of the rule
  (`Rule`).
-/

namespace BtcLean.Script.Pq

/-- The kind of a base-layer leaf, fixed by its leaf version. -/
inductive LeafKind where
  /-- An ECC leaf: signature checks accept P-521 keys only. -/
  | ecc
  /-- A PQC leaf: signature checks accept P-521 keys and SHRINCS keys. -/
  | pqc
  deriving DecidableEq, Repr

end BtcLean.Script.Pq
