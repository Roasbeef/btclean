import BtcLean.Script.Pq.SigSchemes

/-!
  # The parameters of the base-layer rule

  Everything the unpublished base layer has not fixed is a field here, so
  that the model is swapped by supplying other values: the two verification
  functions, the witness version of the output script, the two leaf-version
  bytes, and whether ECC leaves are disabled. The witness version is one
  the consensus rule leaves unencumbered (2 to 16), and the two leaf
  versions differ, so a leaf version names at most one kind.

  Checked claims:
  * `leafKind?_leafVersion`: the leaf version of a kind names that kind.
  * `leafKind?_eq_some_iff`: a byte names a kind exactly when it is that
    kind's leaf version.
  * `disableEcc_leafKind?`, `disableEcc_schemes`: disabling ECC leaves
    changes neither the leaf versions nor the verification functions.
-/

namespace BtcLean.Script.Pq

/-- The parameters of the base-layer spend rule. -/
structure Rule where
  /-- P-521 and SHRINCS verification. -/
  schemes : SigSchemes
  /-- The witness version of a base-layer output script. -/
  witnessVersion : Nat
  /-- The leaf version of an ECC leaf. -/
  eccLeafVersion : UInt8
  /-- The leaf version of a PQC leaf. -/
  pqcLeafVersion : UInt8
  /-- Whether ECC leaves are disabled: every spend through one fails. -/
  eccDisabled : Bool
  /-- The witness version is above Taproot's. -/
  two_le_witnessVersion : 2 ≤ witnessVersion
  /-- The witness version has a version opcode (`OP_2` to `OP_16`). -/
  witnessVersion_le : witnessVersion ≤ 16
  /-- The two leaf versions differ. -/
  leafVersion_ne : eccLeafVersion ≠ pqcLeafVersion

namespace Rule

/-- The leaf version of a kind of leaf. -/
def leafVersion (rule : Rule) : LeafKind → UInt8
  | .ecc => rule.eccLeafVersion
  | .pqc => rule.pqcLeafVersion

/-- The kind of leaf a leaf-version byte names, if any. -/
def leafKind? (rule : Rule) (version : UInt8) : Option LeafKind :=
  if version = rule.eccLeafVersion then some .ecc
  else if version = rule.pqcLeafVersion then some .pqc
  else none

/-- The same rule with ECC leaves disabled. -/
def disableEcc (rule : Rule) : Rule := { rule with eccDisabled := true }

/-- The leaf version of a kind names that kind. -/
@[simp] theorem leafKind?_leafVersion (rule : Rule) (kind : LeafKind) :
    rule.leafKind? (rule.leafVersion kind) = some kind := by
  cases kind
  · simp [leafKind?, leafVersion]
  · simp [leafKind?, leafVersion, Ne.symm rule.leafVersion_ne]

/-- A byte names a kind of leaf exactly when it is that kind's leaf
version. -/
theorem leafKind?_eq_some_iff (rule : Rule) (version : UInt8) (kind : LeafKind) :
    rule.leafKind? version = some kind ↔ version = rule.leafVersion kind := by
  constructor
  · intro h
    unfold leafKind? at h
    split at h
    · rename_i h₁; cases h; exact h₁
    · split at h
      · rename_i h₂; cases h; exact h₂
      · cases h
  · rintro rfl
    exact leafKind?_leafVersion rule kind

/-- Disabling ECC leaves leaves the leaf versions as they were. -/
@[simp] theorem disableEcc_leafKind? (rule : Rule) (version : UInt8) :
    rule.disableEcc.leafKind? version = rule.leafKind? version := rfl

/-- Disabling ECC leaves leaves the verification functions as they were. -/
@[simp] theorem disableEcc_schemes (rule : Rule) : rule.disableEcc.schemes = rule.schemes := rfl

/-- Disabling ECC leaves disables them. -/
@[simp] theorem disableEcc_eccDisabled (rule : Rule) : rule.disableEcc.eccDisabled = true := rfl

end Rule

end BtcLean.Script.Pq
