import BtcLean.Crypto.Hash256
import BtcLean.Script.Pq.SigScheme

/-!
  # Typed operands of base-layer requirements

  **The base layer is a proposal with no BIP text**
  (`BtcLean/Script/Pq/README.md`).

  A base-layer signature check tells the scheme from the length of the
  public key (`Script.Pq.keyScheme?`), so a key's length is part of what a
  check means and not only a well-formedness condition. The surface syntax
  therefore takes keys whose type carries the length, as `Hash256` does for
  a digest:

  * `P521Key`, 66 bytes, checked by P-521 in a leaf of either kind;
  * `ShrincsKey`, 48 bytes, checked by SHRINCS, and a key type only in a
    PQC leaf;
  * `LockValue`, a lock-time operand below `2 ^ 31`.

  All three are abbreviations of existing types (`Bytes n`, `Fin n`), so a
  value is built with the anonymous constructor and read with `.val`.
  `KeyIn kind n` says that an `n`-byte key has a scheme in a leaf of a
  kind. It is decidable, so the requirement vocabulary checks it when a
  leaf is elaborated: a SHRINCS key in an ECC leaf is an error there.

  Checked claims:
  * `keyIn_iff_keyScheme?_isSome`: a key's length is accepted in a kind
    exactly when the base-layer rule gives the key a scheme there.
-/

namespace LeanScript.Pq

open BtcLean BtcLean.Script.Pq

/-- A P-521 x-only public key: 66 bytes. -/
abbrev P521Key := Bytes 66

/-- A SHRINCS public key: 48 bytes. -/
abbrev ShrincsKey := Bytes 48

/-- The operand of a lock-time check: a number below `2 ^ 31`. -/
abbrev LockValue := Fin (2 ^ 31)

/-- An `n`-byte key has a signature scheme in a leaf of a kind: 66 bytes in
either kind, 48 bytes in a PQC leaf. -/
abbrev KeyIn (kind : LeafKind) (n : Nat) : Prop := n = 66 ∨ (n = 48 ∧ kind = .pqc)

/-- A key's length is accepted in a kind exactly when the base-layer rule
gives the key a scheme in a leaf of that kind. -/
theorem keyIn_iff_keyScheme?_isSome (kind : LeafKind) (key : List UInt8) :
    KeyIn kind key.length ↔ (keyScheme? kind key).isSome = true := by
  unfold keyScheme? KeyIn
  by_cases h : key.length = 66
  · simp [h]
  · by_cases h' : key.length = 48 ∧ kind = .pqc <;> simp [h, h']

/-- A key with a scheme is at most 75 bytes, so it is pushed directly. -/
theorem KeyIn.length_le {kind : LeafKind} {n : Nat} (h : KeyIn kind n) (key : Bytes n) :
    key.val.length ≤ 75 := by
  have := key.property
  rcases h with h | ⟨h, -⟩ <;> omega

/-- A key with a scheme is not empty. -/
theorem KeyIn.ne_nil {kind : LeafKind} {n : Nat} (h : KeyIn kind n) (key : Bytes n) :
    key.val ≠ [] := by
  intro hnil
  have := key.property
  rw [hnil] at this
  simp only [List.length_nil] at this
  rcases h with h | ⟨h, -⟩ <;> omega

end LeanScript.Pq
