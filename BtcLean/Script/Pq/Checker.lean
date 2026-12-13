import BtcLean.Script.Spend.Checker
import BtcLean.Script.Spend.WitnessProgram
import BtcLean.Script.Pq.Rule

/-!
  # The base-layer signature check

  What `OP_CHECKSIG`, `OP_CHECKSIGVERIFY` and `OP_CHECKSIGADD` ask about a
  non-empty signature and a non-empty key in a base-layer leaf.

  * **The key type** is read off the key's length in the leaf's kind
    (`keyScheme?`): a key with no scheme fails with `pubkeyType`.
  * **The signature item** carries a hash type as BIP341 signatures do. A
    P-521 item is the 132-byte signature (hash type `0x00`,
    `SIGHASH_DEFAULT`) or 133 bytes whose last byte is a hash type other
    than `0x00`. A SHRINCS signature has no fixed length, so its length
    cannot say whether a hash type follows: a SHRINCS item always ends in
    one hash-type byte, `0x00` for `SIGHASH_DEFAULT`. Any other shape
    fails with `schnorrSigSize`.
  * **The message** is BIP341's signature hash with BIP342's script-path
    extension (`Sighash.taproot` with `ext_flag = 1`), so it commits to the
    executing leaf's `TapLeaf` hash, which the leaf version is part of, and
    to the position of the last executed `OP_CODESEPARATOR`. The base layer
    has no annex, so none is committed, and `key_version` is `0x00` for
    both schemes. A hash type for which BIP341 defines no message fails
    with `schnorrSigHashType`.
  * **Verification** is the rule's parameter for the key's scheme, on the
    32-byte signature hash. A signature that does not verify fails with
    `schnorrSig`.

  The error names are the interpreter's Schnorr codes, reused so that
  `ScriptError` is unchanged. `signatureChecker` packages the check, with
  the spend's lock-time comparisons, as the `SignatureChecker` a leaf runs
  under. Its ECDSA answer is always false: nothing in a base-layer leaf
  asks it.

  Checked claims:
  * `sigItem_p521_eq_some_iff`, `sigItem_shrincs_eq_some_iff`: the two
    signature-item shapes.
  * `verifySignature_eq_ok_iff`: a signature is accepted exactly when the
    key has a scheme in the leaf's kind, the item splits into a hash type
    and a body, the signature hash is defined, and the scheme's
    verification accepts the body under the key on that hash.
  * `verifySignature_ecc_shrincs`: a 48-byte key fails every check in an
    ECC leaf.
  * `verifySignature_p521_kind`: a check of a 66-byte key gives the same
    answer in an ECC leaf and a PQC leaf with the same `TapLeaf` hash.
  * `verifySignature_disableEcc`: disabling ECC leaves changes no
    signature check.
-/

namespace BtcLean.Script.Pq

/-- The hash type and signature body of a signature item under a scheme: a
P-521 item is 132 bytes (hash type `0x00`) or 133 bytes ending in a hash
type other than `0x00`; a SHRINCS item is its signature followed by one
hash-type byte. -/
def sigItem (scheme : SigScheme) (sig : List UInt8) : Option (UInt8 × List UInt8) :=
  match scheme with
  | .p521 =>
    if sig.length = 132 then some (0, sig)
    else if sig.length = 133 ∧ sig.getLast? ≠ some 0 then
      some ((sig.getLast?).getD 0, sig.dropLast)
    else none
  | .shrincs => (sig.getLast?).map fun hashType => (hashType, sig.dropLast)

/-- The message a base-layer signature signs: BIP341's signature hash of
the spend under a hash type, with no annex and BIP342's extension for the
executing leaf and the last executed `OP_CODESEPARATOR`. -/
def sigMessage (ctx : SpendContext) (leaf : Hash256) (hashType : UInt8)
    (codeSeparatorPosition : UInt32) : Option Hash256 :=
  Sighash.taproot ctx.spentOutputs ctx.tx ctx.index hashType none
    (some { tapleafHash := leaf, codeSeparatorPosition := codeSeparatorPosition })

/-- The base-layer check of a non-empty signature against a non-empty key in
a leaf of a kind with a `TapLeaf` hash. -/
def verifySignature (rule : Rule) (kind : LeafKind) (ctx : SpendContext) (leaf : Hash256)
    (sig key : List UInt8) (codeSeparatorPosition : UInt32) : Except ScriptError Unit :=
  match keyScheme? kind key with
  | none => .error .pubkeyType
  | some scheme =>
    match sigItem scheme sig with
    | none => .error .schnorrSigSize
    | some (hashType, body) =>
      match sigMessage ctx leaf hashType codeSeparatorPosition with
      | none => .error .schnorrSigHashType
      | some sighash =>
        if rule.schemes.verify scheme key sighash.bytes body then .ok () else .error .schnorrSig

/-- The signature checker a base-layer leaf of a kind runs under: the
base-layer signature check for that leaf, and the spend's lock-time
comparisons. -/
def signatureChecker (rule : Rule) (kind : LeafKind) (ctx : SpendContext) (leaf : Hash256) :
    SignatureChecker where
  checkEcdsa _ _ _ _ := false
  checkSchnorr := verifySignature rule kind ctx leaf
  checkLockTime := ctx.checkLockTime
  checkSequence := ctx.checkSequence

/-- A P-521 signature item splits into a hash type and a body exactly when
it is the 132-byte body with hash type `0x00`, or the body followed by a
hash type other than `0x00`, 133 bytes in all. -/
theorem sigItem_p521_eq_some_iff (sig : List UInt8) (hashType : UInt8) (body : List UInt8) :
    sigItem .p521 sig = some (hashType, body) ↔
      (sig.length = 132 ∧ hashType = 0 ∧ body = sig) ∨
        (sig.length = 133 ∧ hashType ≠ 0 ∧ sig = body ++ [hashType]) := by
  unfold sigItem
  by_cases h132 : sig.length = 132
  · simp only [h132, ite_true, Option.some.injEq, Prod.mk.injEq, true_and]
    constructor
    · rintro ⟨rfl, rfl⟩; exact .inl ⟨rfl, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨h, -⟩)
      · exact ⟨rfl, rfl⟩
      · omega
  · simp only [h132, ite_false, false_and, false_or]
    by_cases h133 : sig.length = 133
    · obtain ⟨init, last, rfl⟩ : ∃ init last, sig = init ++ [last] :=
        ⟨sig.dropLast, sig.getLast (by intro h; simp [h] at h133),
          (List.dropLast_append_getLast _).symm⟩
      by_cases hz : last = 0
      · subst hz
        simp only [h133, List.getLast?_append, List.getLast?_singleton, Option.some_or, ne_eq,
          not_true_eq_false, and_false, ite_false, reduceCtorEq, true_and, false_iff, not_and]
        intro hne h
        have := List.append_inj' h rfl
        simp only [List.cons.injEq, and_true] at this
        exact hne this.2.symm
      · simp only [h133, List.getLast?_append, List.getLast?_singleton, Option.some_or, ne_eq,
          Option.some.injEq, hz, not_false_eq_true, and_self, ite_true, Option.getD_some,
          List.dropLast_concat, Prod.mk.injEq, true_and]
        constructor
        · rintro ⟨rfl, rfl⟩; exact ⟨hz, rfl⟩
        · rintro ⟨-, h⟩
          have := List.append_inj' h rfl
          simp only [List.cons.injEq, and_true] at this
          exact ⟨this.2, this.1⟩
    · simp [h133]

/-- A SHRINCS signature item splits into a hash type and a body exactly
when it is the body followed by the hash-type byte. -/
theorem sigItem_shrincs_eq_some_iff (sig : List UInt8) (hashType : UInt8) (body : List UInt8) :
    sigItem .shrincs sig = some (hashType, body) ↔ sig = body ++ [hashType] := by
  unfold sigItem
  rcases List.eq_nil_or_concat sig with rfl | ⟨init, last, rfl⟩
  · simp
  · simp only [List.concat_eq_append, List.getLast?_append, List.getLast?_singleton,
      Option.some_or, Option.map_some, List.dropLast_concat, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; rfl
    · intro h
      have := List.append_inj' h rfl
      simp only [List.cons.injEq, and_true] at this
      exact ⟨this.2, this.1⟩

/-- A base-layer signature is accepted exactly when its key has a scheme in
the leaf's kind, its item splits into a hash type and a body under that
scheme, the signature hash is defined for that hash type, and the scheme's
verification accepts the body under the key on the hash. -/
theorem verifySignature_eq_ok_iff (rule : Rule) (kind : LeafKind) (ctx : SpendContext)
    (leaf : Hash256) (sig key : List UInt8) (codeSeparatorPosition : UInt32) :
    verifySignature rule kind ctx leaf sig key codeSeparatorPosition = .ok () ↔
      ∃ scheme hashType body sighash, keyScheme? kind key = some scheme ∧
        sigItem scheme sig = some (hashType, body) ∧
        sigMessage ctx leaf hashType codeSeparatorPosition = some sighash ∧
        rule.schemes.verify scheme key sighash.bytes body = true := by
  unfold verifySignature
  cases hk : keyScheme? kind key with
  | none => simp
  | some scheme =>
    dsimp only
    cases hi : sigItem scheme sig with
    | none =>
      simp only [reduceCtorEq, false_iff]
      rintro ⟨_, _, _, _, h₁, h₂, -⟩
      cases h₁
      rw [hi] at h₂; cases h₂
    | some item =>
      obtain ⟨hashType, body⟩ := item
      dsimp only
      cases hm : sigMessage ctx leaf hashType codeSeparatorPosition with
      | none =>
        simp only [reduceCtorEq, false_iff]
        rintro ⟨_, _, _, _, h₁, h₂, h₃, -⟩
        cases h₁
        rw [hi] at h₂; cases h₂
        rw [hm] at h₃; cases h₃
      | some sighash =>
        dsimp only
        constructor
        · intro h
          split at h
          · rename_i hv
            exact ⟨scheme, hashType, body, sighash, rfl, hi, hm, hv⟩
          · cases h
        · rintro ⟨_, _, _, _, h₁, h₂, h₃, hv⟩
          cases h₁
          rw [hi] at h₂; cases h₂
          rw [hm] at h₃; cases h₃
          simp [hv]

/-- In an ECC leaf a 48-byte key fails every signature check: SHRINCS is not
a key type there. -/
theorem verifySignature_ecc_shrincs (rule : Rule) (ctx : SpendContext) (leaf : Hash256)
    (sig : List UInt8) {key : List UInt8} (hkey : key.length = 48)
    (codeSeparatorPosition : UInt32) :
    verifySignature rule .ecc ctx leaf sig key codeSeparatorPosition = .error .pubkeyType := by
  simp [verifySignature, keyScheme?, hkey]

/-- The check of a 66-byte key does not look at the leaf's kind: for the
same `TapLeaf` hash it is the same in either kind. The two kinds differ only
through that hash, which commits to the leaf version. -/
theorem verifySignature_p521_kind (rule : Rule) (kind kind' : LeafKind) (ctx : SpendContext)
    (leaf : Hash256) (sig : List UInt8) {key : List UInt8} (hkey : key.length = 66)
    (codeSeparatorPosition : UInt32) :
    verifySignature rule kind ctx leaf sig key codeSeparatorPosition =
      verifySignature rule kind' ctx leaf sig key codeSeparatorPosition := by
  simp [verifySignature, keyScheme?, hkey]

/-- Disabling ECC leaves changes no signature check. -/
@[simp] theorem verifySignature_disableEcc (rule : Rule) (kind : LeafKind) (ctx : SpendContext)
    (leaf : Hash256) :
    verifySignature rule.disableEcc kind ctx leaf = verifySignature rule kind ctx leaf := rfl

/-- Disabling ECC leaves changes no leaf's signature checker. -/
@[simp] theorem signatureChecker_disableEcc (rule : Rule) (kind : LeafKind) (ctx : SpendContext)
    (leaf : Hash256) :
    signatureChecker rule.disableEcc kind ctx leaf = signatureChecker rule kind ctx leaf := rfl

end BtcLean.Script.Pq
