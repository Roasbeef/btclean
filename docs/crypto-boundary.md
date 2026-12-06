# The cryptographic boundary under Script

This page lists, in one place, every cryptographic function the Script spend
rule depends on: the Lean specification the rule calls, what is proved about
that specification, the btcd Go function that implements it, and what the
Go-source proof under `Verification/` proves or assumes about that function.
It records what the tree states. It does not add or change any statement.

The detailed discussion lives beside the proofs:

- [`Verification/Btcd/Txscript/Crypto/README.md`](../Verification/Btcd/Txscript/Crypto/README.md)
  ("The spend path's cryptographic boundary") explains the trusted set and
  each proved triple.
- [`Verification/Btcd/Txscript/Crypto/Secp/README.md`](../Verification/Btcd/Txscript/Crypto/Secp/README.md)
  explains the secp256k1 call graph and what Goose translates.
- [`BtcLean/Crypto/README.md`](../BtcLean/Crypto/README.md) lists the
  checked claims of the Lean specifications.

Paths below abbreviate `Verification/Btcd/Txscript/Crypto/` as `VC/` and
`VC/Secp/` as `VS/`. No statement anywhere in `BtcLean/` or `Verification/`
is an `axiom`; every trusted fact is a field of a hypothesis structure or a
theorem parameter, and the axiom audits (`Tests/AxiomAudit.lean`,
`Verification/Btcd/Audit.lean`) admit only `propext`, `Classical.choice`,
`Quot.sound` and the `bv_decide` certificates.

## The Lean specifications

| Specification | What is proved about it | Evidence beyond proof |
|---|---|---|
| `BtcLean.Sha256.sha256`, `sha256d` (`BtcLean/Crypto/Sha256.lean`) | It is the definition; nothing relates it to another statement of FIPS 180-4. Collision resistance is a consumer hypothesis (`BtcLean/Crypto/Collision.lean`), never an axiom. | FIPS 180-4 and Bitcoin known-answer vectors (`Tests/GoldenVectors.lean`), and every txid and merkle root of the block fixtures. |
| `BtcLean.Sha1.sha1`, `BtcLean.Ripemd160.ripemd160`, `BtcLean.Hash160.hash160` | Output lengths (`sha1_length`, `ripemd160_length`, `hash160_length`). | Published vectors (`Tests/ScriptHashes.lean`). |
| `BtcLean.Secp256k1.taggedHash` | `taggedHash_length`. | BIP340 and BIP341 vectors. |
| Field and curve: `fieldPrime`, `groupOrder`, `Field.*`, `Point.add`, `Point.smul` (`BtcLean/Crypto/Secp256k1/`) | `p` and `n` are prime by kernel-checked Pratt certificates (`fieldPrime_prime`, `groupOrder_prime`). The points on the curve form the elliptic-curve group of mathlib (`Point.toMathlib_add`, `Point.add_assoc`, `Point.add_comm`, `Point.smul_add`, `Point.smul_mul`), `n • G = O` (`Point.smul_groupOrder_generator`), and the curve has exactly `n` points (`natCard_point`). | SEC 2 constants; BIP340 and Wycheproof vectors. |
| Public-key parsing: `liftX`, `parseXOnly`, `parseSec1` | Parsed points are on the curve (`liftX_onCurve`, `parseSec1_onCurve`); `lift_x` is complete (`liftX_of_onCurve`, `liftXWithParity_of_onCurve`). Compressed, uncompressed and hybrid SEC1 encodings round-trip (`parseSec1_serializeCompressed`, `parseSec1_serializeUncompressed`, `parseSec1_serializeHybrid`). | BIP340 and Wycheproof vectors. |
| `Ecdsa.verify`, `verifyLowS`, `verifyEncoded`, `Der.parseLax`, `Der.isStrict` | Range rejections, low-S invariance, BIP66 equivalence (see the Crypto README). Completeness against `Ecdsa.sign` (`Ecdsa.verify_sign`, `verifyLowS_sign`, `verifyEncoded_sign`), and at the byte level with no parsing hypothesis: the strict DER encoder `Der.encode` round-trips through both parsers (`Der.parseLax_encode`, `Der.isStrict_encode`) and `verifyEncoded` accepts it under each SEC1 key encoding (`verifyEncoded_encode_sign_compressed`, `_uncompressed`, `_hybrid`). | All 476 Wycheproof secp256k1 rows under `lake test`; RFC 6979 sign-then-verify (`Tests/SignVerify.lean`). |
| `Schnorr.verify` | Length rejections. Completeness against BIP340 signing (`Schnorr.verify_signWithNonce`, `Schnorr.verify_sign`). | All 19 BIP340 vectors; `Schnorr.sign` reproduces vectors 0 to 3. |
| `Taproot.tweakPubKey`, `Taproot.verifyScriptPath` (`BtcLean/Script/Taproot/`) | `verifyScriptPath_eq_true_iff`; the output key is the tweaked secret key times `G`, so key-path signatures with it verify (`Taproot.verify_signWithNonce_tweakSecKey`), and a key-path spend signed with it passes `scriptCheck` (`scriptCheck_keyPath_tweakSecKey`). A control block built by `Taproot.ControlBlock.build` passes `verifyScriptPath` (`Taproot.ControlBlock.verifyScriptPath_build`), and single-key and `k`-of-`n` tapscript spends signed with the leaf keys pass `scriptCheck` (`scriptCheck_singleKeyTapscript`, `scriptCheck_thresholdTapscript`). | BIP341 wallet vectors (`Tests/Taproot.lean`). |

Soundness of either signature scheme (that no one without the key can make a
signature that verifies) is not stated anywhere.

## The Go functions

"Proved" means the Go body is translated by Goose and a Perennial triple
proves that it returns what the Lean specification returns, under the
hypotheses named in the last column. "Trusted" means the contract is a field
of a hypothesis structure.

### Protocol-level functions

| Go function | Contract the proof uses (file : declaration) | Lean specification | Status |
|---|---|---|---|
| `scriptcrypto.ECDSAPubKeyParses` | `VC/Contracts.lean` : `ECDSAPubKeyParsesContract`, proved as `ScriptCryptoContracts.ecdsaPubKeyParses` (`VS/KeyParse.lean`) | `parseSec1` | Proved, given `ParsePubKeyContract` (below). |
| `scriptcrypto.ECDSAVerifyRS` | `VC/Contracts.lean` : `ECDSAVerifyRSContract`, proved as `ScriptCryptoContracts.ecdsaVerifyRS` (`VS/EcdsaVerifyRS.lean`, from `ecdsaVerifyRSContract_of`) | `ScriptCrypto.ecdsaVerifyRS` (`VC/Spec.lean`), built on `parseSec1` and `Ecdsa.verify` | Proved from the translated btcec/secp256k1 code, given `SecpEcdsaHyps` and `SecpSchnorrHyps` (the byte-point table needs the latter's field contracts). |
| `scriptcrypto.ECDSAVerify` | `wpECDSAVerify` (`VC/Ecdsa.lean`) | `Ecdsa.verifyEncoded false` | Proved, from the body and `ECDSAVerifyRSContract`. |
| `scriptcrypto.ECDSASignatureParses`, `parseDERLax` | `wpECDSASignatureParses` (`VC/Ecdsa.lean`), `wpParseDERLax` (`VC/LaxDer.lean`) | `Der.parseLax` | Proved. |
| `ScalarBelowOrder`, `ScalarInRange`, `normalizeS`, `isHighS` | `wpScalarBelowOrder`, `wpScalarInRange`, `wpNormalizeS`, `wpIsHighS` (`VC/`) | `Ecdsa.normalizeS` and range predicates in `VC/Spec.lean` | Proved. |
| `scriptcrypto.SchnorrPubKeyParse` | `VC/Contracts.lean` : `SchnorrPubKeyParseContract`, proved as `ScriptCryptoContracts.schnorrPubKeyParse` (`VS/Schnorr.lean`) | `parseXOnly` | Proved, given `SecpEcdsaHyps` and `SecpSchnorrHyps`. |
| `scriptcrypto.SchnorrSignatureParse` | `SchnorrSignatureParseContract`, proved as `ScriptCryptoContracts.schnorrSignatureParse` (`VS/Schnorr.lean`) | `schnorrSigParses` (`VC/Spec.lean`) | Proved, same hypotheses. |
| `scriptcrypto.SchnorrVerify` | `SchnorrVerifyContract`, proved as `ScriptCryptoContracts.schnorrVerify` (`VS/Schnorr.lean`) | `Schnorr.verify` (on a 32-byte hash) | Proved, same hypotheses plus `ChainhashTaggedHashContract`. |
| `scriptcrypto.TaprootOutputKey`, `taprootOutputKeyFromTweak` | `TaprootOutputKeyContract`, `TaprootOutputKeyFromTweakContract`, proved as `ScriptCryptoContracts.taprootOutputKey` and `.taprootOutputKeyFromTweak` (`VS/Taproot.lean`); linked to the spec by `tweakOutcome_iff_tweakPubKey` (`VC/Contracts.lean`) | `Taproot.tweakPubKey`, `Taproot.tapTweak` | Proved, given `SecpEcdsaHyps`, `SecpSchnorrHyps`, `SecpTaprootHyps`. |
| `scriptcrypto.TapTweakHash`, `tapLeafHash`, `tapBranchHash` | `wpTapTweakHash` (`VC/Hashes.lean`) and the triples under `Txscript/Taproot/` | `Taproot.tapTweak`, `tapLeafHash`, `tapBranchHash` | Proved. |
| `chainhash.TaggedHash`, `scriptcrypto.TaggedHash` | `ChainhashTaggedHashContract` (`VC/Contracts.lean`), proved by `chainhashTaggedHashContract_of` (`VC/Hash/TaggedHash.lean`) | `taggedHash` | Proved, given the SHA-256 hypotheses. |
| `crypto/sha256.Sum256`, `sha256.New`, `Write`, `Sum` | `Sum256Contract` (`VC/Contracts.lean`), proved by `sum256Contract_of` (`VC/Hash/Sha256.lean`); the digest object by `sha256NewContract_of`, `digestSumNilContract_of` | `Sha256.sha256` | Proved from Go's generic SHA-256, given `GenericSha256Executed` (the generic code runs, not assembly), `Sha256Code` (the translation is the code), and `RecordApprovedSpec` (the FIPS indicator, which Goose cannot translate). |
| `chainhash.DoubleHashH`, `scriptcrypto.Sha256`, `scriptcrypto.Hash256` | `wpDoubleHashH`, `wpSha256`, `wpHash256` (`VC/Hashes.lean`) | `sha256`, `sha256d` | Proved from `Sum256Contract`. |
| `crypto/sha1.Sum`, `scriptcrypto.Sha1` | `Sha1SumContract`, proved as `ScriptCryptoContracts.sha1Sum` (`VC/Hash/Sha1.lean`); `wpSha1` | `Sha1.sha1` | Proved, given `crypto.sha1.Assumptions` (the translation is the code) and `GodebugFips140NotOnly` (`VC/Hash/Fips140.lean`, a process-environment fact). |
| `x/crypto/ripemd160`, `scriptcrypto.Ripemd160` | `Ripemd160Contract`, proved as `ScriptCryptoContracts.ripemd160` (`VC/Hash/Ripemd160.lean`) | `Ripemd160.ripemd160` | Proved, given `Ripemd160Code`. |
| `scriptcrypto.Hash160` | `wpHash160` (`VC/Hashes.lean`) | `Hash160.hash160` | Proved. |

### Trusted secp256k1 operations

These are the leaves the protocol-level proofs above rest on. The Go code is
translated; the contracts are not yet proved of it.

| Go function | Contract (file : structure field) | Lean specification | Status and reason |
|---|---|---|---|
| `secp256k1.ParsePubKey` | `ParsePubKeyContract` (`VS/Arith.lean`), field `parsePubKey` of `SecpEcdsaHyps` (`VS/Hyps.lean`) | `parseSec1` | Trusted: not yet proved. |
| `FieldVal` `SetInt`, `SetBytes`, `IsZero`, `Equals`, `IsGtOrEqPrimeMinusOrder`, `Normalize`, `SquareVal`, `Mul2`, `Add` | fields of `SecpArith` (`VS/Arith.lean`) | `Field.*` on `[0, p)` | Trusted: not yet proved (limb arithmetic). |
| `ModNScalar` `SetBytes`, `SetByteSlice`, `IsZero`, `Mul2`, `PutBytes`, `PutBytesUnchecked` | fields of `SecpArith` | arithmetic modulo `n` | Trusted: not yet proved. |
| `inverseCandidate` (`math/big` helper of the scalar inverse) | `InverseCandidateContract`, field of `SecpArith`; it assumes only that the result is 32 bytes | none (the inverse itself is proved from it) | Trusted: `math/big` is not translated. |
| `ScalarMultNonConst` | `ScalarMultContract`, field `scalarMult` of `SecpGroup` (`VS/Arith.lean`) | `Point.smul` | Trusted: not yet proved. |
| `AddNonConst` (and its in-place form) | `AddNonConstContract`, `AddNonConstInPlaceContract`, fields of `SecpGroup` | `Point.add` | Trusted: not yet proved. |
| `FieldVal` `Mul`, `AddInt`, `Inverse`, `PutBytesUnchecked`, `SetByteSlice`; `ModNScalar.Negate`; `fmt.Errorf`, `fmt.Sprintf` | fields of `SecpSchnorrArith` (`VS/SchnorrArith.lean`) | `Field.*`, scalar negation | Trusted: not yet proved; `fmt` is not translated. |
| `ScalarBaseMultNonConst` | `wpScalarBaseMultNonConst` (`VS/BaseMult.lean`), from the computed table (`VS/Table.lean`) | `Point.smul k G` | Proved. |

Facts about the curve that these proofs once assumed (closure of `add`, the
primality of `p`, the cofactor) are now theorems of `BtcLean`:
`SecpEcdsaHyps.curve` and `SecpSchnorrHyps.facts` derive them from
`Point.add_onCurve`, `fieldPrime_prime`, `Point.smul_groupOrder_of_onCurve`
and `Point.smul_groupOrder_sub`.

### The signature cache

| Go function | Contract | Lean specification | Status |
|---|---|---|---|
| `checkSignature` (`sigvalidate.go`) | `wpCheckSignature_nil` and `wpCheckSignature_of_cache` (`Txscript/Engine/Sig/Go/StdCheckSignature.lean`) | the engine's signature check | Proved, with no cache or given the hypothesis below. |
| `(*SigCache).checkSignature` | `SigCacheMethodContract` (`StdCheckSignature.lean`), carried as `SigDepsResidual.sigCache` and `ExecHyps.sigCache` | returns what verification returns | Trusted: the method is not translated. As stated the contract takes no ownership of the cache, so it cannot be proved of the real code, which may return a cached answer; tracked in issue 34. |

## What remains open

- The trusted secp256k1 field, scalar and group contracts above.
- The signature cache contract (issue 34).
- The SHA-256 execution hypotheses (`GenericSha256Executed`,
  `RecordApprovedSpec`) and the process-environment fact
  `GodebugFips140NotOnly`.
- On the Lean side: any soundness statement for the signature schemes.
- The sign-then-spend theorems are composed with the block's script rule:
  `connectBlockScriptsRule_holds_of_forall_signedInput`
  (`BtcLean/Script/Spend/SignedInput.lean`) shows that a block whose every
  non-coinbase input is `SignedInput` under the flags the rule selects
  passes `connectBlockScriptsRule`. `SignedInput` is the disjunction of the
  hypotheses of the eleven per-input theorems (Taproot key path, single-key
  and k-of-n tapscript, P2PKH, P2WPKH, P2SH-P2WPKH, P2PK, and bare, P2SH,
  P2WSH and P2SH-P2WSH multisig). What is not proved: completeness for any
  other spend shape, so a block with such an input is outside the
  statement; and nothing about the other conjuncts of `BlockConnects`.
