import Txscript.Crypto.Secp.Hyps
import Txscript.Crypto.Secp.SchnorrArith

/-!
  # What the Schnorr leaves rest on

  `SecpSchnorrHyps` is what `SchnorrPubKeyParse`, `SchnorrSignatureParse` and
  `SchnorrVerify` are proved from (`Schnorr.lean`), together with
  `SecpEcdsaHyps` (the field, scalar and group contracts, the key parser,
  `CurveFacts`) and the tagged-hash contract:

  * the translated code is the code that runs: the bodies of the three
    `scriptcrypto` functions and of `ScalarBelowOrder`, of btcec's schnorr
    `ParsePubKey`, `ParseSignature`, `NewSignature`, `signatureError`,
    `SerializePubKey` and `schnorrVerify`, of btcec's
    `ScalarBaseMultNonConst`, `ScalarMultNonConst` and `AddNonConst`
    wrappers, of secp256k1/v4's `isOnCurve`, and the type assumptions of
    btcec's schnorr `Signature`, secp256k1/v4's schnorr `Error` and
    `ErrorKind`, and `chainhash.Hash`, as Goose translates them;
  * the further field, scalar and `fmt` contracts (`SecpSchnorrArith`);
  * not a field: the package state (`scriptcrypto.groupOrder` holds the
    bytes of `n`, `scriptcrypto.errSchnorrSTooBig` holds some value, and
    `chainhash.TagBIP0340Challenge` holds the bytes of `"BIP0340/challenge"`)
    is the package fact `schnorrPkg` at the front of the contracts'
    preconditions (`Init/ScriptPkgs.lean`), since ownership of package
    variables cannot be a closed hypothesis;
  * `SchnorrFacts`, no longer a field: `n⋅P = O` for every point on the
    curve, and `schnorrFacts` proves it from
    `Point.smul_groupOrder_of_onCurve` (issue 21).
-/

namespace Perennial
namespace TxscriptSecp

open Iris Iris.BI
open _root_.BtcLean _root_.BtcLean.Secp256k1
open _root_.BtcLean.Btcd.ScriptCrypto
open github_com.decred.dcrd.dcrec
open github_com.btcsuite.btcd.txscript.v2.internal
open TxscriptCrypto

/-- What the Schnorr leaves are proved from, beside `SecpEcdsaHyps` and the
tagged-hash contract. -/
structure SecpSchnorrHyps [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} (GF : BundledGFunctors) [HeapGS hlc GF] [go.Semantics] : Prop where
  /-- `FieldVal`'s type facts and method bodies. -/
  [fieldVal : secp256k1.v4.FieldVal.TypeAssumptions]
  /-- `ModNScalar`'s type facts and method bodies. -/
  [modNScalar : secp256k1.v4.ModNScalar.TypeAssumptions]
  /-- btcec's schnorr `Signature`: type facts and method bodies (`Verify`). -/
  [signature : github_com.btcsuite.btcd.btcec.v2.schnorr.Signature.TypeAssumptions]
  /-- secp256k1/v4's schnorr `Error`: type facts. -/
  [error : secp256k1.v4.schnorr.Error.TypeAssumptions]
  /-- secp256k1/v4's schnorr `ErrorKind`: type facts. -/
  [errorKind : secp256k1.v4.schnorr.ErrorKind.TypeAssumptions]
  /-- `chainhash.Hash`: type facts. -/
  [hash : github_com.btcsuite.btcd.chainhash.v2.Hash.TypeAssumptions]
  [schnorrPubKeyParse_unfold : FuncUnfold
    scriptcrypto.SchnorrPubKeyParse []
    scriptcrypto.SchnorrPubKeyParse.impl]
  [schnorrSignatureParse_unfold : FuncUnfold
    scriptcrypto.SchnorrSignatureParse []
    scriptcrypto.SchnorrSignatureParse.impl]
  [schnorrVerify_unfold : FuncUnfold
    scriptcrypto.SchnorrVerify []
    scriptcrypto.SchnorrVerify.impl]
  [scalarBelowOrder_unfold : FuncUnfold
    scriptcrypto.ScalarBelowOrder []
    scriptcrypto.ScalarBelowOrder.impl]
  [xParsePubKey_unfold : FuncUnfold github_com.btcsuite.btcd.btcec.v2.schnorr.ParsePubKey []
    github_com.btcsuite.btcd.btcec.v2.schnorr.ParsePubKey.impl]
  [parseSignature_unfold : FuncUnfold github_com.btcsuite.btcd.btcec.v2.schnorr.ParseSignature []
    github_com.btcsuite.btcd.btcec.v2.schnorr.ParseSignature.impl]
  [newSignature_unfold : FuncUnfold github_com.btcsuite.btcd.btcec.v2.schnorr.NewSignature []
    github_com.btcsuite.btcd.btcec.v2.schnorr.NewSignature.impl]
  [signatureError_unfold : FuncUnfold github_com.btcsuite.btcd.btcec.v2.schnorr.signatureError []
    github_com.btcsuite.btcd.btcec.v2.schnorr.signatureError.impl]
  [serializePubKey_unfold : FuncUnfold github_com.btcsuite.btcd.btcec.v2.schnorr.SerializePubKey []
    github_com.btcsuite.btcd.btcec.v2.schnorr.SerializePubKey.impl]
  [schnorrVerifyInner_unfold : FuncUnfold github_com.btcsuite.btcd.btcec.v2.schnorr.schnorrVerify []
    github_com.btcsuite.btcd.btcec.v2.schnorr.schnorrVerify.impl]
  [scalarBaseMult_unfold : FuncUnfold github_com.btcsuite.btcd.btcec.v2.ScalarBaseMultNonConst []
    github_com.btcsuite.btcd.btcec.v2.ScalarBaseMultNonConst.impl]
  [scalarMult_unfold : FuncUnfold github_com.btcsuite.btcd.btcec.v2.ScalarMultNonConst []
    github_com.btcsuite.btcd.btcec.v2.ScalarMultNonConst.impl]
  [addNonConst_unfold : FuncUnfold github_com.btcsuite.btcd.btcec.v2.AddNonConst []
    github_com.btcsuite.btcd.btcec.v2.AddNonConst.impl]
  [isOnCurve_unfold : FuncUnfold secp256k1.v4.isOnCurve [] secp256k1.v4.isOnCurve.impl]
  /-- The further field, scalar and `fmt` operations. -/
  arith : SecpSchnorrArith GF

/-- `n⋅P = O` for every point on the curve: proved in `BtcLean`, not assumed. -/
theorem SecpSchnorrHyps.facts [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics]
    (_ : SecpSchnorrHyps GF) : SchnorrFacts :=
  schnorrFacts

end TxscriptSecp
end Perennial
