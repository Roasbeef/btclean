import Txscript.Engine.Loop.ExecLoop
import Txscript.Engine.Loop.TableProved
import Txscript.Engine.Sig.Go.DepsProved
import Txscript.Engine.StdBytesEqual
import Txscript.Engine.Setup.NewEngineFull
import Txscript.Init.SigDepsResidual
import Txscript.Init.SpendPathPkgs
import Txscript.Init.LittleEndian
import Txscript.Engine.Setup.WitnessProgramContracts
import Txscript.Sighash.Residual
import Txscript.Taproot.StdBytesCompare
import Txscript.Crypto.Hash.Sha256Contracts

/-!
  # The hypotheses of the script-check theorem

  `ExecHyps` gathers what `newEngine_execute` (`ExecTop.lean`) assumes of
  code outside the proved snapshot bodies, and only what has no proof in
  the repository. It holds no package state: package variables hold their
  initialisers' values only after the initialisers have run, so a fact
  about them is an ownership fact, and a closed hypothesis of one is false
  (`Init/ClosedOwnership.lean`). Until this module was changed, the field
  `globals : ⊢ SpendPathGlobals GF state` made `ExecHyps` empty, and every
  theorem assuming it was vacuous (finding 42). The top-level theorems now
  take `SpendPathGlobals GF S` and `ExtraPkgState GF H.freeList` in their
  preconditions, for the values `S` the package initialisation allocates.

  * `sigCache`: the signature cache's method, the one signature contract
    with no proof. `ExecHyps.sigDeps` and `ExecHyps.deps` build
    `Sig.SigDepsResidual` and the full `Sig.SigDeps` for the values `S`,
    with `errors.As`, `checkSignature`, `removeSignature` and
    `calcSignatureHash` proved (the last reads the opcode table from the
    package state `scriptPkgs` in its precondition); `ExecHyps.tapDeps`
    builds `Sig.TapSigDeps`.
  * `cryptoSha`: the cryptographic hypotheses
    (`TxscriptHash.S256Go.ScriptCryptoSha256`): every field of
    `ScriptCryptoResidual` but `Sum256Contract` and
    `ChainhashTaggedHashContract`, and in their place the hypotheses Go's
    generic SHA-256 and `chainhash.TaggedHash` are proved from
    (`Hash/Sha256.lean`, `Hash/Sha256Contracts.lean`: the generic
    implementation is the one executed, the FIPS service indicator, the
    code assumptions, and the translated bodies `taggedHashUnfold` and
    `newHashUnfold`). `ExecHyps.cryptoStd` builds `ScriptCryptoResidual`
    with `Sum256` and `TaggedHash` proved, and `ExecHyps.crypto` the full
    `ScriptCryptoContracts`; `_K`, the tag cache and the RIPEMD-160 tables
    are package facts in the contracts' preconditions.
  * `freeList`, `borrow`, `ret`: the free list's state `freeList`, opaque,
    and its `Borrow` and `Return`, the sighash contracts with no proof,
    stated given the package fact `freeListPkg freeList` (finding 43);
    the top-level theorems take that fact in their precondition, inside
    `ExtraPkgState GF H.freeList`. `ExecHyps.sighashStd` builds
    `TxscriptSighash.SighashResidual` from them, with the SHA-256 digest
    object (`crypto/sha256.New`, `Sum(nil)`) proved from `cryptoSha` and
    `sha256Digest` as the digest predicate; `ExecHyps.sighash` builds the
    full `SighashContracts`, with the `bytes.Buffer` methods, the three
    `standard.go` template tests, the `wire/v2` workers, `binary.Write`,
    `chainhash.DoubleHashRaw` (with `Sum256` proved from `cryptoSha`) and
    `SerializeNoWitness` proved.
  * `ops`, `schnorrPubKey`, `schnorrSig`: the key path's signature-parse
    checks and their agreement with the rule.

  The constructors that need pure facts of the package state take them as
  `TxscriptInit.SpendPathPure S` (the two tweak errors at different
  pointers, the addresses of wire's `littleEndian` and of
  `binary.LittleEndian` not null), which the top-level proofs extract from
  `SpendPathGlobals` inside the logic (`spendPathPure_of`).
  `ExecHyps.taproot` builds the full `TaprootVerifyContracts`, with
  `bytes.Compare`, the control-block constants and the leaf-version byte
  proved. The `bytes.Equal` contract, `getStack` and
  `wire.VarIntSerializeSize` are proved from their translated bodies, and
  `LockTimeThreshold` is a translated constant; none is a field.

  Checked claims:
  * `ExecHyps.cryptoStd`: `ScriptCryptoResidual` from `cryptoSha`, with
    `Sum256Contract` and `ChainhashTaggedHashContract` proved
    (`ScriptCryptoSha256.residual`).
  * `ExecHyps.sighashStd_digest`: the digest predicate of
    `ExecHyps.sighashStd` is `sha256Digest`.
  * `ExecHyps.crypto`: the full `ScriptCryptoContracts`.
  * `ExecHyps.witnessGlobals`: `SpendPathGlobals GF S` and `freeListPkg H.freeList` give
    `Setup.ownWitnessGlobals` at the address of `opcodeArray` and the tag
    slices of `S`, for `taproot`, `deps` and `tapDeps` (`ExecHyps.ctx`).
  * `ownWitnessGlobals_sig`, `ownWitnessGlobals_tap`: the witness-program
    globals give the signature and Taproot sighash globals.
  * `ExecHyps.handlerCtx_of`: `SpendPathGlobals GF S` and `ExtraPkgState GF H.freeList`
    give `handlerCtx` of the extras whose package context is `H.ctx S hp`.

  The module also fixes a structure and the constructors `ExecHyps.sigDeps`,
  `deps`, `tapDeps`, `sighash`, `taproot`, `ctx`.
-/

set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd

namespace TxscriptEngine
namespace Exec

section
variable [GooseExts]
variable [GooseSemantics]
variable [GooseInterp]
variable [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable {FL : IProp GF}
variable [bytes.Buffer.TypeAssumptions]
variable [bytes.readOp.TypeAssumptions]
variable [encoding.binary.littleEndian.TypeAssumptions]
variable [encoding.binary.ByteOrder.TypeAssumptions]
variable [io.Writer.TypeAssumptions]
variable [hash.Hash.TypeAssumptions]
variable [FuncUnfold chainhash.v2.DoubleHashH [] chainhash.v2.DoubleHashH.impl]
variable [FuncUnfold txscript.v2.MakeScriptNum [] txscript.v2.MakeScriptNum.impl]
variable [FuncUnfold txscript.v2.WithAnnex [] txscript.v2.WithAnnex.impl]
variable [FuncUnfold txscript.v2.WithBaseTapscriptVersion []
  txscript.v2.WithBaseTapscriptVersion.impl]
variable [FuncUnfold txscript.v2.abstractVerify [] txscript.v2.abstractVerify.impl]
variable [FuncUnfold txscript.v2.asBool [] txscript.v2.asBool.impl]
variable [FuncUnfold txscript.v2.calcTaprootSignatureHashRaw []
  txscript.v2.calcTaprootSignatureHashRaw.impl]
variable [FuncUnfold txscript.v2.checkMinimalDataEncoding []
  txscript.v2.checkMinimalDataEncoding.impl]
variable [FuncUnfold txscript.v2.defaultTaprootSighashOptions []
  txscript.v2.defaultTaprootSighashOptions.impl]
variable [FuncUnfold txscript.v2.fromBool [] txscript.v2.fromBool.impl]
variable [FuncUnfold txscript.v2.internal.scriptcrypto.ECDSASignatureParses []
  txscript.v2.internal.scriptcrypto.ECDSASignatureParses.impl]
variable [FuncUnfold txscript.v2.internal.scriptcrypto.ECDSAVerify []
  txscript.v2.internal.scriptcrypto.ECDSAVerify.impl]
variable [FuncUnfold txscript.v2.internal.scriptcrypto.Hash160 []
  txscript.v2.internal.scriptcrypto.Hash160.impl]
variable [FuncUnfold txscript.v2.internal.scriptcrypto.Hash256 []
  txscript.v2.internal.scriptcrypto.Hash256.impl]
variable [FuncUnfold txscript.v2.internal.scriptcrypto.ScalarBelowOrder []
  txscript.v2.internal.scriptcrypto.ScalarBelowOrder.impl]
variable [FuncUnfold txscript.v2.internal.scriptcrypto.ScalarInRange []
  txscript.v2.internal.scriptcrypto.ScalarInRange.impl]
variable [FuncUnfold txscript.v2.internal.scriptcrypto.Sha1 []
  txscript.v2.internal.scriptcrypto.Sha1.impl]
variable [FuncUnfold txscript.v2.internal.scriptcrypto.Sha256 []
  txscript.v2.internal.scriptcrypto.Sha256.impl]
variable [FuncUnfold txscript.v2.internal.scriptcrypto.normalizeS []
  txscript.v2.internal.scriptcrypto.normalizeS.impl]
variable [FuncUnfold txscript.v2.internal.scriptcrypto.parseDERLax []
  txscript.v2.internal.scriptcrypto.parseDERLax.impl]
variable [FuncUnfold txscript.v2.isCompressedPubKey [] txscript.v2.isCompressedPubKey.impl]
variable [FuncUnfold txscript.v2.isHighS [] txscript.v2.isHighS.impl]
variable [FuncUnfold txscript.v2.isValidTaprootSigHash [] txscript.v2.isValidTaprootSigHash.impl]
variable [FuncUnfold txscript.v2.newBaseSigVerifier [] txscript.v2.newBaseSigVerifier.impl]
variable [FuncUnfold txscript.v2.opcode0NotEqual [] txscript.v2.opcode0NotEqual.impl]
variable [FuncUnfold txscript.v2.opcode1Add [] txscript.v2.opcode1Add.impl]
variable [FuncUnfold txscript.v2.opcode1Negate [] txscript.v2.opcode1Negate.impl]
variable [FuncUnfold txscript.v2.opcode1Sub [] txscript.v2.opcode1Sub.impl]
variable [FuncUnfold txscript.v2.opcode2Drop [] txscript.v2.opcode2Drop.impl]
variable [FuncUnfold txscript.v2.opcode2Dup [] txscript.v2.opcode2Dup.impl]
variable [FuncUnfold txscript.v2.opcode2Over [] txscript.v2.opcode2Over.impl]
variable [FuncUnfold txscript.v2.opcode2Rot [] txscript.v2.opcode2Rot.impl]
variable [FuncUnfold txscript.v2.opcode2Swap [] txscript.v2.opcode2Swap.impl]
variable [FuncUnfold txscript.v2.opcode3Dup [] txscript.v2.opcode3Dup.impl]
variable [FuncUnfold txscript.v2.opcodeAbs [] txscript.v2.opcodeAbs.impl]
variable [FuncUnfold txscript.v2.opcodeAdd [] txscript.v2.opcodeAdd.impl]
variable [FuncUnfold txscript.v2.opcodeBoolAnd [] txscript.v2.opcodeBoolAnd.impl]
variable [FuncUnfold txscript.v2.opcodeBoolOr [] txscript.v2.opcodeBoolOr.impl]
variable [FuncUnfold txscript.v2.opcodeCheckLockTimeVerify []
  txscript.v2.opcodeCheckLockTimeVerify.impl]
variable [FuncUnfold txscript.v2.opcodeCheckSequenceVerify []
  txscript.v2.opcodeCheckSequenceVerify.impl]
variable [FuncUnfold txscript.v2.opcodeCodeSeparator [] txscript.v2.opcodeCodeSeparator.impl]
variable [FuncUnfold txscript.v2.opcodeDepth [] txscript.v2.opcodeDepth.impl]
variable [FuncUnfold txscript.v2.opcodeDisabled [] txscript.v2.opcodeDisabled.impl]
variable [FuncUnfold txscript.v2.opcodeDrop [] txscript.v2.opcodeDrop.impl]
variable [FuncUnfold txscript.v2.opcodeDup [] txscript.v2.opcodeDup.impl]
variable [FuncUnfold txscript.v2.opcodeElse [] txscript.v2.opcodeElse.impl]
variable [FuncUnfold txscript.v2.opcodeEndif [] txscript.v2.opcodeEndif.impl]
variable [FuncUnfold txscript.v2.opcodeEqual [] txscript.v2.opcodeEqual.impl]
variable [FuncUnfold txscript.v2.opcodeEqualVerify [] txscript.v2.opcodeEqualVerify.impl]
variable [FuncUnfold txscript.v2.opcodeFalse [] txscript.v2.opcodeFalse.impl]
variable [FuncUnfold txscript.v2.opcodeFromAltStack [] txscript.v2.opcodeFromAltStack.impl]
variable [FuncUnfold txscript.v2.opcodeGreaterThan [] txscript.v2.opcodeGreaterThan.impl]
variable [FuncUnfold txscript.v2.opcodeGreaterThanOrEqual []
  txscript.v2.opcodeGreaterThanOrEqual.impl]
variable [FuncUnfold txscript.v2.opcodeHash160 [] txscript.v2.opcodeHash160.impl]
variable [FuncUnfold txscript.v2.opcodeHash256 [] txscript.v2.opcodeHash256.impl]
variable [FuncUnfold txscript.v2.opcodeIf [] txscript.v2.opcodeIf.impl]
variable [FuncUnfold txscript.v2.opcodeIfDup [] txscript.v2.opcodeIfDup.impl]
variable [FuncUnfold txscript.v2.opcodeInvalid [] txscript.v2.opcodeInvalid.impl]
variable [FuncUnfold txscript.v2.opcodeLessThan [] txscript.v2.opcodeLessThan.impl]
variable [FuncUnfold txscript.v2.opcodeLessThanOrEqual [] txscript.v2.opcodeLessThanOrEqual.impl]
variable [FuncUnfold txscript.v2.opcodeMax [] txscript.v2.opcodeMax.impl]
variable [FuncUnfold txscript.v2.opcodeMin [] txscript.v2.opcodeMin.impl]
variable [FuncUnfold txscript.v2.opcodeN [] txscript.v2.opcodeN.impl]
variable [FuncUnfold txscript.v2.opcodeNegate [] txscript.v2.opcodeNegate.impl]
variable [FuncUnfold txscript.v2.opcodeNip [] txscript.v2.opcodeNip.impl]
variable [FuncUnfold txscript.v2.opcodeNop [] txscript.v2.opcodeNop.impl]
variable [FuncUnfold txscript.v2.opcodeNot [] txscript.v2.opcodeNot.impl]
variable [FuncUnfold txscript.v2.opcodeNotIf [] txscript.v2.opcodeNotIf.impl]
variable [FuncUnfold txscript.v2.opcodeNumEqual [] txscript.v2.opcodeNumEqual.impl]
variable [FuncUnfold txscript.v2.opcodeNumEqualVerify [] txscript.v2.opcodeNumEqualVerify.impl]
variable [FuncUnfold txscript.v2.opcodeNumNotEqual [] txscript.v2.opcodeNumNotEqual.impl]
variable [FuncUnfold txscript.v2.opcodeOver [] txscript.v2.opcodeOver.impl]
variable [FuncUnfold txscript.v2.opcodePick [] txscript.v2.opcodePick.impl]
variable [FuncUnfold txscript.v2.opcodePushData [] txscript.v2.opcodePushData.impl]
variable [FuncUnfold txscript.v2.opcodeReserved [] txscript.v2.opcodeReserved.impl]
variable [FuncUnfold txscript.v2.opcodeReturn [] txscript.v2.opcodeReturn.impl]
variable [FuncUnfold txscript.v2.opcodeRipemd160 [] txscript.v2.opcodeRipemd160.impl]
variable [FuncUnfold txscript.v2.opcodeRoll [] txscript.v2.opcodeRoll.impl]
variable [FuncUnfold txscript.v2.opcodeRot [] txscript.v2.opcodeRot.impl]
variable [FuncUnfold txscript.v2.opcodeSha1 [] txscript.v2.opcodeSha1.impl]
variable [FuncUnfold txscript.v2.opcodeSha256 [] txscript.v2.opcodeSha256.impl]
variable [FuncUnfold txscript.v2.opcodeSize [] txscript.v2.opcodeSize.impl]
variable [FuncUnfold txscript.v2.opcodeSub [] txscript.v2.opcodeSub.impl]
variable [FuncUnfold txscript.v2.opcodeSwap [] txscript.v2.opcodeSwap.impl]
variable [FuncUnfold txscript.v2.opcodeToAltStack [] txscript.v2.opcodeToAltStack.impl]
variable [FuncUnfold txscript.v2.opcodeTuck [] txscript.v2.opcodeTuck.impl]
variable [FuncUnfold txscript.v2.opcodeVerify [] txscript.v2.opcodeVerify.impl]
variable [FuncUnfold txscript.v2.opcodeWithin [] txscript.v2.opcodeWithin.impl]
variable [FuncUnfold txscript.v2.parseBaseSigAndPubkey [] txscript.v2.parseBaseSigAndPubkey.impl]
variable [FuncUnfold txscript.v2.parseBaseSigVerifier [] txscript.v2.parseBaseSigVerifier.impl]
variable [FuncUnfold txscript.v2.popIfBool [] txscript.v2.popIfBool.impl]
variable [FuncUnfold txscript.v2.scriptError [] txscript.v2.scriptError.impl]
variable [FuncUnfold txscript.v2.verifyLockTime [] txscript.v2.verifyLockTime.impl]
variable [FuncUnfold txscript.v2.verifySigCheck [] txscript.v2.verifySigCheck.impl]
variable [FuncUnfold wire.v2.WriteOutPoint [] wire.v2.WriteOutPoint.impl]
variable [FuncUnfold wire.v2.WriteTxOut [] wire.v2.WriteTxOut.impl]
variable [chainhash.v2.Hash.TypeAssumptions]
variable [txscript.v2.Engine.TypeAssumptions]
variable [txscript.v2.Error.TypeAssumptions]
variable [txscript.v2.ErrorCode.TypeAssumptions]
variable [txscript.v2.ScriptFlags.TypeAssumptions]
variable [txscript.v2.SegwitSigHashMidstate.TypeAssumptions]
variable [txscript.v2.SigHashType.TypeAssumptions]
variable [txscript.v2.TaprootSigHashMidState.TypeAssumptions]
variable [txscript.v2.TaprootSigHashOption.TypeAssumptions]
variable [txscript.v2.TxSigHashes.TypeAssumptions]
variable [txscript.v2.baseSigVerifier.TypeAssumptions]
variable [txscript.v2.internal.scriptcrypto.laxSignature.TypeAssumptions]
variable [txscript.v2.opcode.TypeAssumptions]
variable [txscript.v2.parsedSigInfo.TypeAssumptions]
variable [txscript.v2.scriptNum.TypeAssumptions]
variable [txscript.v2.sigCheck.TypeAssumptions]
variable [txscript.v2.sigCheckKind.TypeAssumptions]
variable [txscript.v2.sigHashExtFlag.TypeAssumptions]
variable [txscript.v2.sigVerifier.TypeAssumptions]
variable [txscript.v2.sigVerifierKind.TypeAssumptions]
variable [txscript.v2.stack.TypeAssumptions]
variable [txscript.v2.taprootExecutionCtx.TypeAssumptions]
variable [txscript.v2.taprootSigHashOptions.TypeAssumptions]
variable [txscript.v2.taprootSigVerifier.TypeAssumptions]
variable [txscript.v2.verifyResult.TypeAssumptions]
variable [wire.v2.MsgTx.TypeAssumptions]
variable [wire.v2.OutPoint.TypeAssumptions]
variable [wire.v2.TxIn.TypeAssumptions]
variable [wire.v2.TxOut.TypeAssumptions]
variable [wire.v2.TxWitness.TypeAssumptions]
variable [FuncUnfold txscript.v2.opcodeCheckSig [] txscript.v2.opcodeCheckSig.impl]
variable [FuncUnfold txscript.v2.opcodeCheckSigVerify [] txscript.v2.opcodeCheckSigVerify.impl]
variable [FuncUnfold txscript.v2.opcodeCheckMultiSig [] txscript.v2.opcodeCheckMultiSig.impl]
variable [FuncUnfold txscript.v2.opcodeCheckMultiSigVerify []
  txscript.v2.opcodeCheckMultiSigVerify.impl]
variable [FuncUnfold txscript.v2.opcodeCheckSigAdd [] txscript.v2.opcodeCheckSigAdd.impl]
variable [FuncUnfold txscript.v2.newBaseSegwitSigVerifier []
  txscript.v2.newBaseSegwitSigVerifier.impl]
variable [FuncUnfold wire.v2.WriteVarBytes [] wire.v2.WriteVarBytes.impl]
variable [FuncUnfold chainhash.v2.HashB [] chainhash.v2.HashB.impl]
variable [FuncUnfold txscript.v2.parseTaprootSigAndPubKey []
  txscript.v2.parseTaprootSigAndPubKey.impl]
variable [FuncUnfold txscript.v2.newTaprootSigVerifier [] txscript.v2.newTaprootSigVerifier.impl]
variable [FuncUnfold txscript.v2.newBaseTapscriptSigVerifier []
  txscript.v2.newBaseTapscriptSigVerifier.impl]
variable [FuncUnfold txscript.v2.removeSignature [] txscript.v2.removeSignature.impl]
variable [FuncUnfold txscript.v2.findAndDelete [] txscript.v2.findAndDelete.impl]
variable [FuncUnfold txscript.v2.scriptOpEnd [] txscript.v2.scriptOpEnd.impl]
variable [FuncUnfold txscript.v2.pushEncoding [] txscript.v2.pushEncoding.impl]
variable [FuncUnfold txscript.v2.calcSignatureHash [] txscript.v2.calcSignatureHash.impl]
variable [FuncUnfold txscript.v2.shallowCopyTx [] txscript.v2.shallowCopyTx.impl]
variable [FuncUnfold txscript.v2.removeOpcodeRaw [] txscript.v2.removeOpcodeRaw.impl]
variable [FuncUnfold txscript.v2.MakeScriptTokenizer [] txscript.v2.MakeScriptTokenizer.impl]
variable [FuncUnfold txscript.v2.calcWitnessSignatureHashRaw []
  txscript.v2.calcWitnessSignatureHashRaw.impl]
variable [FuncUnfold txscript.v2.newTxSigHashes [] txscript.v2.newTxSigHashes.impl]
variable [FuncUnfold txscript.v2.IsPayToTaproot [] txscript.v2.IsPayToTaproot.impl]
variable [FuncUnfold txscript.v2.calcHashPrevOuts [] txscript.v2.calcHashPrevOuts.impl]
variable [FuncUnfold txscript.v2.calcHashSequence [] txscript.v2.calcHashSequence.impl]
variable [FuncUnfold txscript.v2.calcHashOutputs [] txscript.v2.calcHashOutputs.impl]
variable [FuncUnfold txscript.v2.calcHashInputAmounts [] txscript.v2.calcHashInputAmounts.impl]
variable [FuncUnfold txscript.v2.prevOutsResolved [] txscript.v2.prevOutsResolved.impl]
variable [FuncUnfold txscript.v2.calcHashInputScripts [] txscript.v2.calcHashInputScripts.impl]
variable [FuncUnfold chainhash.v2.HashH [] chainhash.v2.HashH.impl]
variable [FuncUnfold chainhash.v2.DoubleHashRaw [] chainhash.v2.DoubleHashRaw.impl]
variable [txscript.v2.PrevOutputFetcher.TypeAssumptions]
variable [txscript.v2.ScriptTokenizer.TypeAssumptions]
variable [FuncUnfold txscript.v2.NewEngine [] txscript.v2.NewEngine.impl]
variable [FuncUnfold txscript.v2.IsPushOnlyScript [] txscript.v2.IsPushOnlyScript.impl]
variable [FuncUnfold txscript.v2.checkScriptParses [] txscript.v2.checkScriptParses.impl]
variable [txscript.v2.ScriptBuilder.TypeAssumptions]
variable [txscript.v2.ScriptBuilderOpt.TypeAssumptions]
variable [FuncUnfold txscript.v2.canonicalDataPushScript []
  txscript.v2.canonicalDataPushScript.impl]
variable [FuncUnfold txscript.v2.finalOpcodeData [] txscript.v2.finalOpcodeData.impl]
variable [FuncUnfold txscript.v2.IsWitnessProgram [] txscript.v2.IsWitnessProgram.impl]
variable [FuncUnfold txscript.v2.ExtractWitnessProgramInfo []
  txscript.v2.ExtractWitnessProgramInfo.impl]
variable [txscript.v2.StepInfo.TypeAssumptions]
variable [FuncUnfold txscript.v2.isOpcodeDisabled [] txscript.v2.isOpcodeDisabled.impl]
variable [FuncUnfold txscript.v2.isOpcodeAlwaysIllegal [] txscript.v2.isOpcodeAlwaysIllegal.impl]
variable [FuncUnfold txscript.v2.isOpcodeConditional [] txscript.v2.isOpcodeConditional.impl]
variable [FuncUnfold txscript.v2.setStack [] txscript.v2.setStack.impl]
variable [FuncUnfold bytes.Equal [] bytes.Equal.impl]
variable [FuncUnfold txscript.v2.isScriptHashScript [] txscript.v2.isScriptHashScript.impl]
variable [FuncUnfold txscript.v2.extractScriptHash [] txscript.v2.extractScriptHash.impl]
variable [FuncUnfold txscript.v2.isWitnessProgramScript [] txscript.v2.isWitnessProgramScript.impl]
variable [FuncUnfold txscript.v2.extractWitnessProgramInfo []
  txscript.v2.extractWitnessProgramInfo.impl]
variable [FuncUnfold txscript.v2.IsSmallInt [] txscript.v2.IsSmallInt.impl]
variable [FuncUnfold txscript.v2.AsSmallInt [] txscript.v2.AsSmallInt.impl]
variable [errors.errorString.TypeAssumptions]
variable [FuncUnfold errors.asAssign [] errors.asAssign.impl]
variable [FuncUnfold errors.asWalk [] errors.asWalk.impl]
variable [FuncUnfold errors.As [] errors.As.impl]
variable [FuncUnfold txscript.v2.checkSignature [] txscript.v2.checkSignature.impl]
variable [FuncUnfold bytes.growSlice [] bytes.growSlice.impl]
variable [FuncUnfold bytes.Compare [] bytes.Compare.impl]
variable [FuncUnfold txscript.v2.isWitnessPubKeyHashScript []
  txscript.v2.isWitnessPubKeyHashScript.impl]
variable [FuncUnfold txscript.v2.extractWitnessPubKeyHash []
  txscript.v2.extractWitnessPubKeyHash.impl]
variable [FuncUnfold txscript.v2.isWitnessTaprootScript []
  txscript.v2.isWitnessTaprootScript.impl]
variable [FuncUnfold txscript.v2.extractWitnessV1KeyBytes []
  txscript.v2.extractWitnessV1KeyBytes.impl]
variable [FuncUnfold wire.v2.WriteVarIntBuf [] wire.v2.WriteVarIntBuf.impl]
variable [FuncUnfold wire.v2.WriteVarBytesBuf [] wire.v2.WriteVarBytesBuf.impl]
variable [FuncUnfold wire.v2.writeOutPointBuf [] wire.v2.writeOutPointBuf.impl]
variable [FuncUnfold wire.v2.WriteTxOutBuf [] wire.v2.WriteTxOutBuf.impl]
variable [FuncUnfold encoding.binary.Write [] encoding.binary.Write.impl]
variable [FuncUnfold encoding.binary.intDataSize [] encoding.binary.intDataSize.impl]
variable [FuncUnfold encoding.binary.encodeFast [] encoding.binary.encodeFast.impl]
variable [FuncUnfold wire.v2.writeTxInBuf [] wire.v2.writeTxInBuf.impl]
variable [wire.v2.MessageEncoding.TypeAssumptions]

variable (GF) in
/-- The hypotheses of `newEngine_execute` (module header). -/
structure ExecHyps where
  /-- The signature cache's method returns what `verifySigCheck` returns. -/
  sigCache : Sig.SigCacheMethodContract (GF := GF)
  /-- The cryptographic hypotheses, with `crypto/sha256.Sum256` and `chainhash.TaggedHash`
  proved from Go's generic SHA-256 and the hypotheses of `ScriptCryptoSha256`
  (`ExecHyps.cryptoStd`). -/
  cryptoSha : TxscriptHash.S256Go.ScriptCryptoSha256 GF
  /-- The state of `wire`'s scratch-buffer free list, whose package fact
  `TxscriptSighash.freeListPkg freeList` the free-list contracts take; opaque. -/
  freeList : IProp GF
  /-- `wire.binaryFreeList.Borrow`, given `freeListPkg freeList`, a sighash contract with no
  proof. -/
  borrow : TxscriptSighash.BorrowContract GF freeList
  /-- `wire.binaryFreeList.Return`, given `freeListPkg freeList`, a sighash contract with no
  proof. -/
  ret : TxscriptSighash.ReturnContract GF freeList
  /-- The key path's signature-parse checks. -/
  ops : Sig.SigOps
  /-- The x-only key parse check is the rule's. -/
  schnorrPubKey : ∀ pk, ops.schnorrPubKeyParses pk =
    (_root_.BtcLean.Secp256k1.parseXOnly pk).isSome
  /-- The signature parse check is the rule's. -/
  schnorrSig : ops.schnorrSignatureParses = _root_.BtcLean.Btcd.ScriptCrypto.schnorrSigParses

/-- The cryptographic contracts but `Fips140OnlyOffContract`, with `crypto/sha256.Sum256` and
`chainhash.TaggedHash` proved from `cryptoSha` (`TxscriptHash.S256Go.ScriptCryptoSha256.residual`).
-/
theorem ExecHyps.cryptoStd (H : ExecHyps GF) : TxscriptCrypto.ScriptCryptoResidual GF :=
  H.cryptoSha.residual

/-- The residual sighash contracts: the SHA-256 digest object's `New` and `Sum(nil)` proved from
`cryptoSha` (`TxscriptHash.S256Go.sha256NewContract_of`, `digestSumNilContract_of`) for the
digest predicate `sha256Digest`, and the free list from `borrow` and `ret`. -/
noncomputable def ExecHyps.sighashStd (H : ExecHyps GF) : TxscriptSighash.SighashResidual GF where
  digest := TxscriptHash.S256Go.sha256Digest
  sha256New := TxscriptHash.S256Go.sha256NewContract_of H.cryptoSha.sha256Code
    H.cryptoSha.sha256Generic
  digestSumNil := TxscriptHash.S256Go.digestSumNilContract_of H.cryptoSha.sha256Code
    H.cryptoSha.sha256Generic H.cryptoSha.recordApproved
  freeList := H.freeList
  borrow := H.borrow
  ret := H.ret

/-- The digest predicate of the residual sighash contracts is the concrete state of a Go SHA-256
digest, `sha256Digest`. -/
theorem ExecHyps.sighashStd_digest (H : ExecHyps GF) :
    H.sighashStd.digest = TxscriptHash.S256Go.sha256Digest := rfl

/-- The cryptographic contracts (`ScriptCryptoResidual.contracts`). -/
theorem ExecHyps.crypto (H : ExecHyps GF) : TxscriptCrypto.ScriptCryptoContracts GF :=
  H.cryptoStd.contracts

/-- The residual signature dependencies for the values `S` the package initialisation
allocates, with the address of `binary.LittleEndian` not null (`SpendPathPure`). -/
noncomputable def ExecHyps.sigDeps (H : ExecHyps GF) (S : TxscriptInit.SpendPathState)
    (hp : TxscriptInit.SpendPathPure S) : Sig.SigDepsResidual GF where
  ecdsaErrPtr := S.ecdsa
  le := zero_val encoding.binary.littleEndian
  errIdx := TxscriptInit.errOf S.inputIndex
  leAddr := hp.2.2
  sigCache := H.sigCache

/-- The sighash contracts, with the `bytes.Buffer` methods, the
`standard.go` tests and the `wire/v2` workers proved
(`TxscriptSighash.SighashResidual.contracts`), given that the address of wire's
`littleEndian` is not null. -/
noncomputable abbrev ExecHyps.sighash (H : ExecHyps GF) (S : TxscriptInit.SpendPathState)
    (hp : TxscriptInit.SpendPathPure S) : TxscriptSighash.SighashContracts GF H.freeList :=
  H.sighashStd.contracts H.cryptoStd.sum256 hp.2.1

/-- The signature handlers' dependencies, with `errors.As` and
`checkSignature` proved (`Sig.SigDepsResidual.deps`), and `removeSignature`
and `calcSignatureHash` from their proved triples
(`Sig.removeSignatureSpec_of`, `Sig.calcSignatureHashSpec_of`). -/
noncomputable abbrev ExecHyps.deps (H : ExecHyps GF) (S : TxscriptInit.SpendPathState)
    (hp : TxscriptInit.SpendPathPure S) : Sig.SigDeps GF H.freeList :=
  (H.sigDeps S hp).deps (Sig.removeSignatureSpec_of bytesEqualContract_proved)
    (Sig.calcSignatureHashSpec_of (H.sighash S hp)
      (TxscriptInit.littleEndianUint16Spec_of_ne_null hp.2.2)
      (TxscriptInit.littleEndianUint32Spec_of_ne_null hp.2.2)
      (zero_val encoding.binary.littleEndian)
      (TxscriptInit.littleEndian_global _ hp.2.2))

/-- The tapscript signature dependencies: the three errors are `errors.New` values, so not
nil. -/
noncomputable def ExecHyps.tapDeps (H : ExecHyps GF) (S : TxscriptInit.SpendPathState)
    (hp : TxscriptInit.SpendPathPure S) : Sig.TapSigDeps GF (H.deps S hp) where
  errType := TxscriptInit.errOf S.taprootType
  errSingle := TxscriptInit.errOf S.single
  stag := S.tagSighash
  errType_ne_nil := Sig.errorString_ne_nil _
  errSingle_ne_nil := Sig.errorString_ne_nil _
  errIdx_ne_nil := Sig.errorString_ne_nil _

/-- The Taproot verification contracts, with `bytes.Compare`, the
control-block constants and the leaf-version byte proved
(`TxscriptTaproot.TaprootVerifyContracts.ofSnapshotStd`), and the tweak
errors the two `errors.New` values at different pointers. -/
noncomputable abbrev ExecHyps.taproot (S : TxscriptInit.SpendPathState)
    (hp : TxscriptInit.SpendPathPure S) : TxscriptTaproot.TaprootVerifyContracts GF :=
  TxscriptTaproot.TaprootVerifyContracts.ofSnapshotStd (TxscriptInit.errOf S.tweak)
    (TxscriptInit.errOf S.infinity) ⟨_, _, _, hp.1, rfl, rfl⟩

/-- The package context the handlers read beside `scriptPkgs`: the witness-program globals
(`Setup.ownWitnessGlobals`) at the address of `opcodeArray` and the tag slices of `S`. -/
noncomputable abbrev ExecHyps.ctx (H : ExecHyps GF) (S : TxscriptInit.SpendPathState)
    (hp : TxscriptInit.SpendPathPure S) : IProp GF :=
  Setup.ownWitnessGlobals (globalAddr txscript.v2.opcodeArray) S.tagLeaf S.tagBranch
    (ExecHyps.taproot S hp) (H.deps S hp) (H.tapDeps S hp)

/-- **The witness-program globals from the package state.** `SpendPathGlobals GF S` and the free
list's package fact `freeListPkg H.freeList` give
`Setup.ownWitnessGlobals` at the address of `opcodeArray` and the tag slices of `S`, for
`ExecHyps.taproot`, `H.deps` and `H.tapDeps`: the opcode and OP_SUCCESS tables, the TapLeaf and
TapBranch tags, the two tweak errors and the signature and Taproot sighash globals. -/
theorem ExecHyps.witnessGlobals (H : ExecHyps GF) (S : TxscriptInit.SpendPathState)
    (hp : TxscriptInit.SpendPathPure S) :
    TxscriptInit.SpendPathGlobals GF S ∗ TxscriptSighash.freeListPkg H.freeList ⊢
      H.ctx S hp := by
  have e1 : (ExecHyps.taproot (GF := GF) S hp).tweakError = TxscriptInit.errOf S.tweak := rfl
  have e2 : (ExecHyps.taproot (GF := GF) S hp).infinityError = TxscriptInit.errOf S.infinity :=
    rfl
  have e3 : (H.deps S hp).ecdsaErr = Sig.ecdsaErrOf S.ecdsa := rfl
  have e4 : (H.deps S hp).le = zero_val encoding.binary.littleEndian := rfl
  have e5 : (H.deps S hp).errIdx = TxscriptInit.errOf S.inputIndex := rfl
  have e6 : (H.tapDeps S hp).errType = TxscriptInit.errOf S.taprootType := rfl
  have e7 : (H.tapDeps S hp).errSingle = TxscriptInit.errOf S.single := rfl
  have e8 : (H.tapDeps S hp).stag = S.tagSighash := rfl
  unfold ExecHyps.ctx Setup.ownWitnessGlobals
  rw [e1, e2, e3, e4, e5, e6, e7, e8]
  iintro ⟨#HG, #Hfl⟩
  ihave #Hw := TxscriptInit.SpendPathGlobals.witness (GF := GF) S $$ HG
  ihave #Hs := TxscriptInit.SpendPathGlobals.sig (GF := GF) S H.freeList $$ [HG Hfl]
  · iframe HG Hfl
  ihave #Hta := TxscriptInit.SpendPathGlobals.tap (GF := GF) S $$ HG
  icases Hw with ⟨#Ht, #Hsu, #HL, #HsL, #HB, #HsB, #Htw, #Hin⟩
  iframe Ht Hsu HL HsL HB HsB Htw Hin Hs Hta

/-- The witness-program globals give the signature handlers' package variables. -/
theorem ownWitnessGlobals_sig (tbl : Loc) (stagL stagB : GoSlice)
    (T : TxscriptTaproot.TaprootVerifyContracts GF) (D : Sig.SigDeps GF FL)
    (TD : Sig.TapSigDeps GF D) :
    Setup.ownWitnessGlobals tbl stagL stagB T D TD ⊢
      Sig.ownSigGlobals GF D.ecdsaErr D.le D.errIdx FL := by
  unfold Setup.ownWitnessGlobals
  iintro #⟨-, -, -, -, -, -, -, -, H, -⟩
  iexact H

/-- The witness-program globals give the Taproot sighash's package variables. -/
theorem ownWitnessGlobals_tap (tbl : Loc) (stagL stagB : GoSlice)
    (T : TxscriptTaproot.TaprootVerifyContracts GF) (D : Sig.SigDeps GF FL)
    (TD : Sig.TapSigDeps GF D) :
    Setup.ownWitnessGlobals tbl stagL stagB T D TD ⊢
      Sig.ownTapGlobals GF TD.errType TD.errSingle TD.stag := by
  unfold Setup.ownWitnessGlobals
  iintro #⟨-, -, -, -, -, -, -, -, -, H⟩
  iexact H

/-- **The handlers' package context from the package state.** `SpendPathGlobals GF S` and
`ExtraPkgState GF H.freeList` give `handlerCtx` of the extras whose context is `H.ctx S hp`. -/
theorem ExecHyps.handlerCtx_of (H : ExecHyps GF) (S : TxscriptInit.SpendPathState)
    (hp : TxscriptInit.SpendPathPure S) (sc : _root_.BtcLean.Script.SpendContext) :
    TxscriptInit.SpendPathGlobals GF S ∗ TxscriptInit.ExtraPkgState GF H.freeList ⊢
      handlerCtx (Setup.extrasRep GF sc (H.ctx S hp)) := by
  change _ ⊢ pkgFact _ iprop(scriptPkgs (GF := GF) ∗ H.ctx S hp) iprop(True)
  iintro ⟨#HG, #HE⟩
  ihave #Hp := TxscriptInit.scriptPkgs_of S $$ [HG HE]
  · iframe HG HE
  ihave #Hfl := TxscriptInit.extraPkgState_freeList $$ HE
  ihave #Hc := H.witnessGlobals S hp $$ [HG Hfl]
  · iframe HG Hfl
  iapply pkgFact_intro
  isplitr
  · isplitr
    · iexact Hp
    · iexact Hc
  itrivial

end

end Exec
end TxscriptEngine
end Perennial
