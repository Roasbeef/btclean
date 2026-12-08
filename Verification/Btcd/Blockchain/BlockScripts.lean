import Blockchain.ValidatorTx
import Blockchain.FlagWordCore
import BtcLean.Script.Spend.BlockItems

/-!
  # The block's script check against the rule's `scripts` conjunct

  btcd's `checkBlockScripts` (`blockchain/scriptval.go`) collects the work
  items of every transaction of the block into one slice, appending
  `txValidateItems(tx, cachedHashes)` for each transaction in block order,
  makes a validator with `newTxValidator(utxoView, scriptFlags, sigCache,
  hashCache)` and returns the error of `validator.Validate(txValItems)`.
  `checkBlockScripts` itself is not in the snapshot: it logs through
  `btclog` and times the check with `time`, packages with no Lean model, and
  its `HashCache` branch calls methods that are not proved (`README.md`).
  This module proves the call it makes, `Validate` over the items of all
  transactions, and composes it with the rule.

  `BlockTxItems` is what the caller holds for one transaction: the
  `*wire.MsgTx`, the sighash cache its items carry, the transaction as a
  `Tx`, its coin list and its items. `blockItemCtx` is `itemCtx`
  (`ValidatorTx.lean`) for each transaction, the precondition of the
  per-transaction validator triple, so this module passes that
  precondition through.

  `wpValidateBlockItemsConcurrent`: for transactions whose items are those
  `txValidateItems` builds (`ItemRep` for `itemIndices tx`, as
  `wpTxValidateItems` proves), whose non-coinbase members have their coins
  in the view, `v.Validate(items)` over the concatenated items returns `nil`
  exactly when every item of every transaction passes `scriptCheck`.

  `wpBlockScripts`, the headline: under the flag word `blockScriptFlags`
  returns, given that the word reads as the block's flags in the rule, that
  the transactions are the block's, that their coin lists are Core's
  running-view lists `UtxoSet.blockSpentCoinsCore?` and that the view gives
  every input of every non-coinbase transaction the coin of that list,
  `Validate` returns `nil` exactly when the `scripts` conjunct of
  `BlockConnects` holds. Partial correctness: the statement is about the
  result when `Validate` returns.

  `wpBlockScripts` goes through `wpValidateInput` and so rests on the
  refinement-form `SigCacheMethodContract` in `ExecHyps`, which finding 44
  says a real cache hit cannot meet; btcd passes a non-nil cache here
  (`b.sigCache`); issue 34 tracks moving the handlers to
  `SigCacheVerdictContract`.

  Checked claims:
  * `itemIndices_eq_itemInputs`, `itemIndices_eq_nil_of_coinbase`: the Go
    item enumeration is `Script.itemInputs`; a coinbase-shaped transaction
    has no item.
  * `blockItemPositions_map_fst`, `mem_blockItemPositions`: the item list
    `checkBlockScripts` builds, with each item's transaction and position.
  * `forall_blockItemPositions_iff`: every item position passes exactly
    when every item of every transaction passes.
  * `wpValidateInput_itemCtx`: `validateInput` on the `k`-th item of a
    transaction, from `itemCtx`.
  * `wpValidateBlockItemsConcurrent`: the statement above.
  * `forall_blockItems_iff_scripts`: the pure link of the two.
  * `wpBlockScripts`: the headline.
  * `wpBlockScripts_mainnet`: the headline on mainnet from height 481,824,
    outside the exception blocks, with all six activation tests true.
-/


set_option linter.unusedSectionVars false

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd github_com.btcsuite.btcd.txscript.v2.internal
open TxscriptEngine TxscriptEngine.Exec

namespace BlockchainCheck

section
variable [GooseExts]
variable [GooseSemantics]
variable [GooseInterp]
variable [GoGlobalContext]

variable {GF : BundledGFunctors}
variable [hG : HeapGS HasLC.hasLC GF]
variable [go.Semantics]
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
variable [FuncUnfold txscript.v2.fetchPrevOuts [] txscript.v2.fetchPrevOuts.impl]
variable [FuncUnfold txscript.v2.prevOutsResolved [] txscript.v2.prevOutsResolved.impl]
variable [FuncUnfold txscript.v2.fetchInputPrevOut [] txscript.v2.fetchInputPrevOut.impl]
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
variable [FuncUnfold txscript.v2.getStack [] txscript.v2.getStack.impl]
variable [FuncUnfold wire.v2.VarIntSerializeSize []
  wire.v2.VarIntSerializeSize.impl]
variable [FuncUnfold txscript.v2.isScriptHashScript [] txscript.v2.isScriptHashScript.impl]
variable [FuncUnfold txscript.v2.extractScriptHash [] txscript.v2.extractScriptHash.impl]
variable [FuncUnfold txscript.v2.isWitnessProgramScript [] txscript.v2.isWitnessProgramScript.impl]
variable [FuncUnfold txscript.v2.extractWitnessProgramInfo []
  txscript.v2.extractWitnessProgramInfo.impl]
variable [FuncUnfold txscript.v2.IsSmallInt [] txscript.v2.IsSmallInt.impl]
variable [FuncUnfold txscript.v2.AsSmallInt [] txscript.v2.AsSmallInt.impl]
variable [txscript.v2.TapscriptLeafVersion.TypeAssumptions]
variable [txscript.v2.controlBlockFields.TypeAssumptions]
variable [FuncUnfold txscript.v2.verifyTaprootKeySpend [] txscript.v2.verifyTaprootKeySpend.impl]
variable [FuncUnfold txscript.v2.ScriptHasOpSuccess [] txscript.v2.ScriptHasOpSuccess.impl]
variable [FuncUnfold txscript.v2.newTaprootExecutionCtx [] txscript.v2.newTaprootExecutionCtx.impl]
variable [FuncUnfold txscript.v2.parseControlBlockFields []
  txscript.v2.parseControlBlockFields.impl]
variable [FuncUnfold txscript.v2.verifyTaprootLeafCommitmentFields []
  txscript.v2.verifyTaprootLeafCommitmentFields.impl]
variable [FuncUnfold txscript.v2.tapscriptRootHash [] txscript.v2.tapscriptRootHash.impl]
variable [FuncUnfold txscript.v2.tapLeafHash [] txscript.v2.tapLeafHash.impl]
variable [FuncUnfold txscript.v2.tapBranchHash [] txscript.v2.tapBranchHash.impl]
variable [FuncUnfold scriptcrypto.TaggedHash [] scriptcrypto.TaggedHash.impl]
variable [FuncUnfold txscript.v2.IsPayToAnchorWitnessProgram []
  txscript.v2.IsPayToAnchorWitnessProgram.impl]
variable [FuncUnfold txscript.v2.isAnnexedWitness [] txscript.v2.isAnnexedWitness.impl]
variable [FuncUnfold txscript.v2.extractAnnex [] txscript.v2.extractAnnex.impl]
variable [FuncUnfold txscript.v2.payToPubKeyHashScript [] txscript.v2.payToPubKeyHashScript.impl]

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
variable [blockchain.txValidateItem.TypeAssumptions] [blockchain.UtxoViewpointFacts]
variable [blockchain.txoFlags.TypeAssumptions] [blockchain.UtxoEntry.TypeAssumptions]
variable [btcutil.v2.Tx.TypeAssumptions]
variable [blockchain.ErrorCode.TypeAssumptions] [blockchain.RuleError.TypeAssumptions]
variable [FuncUnfold blockchain.validateInput [] blockchain.validateInput.impl]


/-- What `checkBlockScripts` holds for one transaction of the block. -/
structure BlockTxItems where
  /-- The transaction's `*wire.MsgTx`. -/
  m : Loc
  /-- The sighash cache its items carry (`cachedHashes`). A transaction with no
  items (the coinbase) can take `sh := null`, since no item carries it; the real
  `cachedHashes` of a witness-carrying coinbase does not satisfy `ownHashCache`
  with the empty coin list. -/
  sh : Loc
  /-- The transaction. -/
  tx : _root_.BtcLean.Tx
  /-- The coins its inputs spend, one per input. -/
  coins : List _root_.BtcLean.Coin
  /-- Its work items, as `txValidateItems` returns them. -/
  its : List Loc

/-- The Go item enumeration is the one `Script.itemInputs` states. -/
theorem itemIndices_eq_itemInputs (tx : _root_.BtcLean.Tx) :
    itemIndices tx = _root_.BtcLean.Script.itemInputs tx := rfl

/-- A coinbase-shaped transaction gets no work item. -/
theorem itemIndices_eq_nil_of_coinbase {tx : _root_.BtcLean.Tx} (h : tx.Coinbase) :
    itemIndices tx = [] :=
  _root_.BtcLean.Script.itemInputs_eq_nil_of_coinbase h

/-- The items of the block in the order `checkBlockScripts` appends them,
each with the position of its transaction in the block and its own position
among that transaction's items. -/
def blockItemPositions (ds : List BlockTxItems) : List (Loc × Nat × Nat) :=
  ds.zipIdx.flatMap fun dt => dt.1.its.zipIdx.map fun pk => (pk.1, dt.2, pk.2)

/-- The items of `blockItemPositions` are the transactions' item lists
concatenated in order. -/
theorem blockItemPositions_map_fst (ds : List BlockTxItems) :
    (blockItemPositions ds).map Prod.fst = (ds.map BlockTxItems.its).flatten := by
  unfold blockItemPositions
  suffices h : ∀ n, ((ds.zipIdx n).flatMap fun dt =>
      dt.1.its.zipIdx.map fun pk => (pk.1, dt.2, pk.2)).map Prod.fst =
        (ds.map BlockTxItems.its).flatten from h 0
  induction ds with
  | nil => simp
  | cons d ds ih =>
    intro n
    rw [List.zipIdx_cons, List.flatMap_cons, List.map_append, ih (n + 1), List.map_map]
    simp [Function.comp_def, List.zipIdx_map_fst]

/-- An entry `(p, t, k)` is in `blockItemPositions` exactly when transaction
`t` of the block has `p` as its `k`-th item. -/
theorem mem_blockItemPositions {ds : List BlockTxItems} {x : Loc × Nat × Nat} :
    x ∈ blockItemPositions ds ↔ ∃ d, ds[x.2.1]? = some d ∧ d.its[x.2.2]? = some x.1 := by
  obtain ⟨p, t, k⟩ := x
  simp only [blockItemPositions, List.mem_flatMap, List.mem_map, List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨⟨d, t'⟩, hd, ⟨p', k'⟩, hk, he⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    exact ⟨d, hd, hk⟩
  · rintro ⟨d, hd, hk⟩
    exact ⟨(d, t), hd, (p, k), hk, rfl⟩

/-- When every transaction has one item per index of `itemIndices`, the
verdicts of all item positions hold exactly when every item of every
transaction passes `scriptCheck`. -/
theorem forall_blockItemPositions_iff (ds : List BlockTxItems) (flags : w32)
    (hlen : ∀ d ∈ ds, d.its.length = (itemIndices d.tx).length) :
    (∀ x ∈ blockItemPositions ds, ∀ d, ds[x.2.1]? = some d →
        itemVerdict (itemIndices d.tx) flags d.coins d.tx x.2.2) ↔
      ∀ d ∈ ds, ∀ i ∈ itemIndices d.tx,
        _root_.BtcLean.Script.scriptCheck (flagsOf flags) d.coins i d.tx = true := by
  constructor
  · intro h d hd i hi
    obtain ⟨t, ht⟩ := List.mem_iff_getElem?.mp hd
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hi
    have hkl : k < d.its.length := by
      rw [hlen d hd]; exact (List.getElem?_eq_some_iff.mp hk).1
    have hmem : (d.its[k], t, k) ∈ blockItemPositions ds :=
      mem_blockItemPositions.mpr ⟨d, ht, List.getElem?_eq_getElem hkl⟩
    exact h _ hmem d ht i hk
  · intro h x hx d hd j hj
    exact h d (List.mem_of_getElem? hd) j (List.mem_of_getElem? hj)

/-- For the transactions `ds` of a block, the statement "every item of every
transaction passes" over the transactions is the same statement over the
pairs of their coin lists and transactions. -/
theorem forall_blockItems_iff_zip (ds : List BlockTxItems)
    (P : List _root_.BtcLean.Coin → _root_.BtcLean.Tx → Prop) :
    (∀ d ∈ ds, P d.coins d.tx) ↔
      ∀ coins tx, (coins, tx) ∈ (ds.map BlockTxItems.coins).zip (ds.map BlockTxItems.tx) →
        P coins tx := by
  rw [List.zip_map']
  simp only [List.mem_map, forall_exists_index, and_imp, Prod.mk.injEq]
  constructor
  · intro h coins tx d hd hc ht
    subst hc ht
    exact h d hd
  · intro h d hd
    exact h _ _ d hd rfl rfl

/-- The persistent facts the per-input checks of a block read: `itemCtx`
for each transaction. -/
noncomputable def blockItemCtx [OutPointKeyContract] (S : TxscriptInit.SpendPathState)
    (FL : IProp GF) (ds : List BlockTxItems) (vp : Loc)
    (view : _root_.BtcLean.OutPoint → Option _root_.BtcLean.Coin) : IProp GF :=
  iprop([∗list] d ∈ ds, itemCtx (GF := GF) S FL d.its (itemIndices d.tx) d.m d.sh vp view d.tx
    d.coins)

instance blockItemCtx_persistent [OutPointKeyContract] (S : TxscriptInit.SpendPathState)
    (FL : IProp GF) (ds : List BlockTxItems) (vp : Loc)
    (view : _root_.BtcLean.OutPoint → Option _root_.BtcLean.Coin) :
    Persistent (blockItemCtx (GF := GF) S FL ds vp view) := by
  unfold blockItemCtx; infer_instance

/-- `validateInput` on the `k`-th item of a transaction whose items are those
`txValidateItems` builds returns `nil` exactly when `scriptCheck` accepts
the input at position `k` of `itemIndices tx`, given the coins in the view,
the size bound, and the two flag conditions. -/
theorem wpValidateInput_itemCtx [OutPointKeyContract] (H : ExecHyps GF)
    (S : TxscriptInit.SpendPathState) (B : ErrorBuilders GF)
    (its : List Loc) (m sh vp : Loc)
    (view : _root_.BtcLean.OutPoint → Option _root_.BtcLean.Coin)
    (tx : _root_.BtcLean.Tx) (coins : List _root_.BtcLean.Coin) (flags : w32) (sigCache : Loc)
    (hlen : its.length = (itemIndices tx).length)
    (hcoins : CoinsOfView view tx coins)
    (hfits : TxFits tx)
    (hpol : PolicyOff flags)
    (hwb : hasFlagBit flags flagWitness = true → hasFlagBit flags flagBip16 = true)
    (k : Nat) (p : Loc) (hk : its[k]? = some p) :
    {{ itemCtx (GF := GF) S H.freeList its (itemIndices tx) m sh vp view tx coins }}
      (App (App (App (App (Val #(functions blockchain.validateInput [])) (Val #p))
        (Val #vp)) (Val #flags)) (Val #sigCache))
      {{ (e : GoInterface), RET #e;
        ⌜e = interface.nil ↔ itemVerdict (itemIndices tx) flags coins tx k⌝ }} := by
  iintro %Φ' #Hctx HΦ'
  unfold itemCtx
  icases Hctx with ⟨#Hpkg', #Hreps', #Htx', #Hvw', #Hhc'⟩
  ihave %hidx := itemIndices_facts m tx $$ Htx'
  have hkl : k < (itemIndices tx).length := by
    have := (List.getElem?_eq_some_iff.1 hk).1; omega
  obtain ⟨j, hj⟩ : ∃ j, (itemIndices tx)[k]? = some j := ⟨_, List.getElem?_eq_getElem hkl⟩
  ihave #Hrep := BigSepL.bigSepL_lookup
    (Φ := fun _ x => (ItemRep (GF := GF) x.1 m sh (W64 (x.2 : Int))))
    (i := k) (x := (p, j)) (by simp [List.getElem?_zip_eq_some, hk, hj]) $$ Hreps'
  have hjmem : j ∈ itemIndices tx := List.mem_of_getElem? hj
  obtain ⟨hj63, hjskip⟩ := hidx j hjmem
  have hjn := sint_W64_toNat hj63
  iapply (wpValidateInput H S B p m vp view coins tx (W64 (j : Int)) flags
    sigCache sh hcoins (by rw [hjn]; exact hjskip)
    hfits hpol hwb) $$ [] [HΦ']
  · iframe #
  inext
  iintro %e %he
  iapply HΦ'
  ipureintro
  rw [hjn] at he
  rw [he]
  unfold itemVerdict
  constructor
  · intro h j' hj'
    rw [hj] at hj'; cases hj'; exact h
  · intro h; exact h j hj

set_option maxHeartbeats 1000000 in
-- The statement's instance context is large; elaborating the proof needs more.
variable [blockchain.txValidator.TypeAssumptions] in
/-- **The goroutine validator over a block's items** (module header): for a
validator whose view, flags and signature cache are those of the per-input
check and whose channels are fresh, and the items of the transactions `ds`
concatenated in block order, each transaction's items being those
`txValidateItems` builds (`blockItemCtx`), every non-coinbase transaction's
coins in the view, every transaction within the size bound, and the two
flag conditions, `v.Validate(items)` returns `nil` exactly when every item
of every transaction passes `scriptCheck` with its transaction's coins. -/
theorem wpValidateBlockItemsConcurrent [OutPointKeyContract] (H : ExecHyps GF)
    (S : TxscriptInit.SpendPathState) (B : ErrorBuilders GF)
    (NC : NumCPUSpec GF) (v : Loc) (tvl : blockchain.txValidator)
    (items : GoSlice) (ds : List BlockTxItems) (vp : Loc)
    (view : _root_.BtcLean.OutPoint → Option _root_.BtcLean.Coin) (flags : w32)
    (γv γq γr : ChanNames)
    (hvp : tvl.utxoView' = vp) (hfl : tvl.flags' = flags)
    (hlen : ∀ d ∈ ds, d.its.length = (itemIndices d.tx).length)
    (hcoins : ∀ d ∈ ds, ¬ d.tx.Coinbase → CoinsOfView view d.tx d.coins)
    (hfits : ∀ d ∈ ds, TxFits d.tx)
    (hpol : PolicyOff flags)
    (hwb : hasFlagBit flags flagWitness = true → hasFlagBit flags flagBip16 = true) :
    {{ (v ↦□ tvl ∗ items ↦*□ (ds.map BlockTxItems.its).flatten ∗
        blockItemCtx (GF := GF) S H.freeList ds vp view ∗
        isChan tvl.validateChan' γv Loc ∗ ownChan γv Loc .Idle ∗
        isChan tvl.quitChan' γq Unit ∗ ownChan γq Unit .Idle ∗
        isChan tvl.resultChan' γr GoInterface ∗ ownChan γr GoInterface .Idle : IProp GF) }}
      (App (Val (v @!! go.GoType.PointerType blockchain.txValidator.ty @!! go!"Validate"))
        (Val #items))
    {{ (e : GoInterface), RET #e; ⌜e = interface.nil ↔ ∀ d ∈ ds, ∀ i ∈ itemIndices d.tx,
        _root_.BtcLean.Script.scriptCheck (flagsOf flags) d.coins i d.tx = true⌝ }} := by
  subst hvp hfl
  let Q : Nat → Prop := fun q => ∀ x, (blockItemPositions ds)[q]? = some x →
    ∀ d, ds[x.2.1]? = some d → itemVerdict (itemIndices d.tx) tvl.flags' d.coins d.tx x.2.2
  have hval : ∀ (q : Nat) (p : Loc), ((ds.map BlockTxItems.its).flatten)[q]? = some p →
      {{ blockItemCtx (GF := GF) S H.freeList ds tvl.utxoView' view }}
        (App (App (App (App (Val #(functions blockchain.validateInput [])) (Val #p))
          (Val #tvl.utxoView')) (Val #tvl.flags')) (Val #tvl.sigCache'))
        {{ (e : GoInterface), RET #e; ⌜e = interface.nil ↔ Q q⌝ }} := by
    intro q p hq
    rw [← blockItemPositions_map_fst, List.getElem?_map] at hq
    obtain ⟨x, hx, hxp⟩ := Option.map_eq_some_iff.mp hq
    subst hxp
    obtain ⟨d, hd, hk⟩ := mem_blockItemPositions.mp (List.mem_of_getElem? hx)
    have hdmem : d ∈ ds := List.mem_of_getElem? hd
    have hncb : ¬ d.tx.Coinbase := by
      intro hcb
      have hl := hlen d hdmem
      rw [itemIndices_eq_nil_of_coinbase hcb, List.length_nil, List.length_eq_zero_iff] at hl
      rw [hl] at hk
      simp at hk
    iintro %Φ #Hctx HΦ
    unfold blockItemCtx
    ihave #Hd := BigSepL.bigSepL_lookup
      (Φ := fun _ d => itemCtx (GF := GF) S H.freeList d.its (itemIndices d.tx) d.m d.sh
        tvl.utxoView' view d.tx d.coins)
      (i := x.2.1) (x := d) hd $$ Hctx
    iapply (wpValidateInput_itemCtx H S B d.its d.m d.sh tvl.utxoView' view d.tx d.coins
      tvl.flags' tvl.sigCache' (hlen d hdmem) (hcoins d hdmem hncb) (hfits d hdmem) hpol hwb
      x.2.2 x.1 hk) $$ [] [HΦ]
    · iexact Hd
    iintro %e %he
    iapply HΦ
    ipureintro
    rw [he]
    constructor
    · intro h x' hx' d' hd'
      rw [hx] at hx'; cases hx'; rw [hd] at hd'; cases hd'; exact h
    · intro h; exact h x hx d hd
  iintro %Φ ⟨#Hv, #Hits, #Hctx, #Hcv, Hov, #Hcq, Hoq, #Hcr, Hor⟩ HΦ
  wp_apply (wpTxValidatorValidate NC v tvl items _ Q
    (blockItemCtx (GF := GF) S H.freeList ds tvl.utxoView' view) γv γq γr hval)
    $$ [Hov Hoq Hor] as %e %he
  · iframe
    iframe #
  iapply HΦ
  ipureintro
  rw [he, ← forall_blockItemPositions_iff ds tvl.flags' hlen]
  have hL : ((ds.map BlockTxItems.its).flatten).length = (blockItemPositions ds).length := by
    rw [← blockItemPositions_map_fst, List.length_map]
  rw [hL]
  constructor
  · intro h x hx d hd
    obtain ⟨q, hq⟩ := List.mem_iff_getElem?.mp hx
    exact h q (List.getElem?_eq_some_iff.mp hq).1 x hq d hd
  · intro h q hq x hx d hd
    exact h x (List.mem_of_getElem? hx) d hd


/-- Under Core's coin lists `spentCoins` for the block, the transactions `ds`
being the block's with those coin lists, and `InputsIndexed`, "every item of
every transaction passes `scriptCheck` under btcd's flag word" is the
`scripts` conjunct of `BlockConnects`, when the word reads as the block's
flags. -/
theorem forall_blockItems_iff_scripts (ds : List BlockTxItems) (w : w32)
    (params : _root_.BtcLean.Consensus.ChainParams) (s : _root_.BtcLean.Consensus.ChainState)
    (b : _root_.BtcLean.Block) (spentCoins : List (List _root_.BtcLean.Coin))
    (hflags : flagsOf w = params.scriptFlags.blockScriptFlags s.height b.header.hash)
    (htxs : ds.map BlockTxItems.tx = b.txs.val)
    (hcore : s.utxos.blockSpentCoinsCore? s.height b.txs.val = some spentCoins)
    (hspent : ds.map BlockTxItems.coins = spentCoins)
    (hidx : _root_.BtcLean.Script.InputsIndexed b.txs.val) :
    (∀ d ∈ ds, ∀ i ∈ itemIndices d.tx,
        _root_.BtcLean.Script.scriptCheck (flagsOf w) d.coins i d.tx = true) ↔
      (_root_.BtcLean.Consensus.Rule.onCoins
        (fun s => _root_.BtcLean.Script.connectBlockScriptsRule params.scriptFlags s.height)
        fun input => input.2).Holds (_root_.BtcLean.Consensus.connectInput s b) := by
  rw [_root_.BtcLean.Script.scripts_iff_items_of_blockSpentCoinsCore?_eq_some params s b hcore
    hidx, ← hspent, ← htxs, ← hflags]
  exact forall_blockItems_iff_zip ds fun coins tx => ∀ i ∈ _root_.BtcLean.Script.itemInputs tx,
    _root_.BtcLean.Script.scriptCheck (flagsOf w) coins i tx = true

set_option maxHeartbeats 1000000 in
-- The statement's instance context is large; elaborating the proof needs more.
variable [blockchain.txValidator.TypeAssumptions] in
/-- **The block's script check against the rule** (module header): for a
validator made with the view, the flag word `blockScriptFlags` returns for
the six activation tests, and fresh channels, and the items of the
transactions `ds` concatenated in block order as `checkBlockScripts`
appends them (each transaction's items those `txValidateItems` builds,
`blockItemCtx`), `v.Validate(items)` returns `nil` exactly when the
`scripts` conjunct of `BlockConnects pow params s b` holds, given: the word
reads as the rule's flags for the block at the state's height and the
header hash; every exception entry of the parameters has P2SH whenever it
has WITNESS; the transactions of `ds` are the block's; Core's coin lists for
the block exist and are the coin lists of `ds`; the view gives every input
of every non-coinbase transaction the coin of its list; no input of a
non-coinbase transaction has outpoint index `0xffffffff`; each transaction
has one item per index of `itemIndices`; and every transaction is within
the size bound. -/
theorem wpBlockScripts [OutPointKeyContract] (H : ExecHyps GF)
    (S : TxscriptInit.SpendPathState) (B : ErrorBuilders GF)
    (NC : NumCPUSpec GF) (v : Loc) (tvl : blockchain.txValidator)
    (items : GoSlice) (ds : List BlockTxItems) (vp : Loc)
    (view : _root_.BtcLean.OutPoint → Option _root_.BtcLean.Coin)
    (bip16 derSig cltv csv segwit taproot : Bool) (γv γq γr : ChanNames)
    (params : _root_.BtcLean.Consensus.ChainParams) (s : _root_.BtcLean.Consensus.ChainState)
    (b : _root_.BtcLean.Block) (spentCoins : List (List _root_.BtcLean.Coin))
    (hvp : tvl.utxoView' = vp)
    (hfl : tvl.flags' = blockFlagWord bip16 derSig cltv csv segwit taproot)
    (hflags : flagsOf (blockFlagWord bip16 derSig cltv csv segwit taproot) =
      params.scriptFlags.blockScriptFlags s.height b.header.hash)
    (hexceptions : ∀ e ∈ params.scriptFlags.exceptions, e.2.witness = true → e.2.p2sh = true)
    (htxs : ds.map BlockTxItems.tx = b.txs.val)
    (hcore : s.utxos.blockSpentCoinsCore? s.height b.txs.val = some spentCoins)
    (hspent : ds.map BlockTxItems.coins = spentCoins)
    (hview : ∀ d ∈ ds, ¬ d.tx.Coinbase → CoinsOfView view d.tx d.coins)
    (hidx : _root_.BtcLean.Script.InputsIndexed b.txs.val)
    (hlen : ∀ d ∈ ds, d.its.length = (itemIndices d.tx).length)
    (hfits : ∀ d ∈ ds, TxFits d.tx) :
    {{ (v ↦□ tvl ∗ items ↦*□ (ds.map BlockTxItems.its).flatten ∗
        blockItemCtx (GF := GF) S H.freeList ds vp view ∗
        isChan tvl.validateChan' γv Loc ∗ ownChan γv Loc .Idle ∗
        isChan tvl.quitChan' γq Unit ∗ ownChan γq Unit .Idle ∗
        isChan tvl.resultChan' γr GoInterface ∗ ownChan γr GoInterface .Idle : IProp GF) }}
      (App (Val (v @!! go.GoType.PointerType blockchain.txValidator.ty @!! go!"Validate"))
        (Val #items))
    {{ (e : GoInterface), RET #e; ⌜e = interface.nil ↔
        (_root_.BtcLean.Consensus.Rule.onCoins
          (fun s => _root_.BtcLean.Script.connectBlockScriptsRule params.scriptFlags s.height)
          fun input => input.2).Holds (_root_.BtcLean.Consensus.connectInput s b)⌝ }} := by
  have hwb : hasFlagBit (blockFlagWord bip16 derSig cltv csv segwit taproot) flagWitness =
      true → hasFlagBit (blockFlagWord bip16 derSig cltv csv segwit taproot) flagBip16 =
        true := by
    intro h
    have hw : (params.scriptFlags.blockScriptFlags s.height b.header.hash).witness = true := by
      rw [← hflags]; exact h
    have hp := _root_.BtcLean.Consensus.ScriptFlagParams.blockScriptFlags_p2sh_of_witness _
      hexceptions _ _ hw
    rw [← hflags] at hp
    exact hp
  iintro %Φ ⟨#Hv, #Hits, #Hctx, #Hcv, Hov, #Hcq, Hoq, #Hcr, Hor⟩ HΦ
  wp_apply (wpValidateBlockItemsConcurrent H S B NC v tvl items ds vp view _ γv γq γr hvp hfl
    hlen hview hfits (policyOff_blockFlagWord _ _ _ _ _ _) hwb) $$ [Hov Hoq Hor] as %e %he
  · iframe
    iframe #
  iapply HΦ
  ipureintro
  rw [he]
  exact forall_blockItems_iff_scripts ds _ params s b spentCoins hflags htxs hcore hspent hidx

set_option maxHeartbeats 1000000 in
-- The statement's instance context is large; elaborating the proof needs more.
variable [blockchain.txValidator.TypeAssumptions] in
/-- `wpBlockScripts` on mainnet parameters, for a block at height 481,824 or
later whose hash is neither exception hash, with all six activation tests
true (the flag word btcd computes from its Taproot activation, 709,632, on):
`v.Validate(items)` returns `nil` exactly when the `scripts` conjunct of
`BlockConnects` holds, under the hypotheses of `wpBlockScripts` other than
the two flag hypotheses. -/
theorem wpBlockScripts_mainnet [OutPointKeyContract] (H : ExecHyps GF)
    (S : TxscriptInit.SpendPathState) (B : ErrorBuilders GF)
    (NC : NumCPUSpec GF) (v : Loc) (tvl : blockchain.txValidator)
    (items : GoSlice) (ds : List BlockTxItems) (vp : Loc)
    (view : _root_.BtcLean.OutPoint → Option _root_.BtcLean.Coin) (γv γq γr : ChanNames)
    (params : _root_.BtcLean.Consensus.ChainParams) (s : _root_.BtcLean.Consensus.ChainState)
    (b : _root_.BtcLean.Block) (spentCoins : List (List _root_.BtcLean.Coin))
    (hmainnet : params.scriptFlags = _root_.BtcLean.Consensus.ScriptFlagParams.mainnet)
    (hheight : 481824 ≤ s.height)
    (h₁ : b.header.hash ≠ _root_.BtcLean.Consensus.ScriptFlagParams.bip16ExceptionHash)
    (h₂ : b.header.hash ≠ _root_.BtcLean.Consensus.ScriptFlagParams.taprootExceptionHash)
    (hvp : tvl.utxoView' = vp)
    (hfl : tvl.flags' = blockFlagWord true true true true true true)
    (htxs : ds.map BlockTxItems.tx = b.txs.val)
    (hcore : s.utxos.blockSpentCoinsCore? s.height b.txs.val = some spentCoins)
    (hspent : ds.map BlockTxItems.coins = spentCoins)
    (hview : ∀ d ∈ ds, ¬ d.tx.Coinbase → CoinsOfView view d.tx d.coins)
    (hidx : _root_.BtcLean.Script.InputsIndexed b.txs.val)
    (hlen : ∀ d ∈ ds, d.its.length = (itemIndices d.tx).length)
    (hfits : ∀ d ∈ ds, TxFits d.tx) :
    {{ (v ↦□ tvl ∗ items ↦*□ (ds.map BlockTxItems.its).flatten ∗
        blockItemCtx (GF := GF) S H.freeList ds vp view ∗
        isChan tvl.validateChan' γv Loc ∗ ownChan γv Loc .Idle ∗
        isChan tvl.quitChan' γq Unit ∗ ownChan γq Unit .Idle ∗
        isChan tvl.resultChan' γr GoInterface ∗ ownChan γr GoInterface .Idle : IProp GF) }}
      (App (Val (v @!! go.GoType.PointerType blockchain.txValidator.ty @!! go!"Validate"))
        (Val #items))
    {{ (e : GoInterface), RET #e; ⌜e = interface.nil ↔
        (_root_.BtcLean.Consensus.Rule.onCoins
          (fun s => _root_.BtcLean.Script.connectBlockScriptsRule params.scriptFlags s.height)
          fun input => input.2).Holds (_root_.BtcLean.Consensus.connectInput s b)⌝ }} :=
  wpBlockScripts H S B NC v tvl items ds vp view true true true true true true γv γq γr params s
    b spentCoins hvp hfl
    (by rw [hmainnet]; exact mainnet_flagsOf_blockFlagWord_of_segwit_le hheight h₁ h₂)
    (by rw [hmainnet]; decide) htxs hcore hspent hview hidx hlen hfits

end

end BlockchainCheck
end Perennial
