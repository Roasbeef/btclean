import BtcLean
import LeanScript
import Tests.CollisionScope
import Lean
/-!
  # Axiom audit

  `lake build` succeeds even when a proof uses `sorry` — it is only a warning.
  This file is what turns "it builds" into "it is proved": `#assert_axioms`
  fails elaboration if a registered constant depends on any axiom outside the
  standard three (`propext`, `Classical.choice`, `Quot.sound`) and the
  natively checked `bv_decide` LRAT certificates — in particular on
  `sorryAx`.

  Every headline theorem and codec instance must be registered here when its
  leaf lands. Auditing a `Codec` instance covers both of its law fields and
  everything they depend on.
-/

namespace Tests.AxiomAudit

open Lean Elab Command

set_option linter.hashCommand false

/-- The axioms a verified result may depend on. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- `bv_decide` discharges each goal by SAT solving and records the natively
checked LRAT certificate as a per-declaration axiom named
`<decl>._native.bv_decide.ax_*`. Those proofs trust the SAT pipeline (solver +
native LRAT checker), which we accept; this recognizes them so the audit can
allow them while still rejecting `sorryAx` and any other stray axiom. The
match is on the exact last three name components (`._native.bv_decide.ax_*`),
not a substring, so an unrelated declaration whose name merely mentions
`bv_decide` cannot slip through. -/
def isBvDecideCertificate (ax : Name) : Bool :=
  match ax with
  | .str (.str (.str _ "_native") "bv_decide") s => s.startsWith "ax_"
  | _ => false

/-- Fail elaboration if the named constant depends on any axiom outside
`allowedAxioms` (plus `bv_decide` certificates) — in particular on `sorryAx`. -/
elab "#assert_axioms " id:ident : command => do
  let name ← liftTermElabM <| realizeGlobalConstNoOverloadWithInfo id
  let axioms ← liftCoreM <| collectAxioms name
  let bad := axioms.filter fun ax =>
    !allowedAxioms.contains ax && !isBvDecideCertificate ax
  unless bad.isEmpty do
    throwError "{name} depends on disallowed axioms: {bad.toList}"

/-! ## Rule composition and activation -/

#assert_axioms BtcLean.Consensus.Rule.ext
#assert_axioms BtcLean.Consensus.instPartialOrderRule
#assert_axioms BtcLean.Consensus.instSemilatticeInfRule
#assert_axioms BtcLean.Consensus.instOrderTopRule
#assert_axioms BtcLean.Consensus.Rule.holds_inf
#assert_axioms BtcLean.Consensus.Rule.check_inf
#assert_axioms BtcLean.Consensus.Rule.holds_top
#assert_axioms BtcLean.Consensus.Rule.check_top
#assert_axioms BtcLean.Consensus.Rule.ofDecidable
#assert_axioms BtcLean.Consensus.Rule.when
#assert_axioms BtcLean.Consensus.Rule.atHeight
#assert_axioms BtcLean.Consensus.Rule.atHeight_check_before
#assert_axioms BtcLean.Consensus.Rule.atHeight_check_of_le
#assert_axioms BtcLean.TxBody.lockTimeRule

#assert_axioms BtcLean.Consensus.Rule.and
#assert_axioms BtcLean.Consensus.Rule.all
#assert_axioms BtcLean.Consensus.Rule.contramap
#assert_axioms BtcLean.Consensus.Rule.all_le_of_mem
#assert_axioms BtcLean.Consensus.Rule.all_nil
#assert_axioms BtcLean.Consensus.Rule.all_cons
#assert_axioms BtcLean.Consensus.Rule.all_append
#assert_axioms BtcLean.Consensus.Rule.map_all
#assert_axioms BtcLean.Consensus.Rule.inf_atHeight_holds_iff_left
#assert_axioms BtcLean.TxBody.finalityRules
#assert_axioms BtcLean.TxBody.lockTimeSatisfied_blockTime_of_medianTimePast
#assert_axioms BtcLean.TxBody.finalityRules_holds_before
#assert_axioms BtcLean.TxBody.finalityRules_holds_of_le
#assert_axioms BtcLean.TxBody.finalityRules_check_before
#assert_axioms BtcLean.TxBody.finalityRules_check_of_le
#assert_axioms BtcLean.Consensus.ScriptFlagParams.blockScriptFlags
#assert_axioms BtcLean.Consensus.ScriptFlagParams.mainnet
#assert_axioms BtcLean.Consensus.ScriptFlagParams.blockScriptFlags_of_lookup_eq_none
#assert_axioms BtcLean.Consensus.ScriptFlagParams.blockScriptFlags_of_lookup_eq_some
#assert_axioms BtcLean.Consensus.ScriptFlagParams.heightFlags_p2sh
#assert_axioms BtcLean.Consensus.ScriptFlagParams.heightFlags_witness
#assert_axioms BtcLean.Consensus.ScriptFlagParams.heightFlags_taproot
#assert_axioms BtcLean.Consensus.ScriptFlagParams.addBuried_mono
#assert_axioms BtcLean.Consensus.ScriptFlagParams.blockScriptFlags_mono
#assert_axioms BtcLean.Consensus.ScriptFlagParams.heightFlags_mono
#assert_axioms BtcLean.Consensus.ScriptFlagParams.mainnet_blockScriptFlags_of_ne
#assert_axioms BtcLean.Consensus.ScriptFlagParams.mainnet_heightFlags_of_lt_derSig
#assert_axioms BtcLean.Consensus.ScriptFlagParams.mainnet_heightFlags_derSig
#assert_axioms BtcLean.Consensus.ScriptFlagParams.mainnet_heightFlags_checkLockTimeVerify
#assert_axioms BtcLean.Consensus.ScriptFlagParams.mainnet_heightFlags_checkSequenceVerify
#assert_axioms BtcLean.Consensus.ScriptFlagParams.mainnet_heightFlags_of_segwit_le
#assert_axioms BtcLean.Consensus.ScriptFlagParams.mainnet_blockScriptFlags_bip16Exception
#assert_axioms BtcLean.Consensus.ScriptFlagParams.mainnet_blockScriptFlags_taprootException
#assert_axioms BtcLean.BlockHeader.signedVersion
#assert_axioms BtcLean.Consensus.median
#assert_axioms BtcLean.Consensus.medianTimePast
#assert_axioms BtcLean.Consensus.le_getElem_iff_countP_lt_le
#assert_axioms BtcLean.Consensus.le_median_iff
#assert_axioms BtcLean.Consensus.median_mem
#assert_axioms BtcLean.Consensus.medianTimePast_take
#assert_axioms BtcLean.Consensus.medianTimePast_eq_of_take_eq
#assert_axioms BtcLean.Consensus.medianTimePast_mem
#assert_axioms BtcLean.Consensus.medianTimePast_le_cons
#assert_axioms BtcLean.Consensus.HeaderContext.timeAfterMedianRule
#assert_axioms BtcLean.Consensus.HeaderContext.timeAfterMedianRule_holds_iff
#assert_axioms BtcLean.Consensus.futureTimeRule
#assert_axioms BtcLean.Consensus.futureTimeRule_holds_iff
#assert_axioms BtcLean.Consensus.futureTimeRule_holds_of_le
#assert_axioms BtcLean.Consensus.instDecidableTimestampsAfterMedian
#assert_axioms BtcLean.Consensus.medianTimePast_le_of_timestampsAfterMedian
#assert_axioms BtcLean.Consensus.HeaderVersionParams.versionRule
#assert_axioms BtcLean.Consensus.HeaderVersionParams.mainnet
#assert_axioms BtcLean.Consensus.HeaderVersionParams.versionRule_holds_iff
#assert_axioms BtcLean.Consensus.HeaderVersionParams.versionRule_holds_of_height_le
#assert_axioms BtcLean.Consensus.HeaderVersionParams.mainnet_versionRule_holds_of_lt_bip34
#assert_axioms BtcLean.Consensus.HeaderVersionParams.mainnet_versionRule_holds_iff_bip34
#assert_axioms BtcLean.Consensus.HeaderVersionParams.mainnet_versionRule_holds_iff_bip66
#assert_axioms BtcLean.Consensus.HeaderVersionParams.mainnet_versionRule_holds_iff_bip65
#assert_axioms BtcLean.Consensus.HeaderContext.bitsRule
#assert_axioms BtcLean.Consensus.HeaderContext.chainRule
#assert_axioms BtcLean.Consensus.HeaderContext.contextualRule
#assert_axioms BtcLean.Consensus.HeaderContext.chainRule_holds_iff
#assert_axioms BtcLean.Consensus.HeaderContext.contextualRule_holds_iff
#assert_axioms BtcLean.Consensus.HeaderContext.contextualRule_holds_of_le
#assert_axioms BtcLean.Consensus.HeaderContext.txContext_clockOrder
#assert_axioms BtcLean.Consensus.HeaderContext.finalityRules_holds_txContext_iff
#assert_axioms BtcLean.Consensus.LockTime.past_medianTimePast_of_timestampsAfterMedian

/-! ## Chain parameters, BIP34 and the block subsidy -/

#assert_axioms BtcLean.Consensus.ChainParams.mainnetGenesis_hash
#assert_axioms BtcLean.Consensus.ChainParams.mainnetGenesis_merkleRoot
#assert_axioms BtcLean.Consensus.pushInt64Value_pushInt64
#assert_axioms BtcLean.Consensus.coinbaseHeightPrefix_injective
#assert_axioms BtcLean.Consensus.eq_of_coinbaseHeightPrefix_prefix
#assert_axioms BtcLean.Consensus.pushInt64_eq_cons
#assert_axioms BtcLean.Consensus.pushInt64_length_le_of_lt
#assert_axioms BtcLean.Consensus.pushInt64_length_le
#assert_axioms BtcLean.Consensus.coinbaseHeightPrefix_length_le
#assert_axioms BtcLean.Consensus.coinbaseHeightPrefix_ne_nil
#assert_axioms BtcLean.Consensus.coinbaseHeightRule
#assert_axioms BtcLean.Consensus.coinbaseHeightRule_holds_of_lt
#assert_axioms BtcLean.Consensus.coinbaseHeightRule_holds_iff
#assert_axioms BtcLean.Consensus.blockSubsidy_of_lt
#assert_axioms BtcLean.Consensus.blockSubsidy_antitone
#assert_axioms BtcLean.Consensus.blockSubsidy_le_initial
#assert_axioms BtcLean.Consensus.blockSubsidy_eq_zero_of_le
#assert_axioms BtcLean.Consensus.blockSubsidy_mainnet_eq_zero_iff
#assert_axioms BtcLean.Consensus.sum_blockSubsidy_mainnet
#assert_axioms BtcLean.Consensus.sum_blockSubsidy_mainnet_lt_maxMoney

/-! ## Block finality -/

#assert_axioms BtcLean.TxBody.lockTimeSatisfied_of_single_input_iff
#assert_axioms BtcLean.Consensus.lockTimeCutoff_eq_timeFor
#assert_axioms BtcLean.Consensus.blockFinalityRule
#assert_axioms BtcLean.Consensus.blockFinalityRule_holds_iff
#assert_axioms BtcLean.Consensus.blockFinalityRule_holds_of_finalityRules
#assert_axioms BtcLean.Consensus.blockFinalityRule_holds_iff_finalityRules
#assert_axioms BtcLean.Consensus.blockFinalityRule_not_holds_of_single_input

/-! ## Ancestors and BIP68 sequence locks -/

#assert_axioms BtcLean.Consensus.ancestorHeaders_parent
#assert_axioms BtcLean.Consensus.ancestorHeaders_length
#assert_axioms BtcLean.Consensus.head?_ancestorHeaders
#assert_axioms BtcLean.Consensus.ancestorHeaders_append
#assert_axioms BtcLean.Consensus.ancestorMedianTimePast_append
#assert_axioms BtcLean.Consensus.calculateSequenceLocks_of_not_enforced
#assert_axioms BtcLean.Consensus.evaluateSequenceLocks_noLock
#assert_axioms BtcLean.Consensus.evaluateSequenceLocks_mono
#assert_axioms BtcLean.Consensus.sequenceLocks_of_not_enforced
#assert_axioms BtcLean.Consensus.sequenceLocks_of_disabled
#assert_axioms BtcLean.Consensus.sequenceLockStep_lt_iff
#assert_axioms BtcLean.Consensus.foldl_sequenceLockStep_lt_iff
#assert_axioms BtcLean.Consensus.sequenceLocks_iff
#assert_axioms BtcLean.Consensus.sequenceLocks_heightLock_iff
#assert_axioms BtcLean.Consensus.sequenceLocks_of_append
#assert_axioms BtcLean.Consensus.spentCoinsAligned_of_blockSpentCoins?
#assert_axioms BtcLean.Consensus.sequenceLocksRule
#assert_axioms BtcLean.Consensus.sequenceLocksRule_holds_of_lt
/-! ## Block fees, the coinbase amount and the supply bound -/

#assert_axioms BtcLean.UtxoSet.totalValue_insert_le
#assert_axioms BtcLean.UtxoSet.totalValue_create_le
#assert_axioms BtcLean.UtxoSet.totalValue_spend_of_nodup
#assert_axioms BtcLean.UtxoSet.totalValue_apply_le
#assert_axioms BtcLean.Tx.spentCoins?_coinsValue
#assert_axioms BtcLean.Consensus.runningFeesInRange_iff
#assert_axioms BtcLean.Consensus.blockFeesRule_holds_iff
#assert_axioms BtcLean.Consensus.blockFeesRule_check_eq_running
#assert_axioms BtcLean.Consensus.coinbaseAmountRule_holds_iff
#assert_axioms BtcLean.Consensus.blockFees_add_sum_valueOut
#assert_axioms BtcLean.Consensus.sum_valueOut_le_of_coinbaseAmount
#assert_axioms BtcLean.UtxoSet.totalValue_applyTxs_add_le
#assert_axioms BtcLean.UtxoSet.totalValue_applyTxs_le_of_supplyPremises
#assert_axioms BtcLean.UtxoSet.totalValue_applyBlocks_le
#assert_axioms BtcLean.Consensus.sum_blockSubsidy_mainnet_le
#assert_axioms BtcLean.UtxoSet.totalValue_applyBlocks_mainnet_lt_maxMoney

/-! ## BIP30 -/

#assert_axioms BtcLean.Consensus.instDecidableCreatesNoUnspent
#assert_axioms BtcLean.Consensus.bip30Rule
#assert_axioms BtcLean.Consensus.bip30Rule_holds_iff
#assert_axioms BtcLean.Consensus.bip30Enforced_iff
#assert_axioms BtcLean.Consensus.bip30Rule_holds_of_not_enforced
#assert_axioms BtcLean.Consensus.mainnet_bip30Enforced_of_le_bip34Height
#assert_axioms BtcLean.Consensus.mainnet_bip30Enforced_of_limit_le
#assert_axioms BtcLean.Consensus.mainnet_not_bip30Enforced_of_ancestor
#assert_axioms BtcLean.Consensus.mainnet_not_bip30Enforced_of_repeat
#assert_axioms BtcLean.UtxoSet.mem_applyTxs
#assert_axioms BtcLean.Consensus.createsNoUnspent_running_of_createsNoUnspent
#assert_axioms BtcLean.Consensus.not_createsNoUnspent_of_mem
#assert_axioms BtcLean.Consensus.spend_then_recreate
#assert_axioms BtcLean.Consensus.overwrite_source

/-! ## The signature-operation cost limit at connect time -/

#assert_axioms BtcLean.Consensus.connectBlockSigOpCostRule_holds_iff
#assert_axioms BtcLean.Consensus.connectBlockSigOpCostRule_holds_iff_of_length_eq
#assert_axioms BtcLean.Consensus.connectBlockSigOpCostRule_check_eq_running
#assert_axioms BtcLean.Consensus.connectBlockSigOpCostRule_check_eq_false
#assert_axioms BtcLean.Consensus.legacySigOpCountRule_holds_of_connectBlockSigOpCostRule
#assert_axioms BtcLean.Consensus.connectBlockSigOpCostRule_check_eq_false_of_length_ne

/-! ## The input checks of a block -/

#assert_axioms BtcLean.Tx.checkInputs_iff
#assert_axioms BtcLean.instDecidableInputsValid
#assert_axioms BtcLean.Tx.admissible_iff_inputsValid
#assert_axioms BtcLean.Tx.not_coinbase_of_wellFormed
#assert_axioms BtcLean.UtxoSet.checkBlockInputs_iff
#assert_axioms BtcLean.instDecidableBlockInputsValid
#assert_axioms BtcLean.Consensus.blockInputsRule_holds_iff
#assert_axioms BtcLean.UtxoSet.applyChecked_eq_some_iff_inputsValid
#assert_axioms BtcLean.UtxoSet.foldlM_applyChecked_eq_some_iff
#assert_axioms BtcLean.blockInputsValid_of_foldlM_applyChecked
#assert_axioms BtcLean.BlockInputsValid.valueOut_le

/-! ## Unspendable outputs -/

#assert_axioms BtcLean.Script.isUnspendable_iff
#assert_axioms BtcLean.UtxoSet.filteredOf_empty
#assert_axioms BtcLean.UtxoSet.FilteredOf.lookup_of_spendable
#assert_axioms BtcLean.UtxoSet.FilteredOf.lookup_of_unspendable
#assert_axioms BtcLean.UtxoSet.FilteredOf.spend
#assert_axioms BtcLean.UtxoSet.FilteredOf.apply
#assert_axioms BtcLean.UtxoSet.FilteredOf.applyTxs
#assert_axioms BtcLean.UtxoSet.filteredOf_applyTxs_empty
#assert_axioms BtcLean.Script.Token.read_opReturn
#assert_axioms BtcLean.Script.eval_of_length_gt
#assert_axioms BtcLean.Script.eval_opReturn
#assert_axioms BtcLean.Script.eval_of_isUnspendable
#assert_axioms BtcLean.Script.verifyScript_of_isUnspendable
#assert_axioms BtcLean.Script.scriptCheck_of_isUnspendable
#assert_axioms BtcLean.spentCoins?_filteredOf
#assert_axioms BtcLean.UtxoSet.filteredOf_self_iff
#assert_axioms BtcLean.UtxoSet.FilteredOf.self_applyCore
#assert_axioms BtcLean.UtxoSet.FilteredOf.self_applyTxsCore

/-! ## Core's running view inside a block -/

#assert_axioms BtcLean.UtxoSet.blockSpentCoinsCore?_eq_some_iff
#assert_axioms BtcLean.Consensus.spentCoinsAligned_of_blockSpentCoinsCore?
#assert_axioms BtcLean.UtxoSet.checkBlockInputsCore_iff
#assert_axioms BtcLean.instDecidableBlockInputsValidCore
#assert_axioms BtcLean.BlockInputsValidCore.valueOut_le
#assert_axioms BtcLean.UtxoSet.totalValue_applyCore_le
#assert_axioms BtcLean.UtxoSet.totalValue_applyTxsCore_add_le
#assert_axioms BtcLean.UtxoSet.totalValue_applyTxsCore_le_of_supplyPremisesCore
#assert_axioms BtcLean.UtxoSet.FilteredOf.inputCoins?_of_core
#assert_axioms BtcLean.UtxoSet.FilteredOf.inputCoins?_of_spendable

/-! ## Serialization -/

#assert_axioms BtcLean.Serialize.encode_injective
#assert_axioms BtcLean.Serialize.instCodecProd
#assert_axioms BtcLean.Serialize.instCodecUInt8
#assert_axioms BtcLean.Serialize.instCodecUInt16
#assert_axioms BtcLean.Serialize.instCodecUInt32
#assert_axioms BtcLean.Serialize.instCodecUInt64
#assert_axioms BtcLean.Serialize.instCodecBitVec256
#assert_axioms BtcLean.Serialize.instCodecBytes
#assert_axioms BtcLean.Bytes.val_reverse
#assert_axioms BtcLean.Bytes.reverse_reverse
#assert_axioms BtcLean.Bytes.ofListExact?_eq_some_iff
#assert_axioms BtcLean.Bytes.ofListExact?_isSome_iff
#assert_axioms BtcLean.Bytes.ofListExact?_eq_none_iff
#assert_axioms BtcLean.Bytes.ofListExact?_val
#assert_axioms BtcLean.Bytes.ofListExact?_map_reverse
#assert_axioms BtcLean.Bytes.ofListPadLeft?_eq_some_iff
#assert_axioms BtcLean.Bytes.ofListPadRight?_eq_some_iff
#assert_axioms BtcLean.Bytes.ofListPadLeft?_isSome_iff
#assert_axioms BtcLean.Bytes.ofListPadRight?_isSome_iff
#assert_axioms BtcLean.Bytes.ofListPadLeft?_eq_none_iff
#assert_axioms BtcLean.Bytes.ofListPadRight?_eq_none_iff
#assert_axioms BtcLean.Bytes.parts_of_ofListPadLeft?
#assert_axioms BtcLean.Bytes.parts_of_ofListPadRight?
#assert_axioms BtcLean.Bytes.head?_of_ofListPadLeft?
#assert_axioms BtcLean.Bytes.getLast?_of_ofListPadRight?
#assert_axioms BtcLean.Bytes.ofListPadLeft?_map_reverse
#assert_axioms BtcLean.Bytes.ofListTruncateLeft?_eq_some_iff
#assert_axioms BtcLean.Bytes.ofListTruncateRight?_eq_some_iff
#assert_axioms BtcLean.Bytes.ofListTruncateLeft?_isSome_iff
#assert_axioms BtcLean.Bytes.ofListTruncateRight?_isSome_iff
#assert_axioms BtcLean.Bytes.ofListTruncateLeft?_eq_none_iff
#assert_axioms BtcLean.Bytes.ofListTruncateRight?_eq_none_iff
#assert_axioms BtcLean.Bytes.ofListTruncateLeft?_map_reverse
#assert_axioms BtcLean.Bytes.ofListTruncateLeft?_of_ofListPadLeft?
#assert_axioms BtcLean.Bytes.ofListTruncateRight?_of_ofListPadRight?
#assert_axioms BtcLean.Bytes.ofList_left_exactly_one
#assert_axioms BtcLean.Bytes.ofList_right_exactly_one
#assert_axioms BtcLean.Bytes.ofListPad_isSome_eq
#assert_axioms BtcLean.Bytes.ofListTruncate_isSome_eq
#assert_axioms BtcLean.CompactSize.decode_encode
#assert_axioms BtcLean.CompactSize.decode_canonical
#assert_axioms BtcLean.CompactSize.encode_length_le
#assert_axioms BtcLean.Serialize.instCodecCountedList

/-! ## Scripts -/

#assert_axioms BtcLean.instCodecScript

/-! ## Transactions -/

#assert_axioms BtcLean.instCodecOutPoint
#assert_axioms BtcLean.instCodecTxIn
#assert_axioms BtcLean.instCodecTxOut
#assert_axioms BtcLean.instCodecTxBody
#assert_axioms BtcLean.decodeTx_encodeTx
#assert_axioms BtcLean.decodeTx_canonical
#assert_axioms BtcLean.instCodecTx

/-! ## Blocks -/

#assert_axioms BtcLean.instCodecBlockHeader
#assert_axioms BtcLean.BlockHeader.encode_length
#assert_axioms BtcLean.instCodecBlock

/-! ## Cryptography

  SHA-256 is a concrete computable `def`, not a verified theorem, but it is
  load-bearing — so the audit guards it against a stray `sorry` or a sneaked-in
  `native_decide`. Auditing `sha256d` covers `sha256` transitively. -/

#assert_axioms Tests.CollisionScope.global_collision_exists
#assert_axioms Tests.CollisionScope.global_collision_does_not_supply_scoped_collision
#assert_axioms Tests.CollisionScope.global_collision_does_not_supply_same_position_collision
#assert_axioms Tests.CollisionScope.txid_body_eq_of_no_relevant_collision
#assert_axioms BtcLean.Collision.comp
#assert_axioms BtcLean.CollisionResistant.injective
#assert_axioms BtcLean.CollisionResistant.comp
#assert_axioms BtcLean.Collision.comp_inner
#assert_axioms BtcLean.CollisionResistant.of_comp
#assert_axioms BtcLean.Sha256.sha256d
#assert_axioms BtcLean.Sha256.sha256d_length
#assert_axioms BtcLean.Sha256.collisionResistant_sha256d
#assert_axioms BtcLean.Sha256.collisionResistant_sha256_of_sha256d
#assert_axioms BtcLean.Sha256.collisionResistant_sha256_iff_sha256d
#assert_axioms BtcLean.instCodecHash256
#assert_axioms BtcLean.Hash256.encode_length

/-! ## Script hashes and secp256k1 -/

#assert_axioms BtcLean.Sha1.sha1_length
#assert_axioms BtcLean.Ripemd160.ripemd160_length
#assert_axioms BtcLean.Hash160.hash160_length
#assert_axioms BtcLean.HmacSha256.hmacSha256
#assert_axioms BtcLean.HmacSha256.hmacSha256_length
#assert_axioms BtcLean.Shrincs.toBytesBE_length
#assert_axioms BtcLean.Shrincs.fromBytesBE_toBytesBE
#assert_axioms BtcLean.Shrincs.toBytesBE_injective
#assert_axioms BtcLean.Shrincs.slice_length
#assert_axioms BtcLean.Shrincs.wotsTwChainCount_eq
#assert_axioms BtcLean.Shrincs.wotsCChainCount_eq
#assert_axioms BtcLean.Shrincs.wotsCConstantSum_eq
#assert_axioms BtcLean.Shrincs.shrincsSlSignatureSize_eq
#assert_axioms BtcLean.Shrincs.shrincsSfSignatureSizeMin_eq
#assert_axioms BtcLean.Shrincs.shrincsSfSignatureSizeMax_eq
#assert_axioms BtcLean.Shrincs.bxmssMaxDepth_le_fxmssIndexBits
#assert_axioms BtcLean.Shrincs.shrincsSfSignatureSizeMax_lt
#assert_axioms BtcLean.Shrincs.hashH_length
#assert_axioms BtcLean.Shrincs.hMsgSf_length
#assert_axioms BtcLean.Shrincs.shrincsKeygen
#assert_axioms BtcLean.Shrincs.shrincsSign
#assert_axioms BtcLean.Shrincs.shrincsVerify
#assert_axioms BtcLean.Shrincs.slice_concat
#assert_axioms BtcLean.Shrincs.base2b_length
#assert_axioms BtcLean.Shrincs.base2b_lt
#assert_axioms BtcLean.Shrincs.chainSteps_add
#assert_axioms BtcLean.Shrincs.Address.toBytes_length
#assert_axioms BtcLean.Shrincs.Address.toBytes_injective
#assert_axioms BtcLean.Shrincs.wotsTwSign_length
#assert_axioms BtcLean.Shrincs.wotsCSign_length
#assert_axioms BtcLean.Shrincs.xmssSign_length
#assert_axioms BtcLean.Shrincs.hypertreeSign_length
#assert_axioms BtcLean.Shrincs.forsSign_length
#assert_axioms BtcLean.Shrincs.slhDsaSign_length
#assert_axioms BtcLean.Shrincs.fxmssSign_length
#assert_axioms BtcLean.Shrincs.shrincsKeygen_length
#assert_axioms BtcLean.Shrincs.chainSteps_trans
#assert_axioms BtcLean.Shrincs.wotsTwPubkeyFromSig_wotsTwSign
#assert_axioms BtcLean.Shrincs.wotsCMapDigest_of_grind
#assert_axioms BtcLean.Shrincs.wotsCPubkeyFromSig_wotsCSign
#assert_axioms BtcLean.Shrincs.merkleAuthRoot_concat
#assert_axioms BtcLean.Shrincs.xmssPubkeyFromSig_xmssSign
#assert_axioms BtcLean.Shrincs.forsPubkeyFromSig_forsSign
#assert_axioms BtcLean.Shrincs.fxmssPubkeyFromSig_fxmssSign
#assert_axioms BtcLean.Shrincs.hypertreeVerify_hypertreeSign
#assert_axioms BtcLean.Shrincs.slhDsaVerify_slhDsaSign
#assert_axioms BtcLean.Shrincs.shrincsVerify_shrincsSign
#assert_axioms BtcLean.Shrincs.Address.wotsCGrind_toBytes_take_ten
#assert_axioms BtcLean.Shrincs.wotsTwPubkeyGenWith_congr
#assert_axioms BtcLean.Shrincs.wotsCSignWith_congr
#assert_axioms BtcLean.Shrincs.wotsCPubkeyFromSigWith_congr
#assert_axioms BtcLean.Shrincs.xmssNodeWith_congr
#assert_axioms BtcLean.Shrincs.forsNodeWith_congr
#assert_axioms BtcLean.Shrincs.fxmssNodeWith_congr
#assert_axioms BtcLean.Shrincs.fxmssSignWith_congr
#assert_axioms BtcLean.Shrincs.fxmssPubkeyFromSigWith_congr
#assert_axioms BtcLean.Shrincs.hypertreeSignWith_congr
#assert_axioms BtcLean.Shrincs.hypertreeVerifyWith_congr
#assert_axioms BtcLean.Shrincs.slhDsaSignWith_congr
#assert_axioms BtcLean.Shrincs.slhDsaVerifyWith_congr
#assert_axioms BtcLean.Shrincs.shrincsKeygenWith_tweak
#assert_axioms BtcLean.Shrincs.shrincsSignWith_tweak
#assert_axioms BtcLean.Shrincs.shrincsVerifyWith_tweak
#assert_axioms BtcLean.Shrincs.shrincsKeygenWith_eq_shrincsKeygen
#assert_axioms BtcLean.Shrincs.shrincsSignWith_eq_shrincsSign
#assert_axioms BtcLean.Shrincs.shrincsVerifyWith_eq_shrincsVerify
#assert_axioms BtcLean.Shrincs.shrincsSfLeafSelect_counter_overflow
#assert_axioms BtcLean.Shrincs.shrincsSfLeafSelect_leaf_lt
#assert_axioms BtcLean.Shrincs.fromBytesBE_lt
#assert_axioms BtcLean.Secp256k1.fieldPrime_eq
#assert_axioms BtcLean.Secp256k1.powMod_eq
#assert_axioms BtcLean.Secp256k1.powModFuel_eq_powMod
#assert_axioms BtcLean.Secp256k1.prime_of_lucasCheck
#assert_axioms BtcLean.Secp256k1.fieldPrime_prime
#assert_axioms BtcLean.Secp256k1.groupOrder_prime
#assert_axioms BtcLean.Secp256k1.Field.natCast_inj
#assert_axioms BtcLean.Secp256k1.Field.natCast_add
#assert_axioms BtcLean.Secp256k1.Field.natCast_mul
#assert_axioms BtcLean.Secp256k1.Field.natCast_sub
#assert_axioms BtcLean.Secp256k1.Field.natCast_powMod
#assert_axioms BtcLean.Secp256k1.Field.natCast_inv
#assert_axioms BtcLean.Secp256k1.Field.mul_inv
#assert_axioms BtcLean.Secp256k1.Field.natCast_sqrtCandidate_sq
#assert_axioms BtcLean.Secp256k1.Field.mul_sqrtCandidate
#assert_axioms BtcLean.Secp256k1.Point.onCurve_affine_iff
#assert_axioms BtcLean.Secp256k1.Point.nonsingular_of_equation
#assert_axioms BtcLean.Secp256k1.Point.toMathlib_injective
#assert_axioms BtcLean.Secp256k1.Point.toMathlib_eq_zero_iff
#assert_axioms BtcLean.Secp256k1.Point.toMathlib_neg
#assert_axioms BtcLean.Secp256k1.Point.add_onCurve
#assert_axioms BtcLean.Secp256k1.Point.toMathlib_add
#assert_axioms BtcLean.Secp256k1.Point.double_eq_add
#assert_axioms BtcLean.Secp256k1.Point.smul_onCurve
#assert_axioms BtcLean.Secp256k1.Point.toMathlib_smul
#assert_axioms BtcLean.Secp256k1.Point.add_comm
#assert_axioms BtcLean.Secp256k1.Point.add_assoc
#assert_axioms BtcLean.Secp256k1.Point.add_neg_self
#assert_axioms BtcLean.Secp256k1.Point.neg_add_self
#assert_axioms BtcLean.Secp256k1.Point.smul_one
#assert_axioms BtcLean.Secp256k1.Point.smul_add
#assert_axioms BtcLean.Secp256k1.Point.smul_mul
#assert_axioms BtcLean.Secp256k1.Point.smul_neg
#assert_axioms BtcLean.Secp256k1.Point.smul_groupOrder_generator
#assert_axioms BtcLean.Secp256k1.Point.addOrderOf_toMathlib_generator
#assert_axioms BtcLean.Secp256k1.Point.smul_generator_eq_infinity_iff
#assert_axioms BtcLean.Secp256k1.Point.smul_infinity
#assert_axioms BtcLean.Secp256k1.Point.smul_mod_groupOrder
#assert_axioms BtcLean.Secp256k1.Point.smul_groupOrder_sub
#assert_axioms BtcLean.Secp256k1.Point.smul_generator_groupOrder
#assert_axioms BtcLean.Secp256k1.pointCode_injective
#assert_axioms BtcLean.Secp256k1.natCard_point_le
#assert_axioms BtcLean.Secp256k1.neg_seven_not_cube
#assert_axioms BtcLean.Secp256k1.addOrderOf_ne_two
#assert_axioms BtcLean.Secp256k1.natCard_point
#assert_axioms BtcLean.Secp256k1.Point.smul_groupOrder_of_onCurve
#assert_axioms BtcLean.Secp256k1.Point.exists_smul_generator_eq
#assert_axioms BtcLean.Secp256k1.Ecdsa.natCast_scalarInv
#assert_axioms BtcLean.Secp256k1.Ecdsa.mul_scalarInv
#assert_axioms BtcLean.Secp256k1.Ecdsa.verify_eq_true_of_mul_eq
#assert_axioms BtcLean.Secp256k1.Ecdsa.sign_lt
#assert_axioms BtcLean.Secp256k1.Ecdsa.verify_sign
#assert_axioms BtcLean.Secp256k1.Ecdsa.verify_sign_sub
#assert_axioms BtcLean.Secp256k1.Ecdsa.verifyLowS_sign
#assert_axioms BtcLean.Secp256k1.Ecdsa.verifyEncoded_sign
#assert_axioms BtcLean.Secp256k1.Field.eq_or_eq_neg_of_mul_self
#assert_axioms BtcLean.Secp256k1.liftX_of_onCurve
#assert_axioms BtcLean.Secp256k1.Schnorr.smul_evenScalar
#assert_axioms BtcLean.Secp256k1.Schnorr.verify_signWithNonce
#assert_axioms BtcLean.Secp256k1.Schnorr.verify_sign
#assert_axioms BtcLean.Script.Taproot.tweakPubKey_eq_serializeXOnly_tweakSecKey
#assert_axioms BtcLean.Script.Taproot.verify_signWithNonce_tweakSecKey
#assert_axioms BtcLean.Script.Taproot.ControlBlock.build_length
#assert_axioms BtcLean.Script.Taproot.ControlBlock.parse_build
#assert_axioms BtcLean.Script.Taproot.ControlBlock.verifyScriptPath_build
#assert_axioms BtcLean.Secp256k1.natOfBytes_bytesOfNat
#assert_axioms BtcLean.Secp256k1.Point.generator_onCurve
#assert_axioms BtcLean.Secp256k1.Point.neg_onCurve
#assert_axioms BtcLean.Secp256k1.liftX_onCurve
#assert_axioms BtcLean.Secp256k1.liftX_hasEvenY
#assert_axioms BtcLean.Secp256k1.parseSec1_onCurve
#assert_axioms BtcLean.Secp256k1.parseSec1_serializeUncompressed
#assert_axioms BtcLean.Secp256k1.parseSec1_serializeHybrid
#assert_axioms BtcLean.Secp256k1.liftXWithParity_of_onCurve
#assert_axioms BtcLean.Secp256k1.parseSec1_serializeCompressed
#assert_axioms BtcLean.Secp256k1.Der.natOfBytes_minimalBytesOfNat
#assert_axioms BtcLean.Secp256k1.Der.natOfBytes_integerContent
#assert_axioms BtcLean.Secp256k1.Der.minimalInteger_integerContent
#assert_axioms BtcLean.Secp256k1.Der.parseStrict_encode
#assert_axioms BtcLean.Secp256k1.Der.isStrict_encode
#assert_axioms BtcLean.Secp256k1.Der.parseLax_encode
#assert_axioms BtcLean.Secp256k1.Ecdsa.verifyEncoded_encode_sign_of_parseSec1
#assert_axioms BtcLean.Secp256k1.Ecdsa.verifyEncoded_encode_sign_compressed
#assert_axioms BtcLean.Secp256k1.Ecdsa.verifyEncoded_encode_sign_uncompressed
#assert_axioms BtcLean.Secp256k1.Ecdsa.verifyEncoded_encode_sign_hybrid
#assert_axioms BtcLean.Secp256k1.taggedHash_length
#assert_axioms BtcLean.Secp256k1.Schnorr.verify_eq_false_of_pubkey_length_ne
#assert_axioms BtcLean.Secp256k1.Schnorr.verify_eq_false_of_sig_length_ne
#assert_axioms BtcLean.Secp256k1.Der.isValidSignatureEncoding_append_singleton
#assert_axioms BtcLean.Secp256k1.Der.length_le_of_isStrict
#assert_axioms BtcLean.Secp256k1.Der.le_length_of_isStrict
#assert_axioms BtcLean.Secp256k1.Der.isStrict_iff_parseStrict_isSome
#assert_axioms BtcLean.Secp256k1.Der.parseLax_of_parseStrict
#assert_axioms BtcLean.Secp256k1.Der.parseLax_eq_parseStrict
#assert_axioms BtcLean.Secp256k1.Der.parseLax_lt
#assert_axioms BtcLean.Secp256k1.Ecdsa.verify_eq_false_of_r_eq_zero
#assert_axioms BtcLean.Secp256k1.Ecdsa.verify_eq_false_of_s_eq_zero
#assert_axioms BtcLean.Secp256k1.Ecdsa.verify_eq_false_of_le_r
#assert_axioms BtcLean.Secp256k1.Ecdsa.verify_eq_false_of_le_s
#assert_axioms BtcLean.Secp256k1.Ecdsa.verifyLowS_sub
#assert_axioms BtcLean.Secp256k1.Ecdsa.verifyEncoded_eq_verifyLowS
#assert_axioms BtcLean.Secp256k1.Ecdsa.verifyEncoded_eq_of_parseLax_sub
#assert_axioms BtcLean.Secp256k1.Ecdsa.verifyEncoded_eq_false_of_not_isStrict


/-! ## Transaction ids -/

#assert_axioms BtcLean.Tx.txid_binding
#assert_axioms BtcLean.Tx.wtxid_binding
#assert_axioms BtcLean.Tx.map_wtxid_binding
#assert_axioms BtcLean.Tx.wtxid_legacy
#assert_axioms BtcLean.Tx.wtxid_empty

/-! ## The chainstate -/

#assert_axioms Finmap.insert_erase
#assert_axioms BtcLean.UtxoSet.lookup_spend_of_mem
#assert_axioms BtcLean.UtxoSet.lookup_spend_of_notMem
#assert_axioms BtcLean.UtxoSet.spend_perm
#assert_axioms BtcLean.UtxoSet.mem_spend
#assert_axioms BtcLean.UtxoSet.lookup_create_of_notMem
#assert_axioms BtcLean.UtxoSet.lookup_create_of_mem
#assert_axioms BtcLean.UtxoSet.mem_create
#assert_axioms BtcLean.UtxoSet.totalValue_insert
#assert_axioms BtcLean.UtxoSet.totalValue_erase
#assert_axioms BtcLean.UtxoSet.totalValue_spend
#assert_axioms BtcLean.UtxoSet.totalValue_create
#assert_axioms BtcLean.UtxoSet.lookup_apply_of_mem_creates
#assert_axioms BtcLean.UtxoSet.lookup_apply_output
#assert_axioms BtcLean.UtxoSet.lookup_apply_of_mem_spends
#assert_axioms BtcLean.UtxoSet.lookup_apply_of_notMem
#assert_axioms BtcLean.UtxoSet.totalValue_apply

/-! ## Block hashes -/

#assert_axioms BtcLean.BlockHeader.hash_binding

/-! ## The chain -/

#assert_axioms BtcLean.Chain.toList_append
#assert_axioms BtcLean.Chain.isChain_toList
#assert_axioms BtcLean.Chain.tip_commits_prefix
#assert_axioms BtcLean.Chain.tip_commits

/-! ## Consensus: transaction premises -/

#assert_axioms BtcLean.Tx.isWellFormed_iff
#assert_axioms BtcLean.Tx.coinbaseWellFormed_iff
#assert_axioms BtcLean.Tx.strippedSize_bound_iff_core
#assert_axioms BtcLean.Tx.WellFormed.outputs_length_le
#assert_axioms BtcLean.Coin.isMature_iff
#assert_axioms BtcLean.Consensus.LockTime.isPast_iff
#assert_axioms BtcLean.Consensus.LockTime.ofUInt32_past_iff
#assert_axioms BtcLean.TxBody.isLockTimeSatisfied_iff
#assert_axioms BtcLean.TxBody.lockTimeSatisfied_iff_core
#assert_axioms BtcLean.Tx.spentCoins_aligned
#assert_axioms BtcLean.Tx.spentCoins_length
#assert_axioms BtcLean.Tx.isAdmissible_iff
#assert_axioms BtcLean.Tx.creates_do_not_overwrite_after_spend
#assert_axioms BtcLean.UtxoSet.totalValue_apply_of_admissible
#assert_axioms BtcLean.UtxoSet.totalValue_apply_le_of_admissible
#assert_axioms BtcLean.UtxoSet.applyChecked_eq_some_iff

/-! ## The merkle tree -/

#assert_axioms BtcLean.Merkle.combine_binding
#assert_axioms BtcLean.Merkle.root_binding_of_length_eq
#assert_axioms BtcLean.Merkle.root_binding_of_canonical
#assert_axioms BtcLean.Block.merkleCommits

/-! ## The witness commitment -/

#assert_axioms BtcLean.witnessCommitment_binding
#assert_axioms BtcLean.Block.witnessRoot_binding
#assert_axioms BtcLean.Block.witnessCommits_binding
#assert_axioms BtcLean.Block.witnessCommits

/-! ## btcd absolute finality -/

#assert_axioms BtcLean.Impl.Btcd.rangeIndex_progress
#assert_axioms BtcLean.Impl.Btcd.rangeIndex_wellFounded
#assert_axioms BtcLean.Impl.Btcd.scanSequences_bounded
#assert_axioms BtcLean.Impl.Btcd.scanSequences_result
#assert_axioms BtcLean.Impl.Btcd.finality_eq_isLockTimeSatisfied
#assert_axioms BtcLean.Impl.Btcd.RiscV.executesFinality
#assert_axioms BtcLean.Impl.Btcd.RiscV.returns_isLockTimeSatisfied
#assert_axioms BtcLean.Impl.ISA.RV64.step_of_decodeAt
#assert_axioms BtcLean.Impl.ISA.RV64.read_image
#assert_axioms BtcLean.Impl.ISA.RV64.decodeAt_bounds
#assert_axioms BtcLean.Impl.ISA.RV64.fetch_of_decodeAt
#assert_axioms BtcLean.Impl.ISA.RV64.step_eq_fetch
#assert_axioms BtcLean.Impl.ISA.RV64.checked_of_decodeAt
#assert_axioms BtcLean.Impl.ISA.RV64.CheckedTrace.reaches
#assert_axioms BtcLean.Impl.ISA.RV64.CheckedTrace.frame
#assert_axioms BtcLean.Impl.ISA.RV64.CheckedTrace.mapped
#assert_axioms BtcLean.Impl.ISA.RV64.CheckedTrace.mono
#assert_axioms BtcLean.Impl.ISA.RV64.Returns.call
#assert_axioms BtcLean.Impl.ISA.RV64.Returns.loop
#assert_axioms BtcLean.Impl.ISA.RV64.finishes_block
#assert_axioms BtcLean.Impl.ISA.RV64.arrives_block
#assert_axioms BtcLean.Impl.ISA.RV64.executesFinality
#assert_axioms BtcLean.Impl.ISA.RV64.returns_isLockTimeSatisfied
#assert_axioms BtcLean.Impl.ISA.RV64.both_layouts
#assert_axioms BtcLean.Impl.ISA.X86.decodeAt_first
#assert_axioms BtcLean.Impl.ISA.X86.firstDecode_stable
#assert_axioms BtcLean.Impl.ISA.X86.firstDecode_congr
#assert_axioms BtcLean.Impl.ISA.X86.parcels_eq_slice
#assert_axioms BtcLean.Impl.ISA.X86.fetch_of_decodeAt
#assert_axioms BtcLean.Impl.ISA.X86.btcd_boundaries
#assert_axioms BtcLean.Impl.ISA.X86.core_boundaries
#assert_axioms BtcLean.Impl.ISA.X86.step_of_decodeAt
#assert_axioms BtcLean.Impl.ISA.X86.finishes_block
#assert_axioms BtcLean.Impl.ISA.X86.executesFinality
#assert_axioms BtcLean.Impl.ISA.X86.returns_isLockTimeSatisfied
#assert_axioms BtcLean.Impl.ISA.RV64.same_finality_bytes
#assert_axioms BtcLean.Impl.ISA.RV64.btcd_decode_counts
#assert_axioms BtcLean.Impl.ISA.RV64.core_decode_counts

/-! ## Script tokenization and the linked btcd separator -/

#assert_axioms BtcLean.Script.Token.read_consumes
#assert_axioms BtcLean.Script.Token.read_progress
#assert_axioms BtcLean.Script.castToBool_zero_cons
#assert_axioms BtcLean.Script.castToBool_zeros
#assert_axioms BtcLean.Script.castToBool_negative_zero
#assert_axioms BtcLean.Script.castToBool_nonzero_prefix
#assert_axioms BtcLean.Script.castToBool_false_iff
#assert_axioms BtcLean.Script.ScriptNum.decode_encode
#assert_axioms BtcLean.Script.ScriptNum.isMinimal_encode
#assert_axioms BtcLean.Script.ScriptNum.encode_decode_of_isMinimal
#assert_axioms BtcLean.Script.ScriptNum.isMinimal_iff_exists_encode
#assert_axioms BtcLean.Script.ScriptNum.encode_injective
#assert_axioms BtcLean.Script.ScriptNum.encode_length_le
#assert_axioms BtcLean.Script.ScriptNum.abs_decode_lt
#assert_axioms BtcLean.Script.ScriptNum.castToBool_eq_decide_decode_ne_zero
#assert_axioms BtcLean.Script.ScriptNum.read_eq_some_iff
#assert_axioms BtcLean.Script.ScriptNum.read_eq_none_iff
#assert_axioms BtcLean.Script.ScriptNum.abs_lt_of_read_eq_some
#assert_axioms BtcLean.Script.ScriptNum.encode_eq_of_read_true_eq_some
#assert_axioms BtcLean.Script.Sighash.findAndDelete_nil
#assert_axioms BtcLean.Script.Sighash.findAndDelete_of_not_infix
#assert_axioms BtcLean.Script.Sighash.findAndDelete_self
#assert_axioms BtcLean.Script.Sighash.findAndDelete_length_le
#assert_axioms BtcLean.Script.Sighash.legacy_of_length_le_index
#assert_axioms BtcLean.Script.Sighash.legacy_single_bug
#assert_axioms BtcLean.Script.Sighash.legacy_eq_digest
#assert_axioms BtcLean.Script.Sighash.legacy_eq_of_inputCommitments
#assert_axioms BtcLean.Script.Sighash.legacy_anyoneCanPay_eq
#assert_axioms BtcLean.Script.Sighash.legacy_none_eq
#assert_axioms BtcLean.Script.Sighash.legacy_single_eq
#assert_axioms BtcLean.Script.Sighash.witnessV0_eq_digest
#assert_axioms BtcLean.Script.Sighash.witnessV0Preimage_eq
#assert_axioms BtcLean.Script.Sighash.witnessV0_eq_of_inputCommitments
#assert_axioms BtcLean.Script.Sighash.witnessV0_anyoneCanPay_eq
#assert_axioms BtcLean.Script.Sighash.witnessV0_none_eq
#assert_axioms BtcLean.Script.Sighash.witnessV0_single_eq
#assert_axioms BtcLean.Script.Taproot.tapLeafHash_length
#assert_axioms BtcLean.Script.Taproot.tapBranchHash_comm
#assert_axioms BtcLean.Script.Taproot.tapTweak_length
#assert_axioms BtcLean.Script.Taproot.ControlBlock.parse_isSome_iff
#assert_axioms BtcLean.Script.Taproot.verifyScriptPath_eq_true_iff
#assert_axioms BtcLean.Script.Taproot.annex?_eq_some_iff
#assert_axioms BtcLean.Script.Sighash.Taproot.taproot_eq_some
#assert_axioms BtcLean.Script.Sighash.Taproot.taproot_eq_none_of_not_messageDefined
#assert_axioms BtcLean.Script.Sighash.Taproot.taproot_eq_none_of_isValidHashType_eq_false
#assert_axioms BtcLean.Script.Sighash.Taproot.taproot_anyoneCanPay_eq
#assert_axioms BtcLean.Script.Sighash.Taproot.taproot_none_eq
#assert_axioms BtcLean.Script.Sighash.Taproot.taproot_eq_of_body_eq
#assert_axioms BtcLean.Script.Interpreter.eval_nil
#assert_axioms BtcLean.Script.Interpreter.eval_of_length_gt
#assert_axioms BtcLean.Script.Interpreter.eval_stackCount_le
#assert_axioms BtcLean.Script.Interpreter.eval_fits
#assert_axioms BtcLean.Script.Interpreter.run_fits
#assert_axioms BtcLean.Script.Interpreter.eval_congr_checker
#assert_axioms BtcLean.Script.SignatureChecker.AgreeOn.append
#assert_axioms BtcLean.Script.SignatureChecker.answer_ecdsa
#assert_axioms BtcLean.Script.SignatureChecker.answer_schnorr
#assert_axioms BtcLean.Script.SignatureChecker.answer_lockTime
#assert_axioms BtcLean.Script.SignatureChecker.answer_sequence
#assert_axioms BtcLean.Script.Interpreter.checkSignature_congr
#assert_axioms BtcLean.Script.Interpreter.matchSignatures_congr
#assert_axioms BtcLean.Script.Interpreter.checkMultiSig_congr
#assert_axioms BtcLean.Script.Interpreter.execute_congr
#assert_axioms BtcLean.Script.Interpreter.step_congr
#assert_axioms BtcLean.Script.Interpreter.run_congr
#assert_axioms BtcLean.Script.evalState_congr_queries
#assert_axioms BtcLean.Script.eval_congr_queries
#assert_axioms BtcLean.Script.evalQueries_congr
#assert_axioms BtcLean.Script.verifyLegacyStacks_congr_queries
#assert_axioms BtcLean.Script.verifyLegacy_congr_queries
#assert_axioms BtcLean.Script.verifyLegacyQueries_congr
#assert_axioms BtcLean.Script.executeWitnessScript_congr_queries
#assert_axioms BtcLean.Script.executeWitnessScriptQueries_congr
#assert_axioms BtcLean.Script.SpendContext.signatureChecker_eq_spendChecker
#assert_axioms BtcLean.Script.SpendChecker.AgreeOn.append
#assert_axioms BtcLean.Script.SpendChecker.answer_schnorr
#assert_axioms BtcLean.Script.SpendChecker.agreeOn_lift
#assert_axioms BtcLean.Script.verifyTaproot_eq_verifyTaprootBy
#assert_axioms BtcLean.Script.verifyWitnessProgram_eq_verifyWitnessProgramBy
#assert_axioms BtcLean.Script.verifyPayToScriptHash_eq_verifyPayToScriptHashBy
#assert_axioms BtcLean.Script.verifyScript_eq_verifyScriptBy
#assert_axioms BtcLean.Script.scriptCheck_eq_scriptCheckBy
#assert_axioms BtcLean.Script.verifyTaprootBy_congr_queries
#assert_axioms BtcLean.Script.verifyTaprootQueries_congr
#assert_axioms BtcLean.Script.verifyWitnessProgramBy_congr_queries
#assert_axioms BtcLean.Script.verifyWitnessProgramQueries_congr
#assert_axioms BtcLean.Script.verifyPayToScriptHashBy_congr_queries
#assert_axioms BtcLean.Script.verifyPayToScriptHashQueries_congr
#assert_axioms BtcLean.Script.verifyScriptBy_congr_queries
#assert_axioms BtcLean.Script.verifyScriptQueries_congr
#assert_axioms BtcLean.Script.scriptCheckBy_congr_queries
#assert_axioms BtcLean.Script.scriptCheckQueries_congr
#assert_axioms BtcLean.Script.verifyScript_congr_queries
#assert_axioms BtcLean.Script.scriptCheck_congr_queries
#assert_axioms BtcLean.Script.Strategy.run_congr
#assert_axioms BtcLean.Script.Strategy.path_congr
#assert_axioms BtcLean.Script.Strategy.run_bind
#assert_axioms BtcLean.Script.Strategy.path_bind
#assert_axioms BtcLean.Script.Strategy.run_translate
#assert_axioms BtcLean.Script.Strategy.path_translate
#assert_axioms BtcLean.Script.run_evalStrategy
#assert_axioms BtcLean.Script.path_evalStrategy
#assert_axioms BtcLean.Script.run_verifyScriptStrategy
#assert_axioms BtcLean.Script.path_verifyScriptStrategy
#assert_axioms BtcLean.Script.run_scriptCheckStrategy
#assert_axioms BtcLean.Script.path_scriptCheckStrategy
#assert_axioms BtcLean.Script.run_verifyScriptStrategy_spendChecker
#assert_axioms BtcLean.Script.run_scriptCheckStrategy_spendChecker
#assert_axioms BtcLean.Consensus.inputScriptsCheck_iff
#assert_axioms BtcLean.Consensus.blockScriptsRule_holds_iff
#assert_axioms BtcLean.Script.connectBlockScriptsRule_holds_iff
#assert_axioms BtcLean.Script.mainnet_connectBlockScriptsRule_holds_iff_of_ne
#assert_axioms BtcLean.Script.mainnet_connectBlockScriptsRule_holds_iff_of_segwit_le
#assert_axioms BtcLean.Script.connectBlockScriptsRule_check_eq_false_of_length_ne
#assert_axioms BtcLean.Tx.spentCoins?_eq_some_iff
#assert_axioms BtcLean.Tx.spentCoins?_eq_none_iff
#assert_axioms BtcLean.UtxoSet.blockSpentCoins?_eq_some_iff
#assert_axioms BtcLean.UtxoSet.blockSpentCoins?_eq_none_iff
#assert_axioms BtcLean.Script.Interpreter.eval_directPush
#assert_axioms BtcLean.Script.Interpreter.eval_dup_drop
#assert_axioms BtcLean.Script.Interpreter.run_skipped
#assert_axioms BtcLean.Script.Interpreter.run_zero_if_endIf
#assert_axioms BtcLean.Script.SpendContext.checkEcdsa_nil
#assert_axioms BtcLean.Script.SpendContext.checkSchnorrSignature_eq_ok_iff
#assert_axioms BtcLean.Script.SpendContext.checkSchnorrSignature_eq_of_body_eq
#assert_axioms BtcLean.Script.SpendContext.signatureChecker_eq_of_body_eq
#assert_axioms BtcLean.Script.SpendContext.checkSchnorrSignature_error
#assert_axioms BtcLean.Script.SpendContext.signatureChecker_checkSchnorr
#assert_axioms BtcLean.Script.SpendContext.checkLockTime_final
#assert_axioms BtcLean.Script.SpendContext.checkSequence_version_lt
#assert_axioms BtcLean.Script.scriptCheck_of_length_ne
#assert_axioms BtcLean.Script.scriptCheck_of_length_le_index
#assert_axioms BtcLean.Script.scriptCheck_eq
#assert_axioms BtcLean.Script.verifyLegacy_eq_ok_iff
#assert_axioms BtcLean.Script.verifyScript_none
#assert_axioms BtcLean.Script.verifyScript_none_witness
#assert_axioms BtcLean.Script.verifyScript_v0_wrongLength
#assert_axioms BtcLean.Script.verifyWitnessProgram_upgradable
#assert_axioms BtcLean.Script.verifyScript_upgradable
#assert_axioms BtcLean.Script.verifyWitnessProgram_keyPath_eq_ok_iff
#assert_axioms BtcLean.Script.castToBool_serializeXOnly
#assert_axioms BtcLean.Script.tweakPubKey_length_castToBool
#assert_axioms BtcLean.Script.signWithNonce_length
#assert_axioms BtcLean.Script.verifyScript_keyPath_tweakSecKey
#assert_axioms BtcLean.Script.scriptCheck_keyPath_tweakSecKey
#assert_axioms BtcLean.Script.scriptCheck_keyPath_tweakSecKey_default
#assert_axioms BtcLean.Script.scriptCheck_keyPath_tweakSecKey_explicit
#assert_axioms BtcLean.Script.annex?_build_eq_none
#assert_axioms BtcLean.Script.verifyTaproot_scriptPath_build
#assert_axioms BtcLean.Script.scan_singleKeyTapscript
#assert_axioms BtcLean.Script.executeWitnessScript_singleKeyTapscript
#assert_axioms BtcLean.Script.signatureChecker_checkSchnorr_signWithNonce
#assert_axioms BtcLean.Script.verifyScript_singleKeyTapscript
#assert_axioms BtcLean.Script.scriptCheck_singleKeyTapscript
#assert_axioms BtcLean.Script.scriptCheck_singleKeyTapscript_default
#assert_axioms BtcLean.Script.scriptCheck_singleKeyTapscript_explicit
#assert_axioms BtcLean.Script.run_checkSigChunk
#assert_axioms BtcLean.Script.run_checkSigAddChunk
#assert_axioms BtcLean.Script.run_checkSigAddChain
#assert_axioms BtcLean.Script.run_numEqualThreshold
#assert_axioms BtcLean.Script.scan_thresholdTapscript
#assert_axioms BtcLean.Script.executeWitnessScript_thresholdTapscript
#assert_axioms BtcLean.Script.verifyScript_thresholdTapscript
#assert_axioms BtcLean.Script.scriptCheck_thresholdTapscript
#assert_axioms BtcLean.Script.annex?_append_annex
#assert_axioms BtcLean.Script.stripAnnex_append_annex
#assert_axioms BtcLean.Script.verifyScript_keyPath_tweakSecKey_annex
#assert_axioms BtcLean.Script.scriptCheck_keyPath_tweakSecKey_annex
#assert_axioms BtcLean.Script.verifyTaproot_scriptPath_build_annex
#assert_axioms BtcLean.Script.signatureChecker_checkSchnorr_signWithNonce_annex
#assert_axioms BtcLean.Script.verifyScript_singleKeyTapscript_annex
#assert_axioms BtcLean.Script.scriptCheck_singleKeyTapscript_annex
#assert_axioms BtcLean.Script.pushInt64_nat_of_le
#assert_axioms BtcLean.Script.pushInt64_nat_of_lt
#assert_axioms BtcLean.Script.thresholdTapscriptMinimal_eq_thresholdTapscript
#assert_axioms BtcLean.Script.run_pushInt64_nat
#assert_axioms BtcLean.Script.run_numEqualThresholdMinimal
#assert_axioms BtcLean.Script.reflTransGen_passesToken_pushInt64_nat
#assert_axioms BtcLean.Script.scan_thresholdTapscriptMinimal
#assert_axioms BtcLean.Script.executeWitnessScript_thresholdTapscriptMinimal
#assert_axioms BtcLean.Script.verifyScript_thresholdTapscriptMinimal
#assert_axioms BtcLean.Script.scriptCheck_thresholdTapscriptMinimal
#assert_axioms BtcLean.Script.checkSignature_tapscript_codeSeparatorPosition
#assert_axioms BtcLean.Script.scan_codeSeparatorTapscript
#assert_axioms BtcLean.Script.executeWitnessScript_codeSeparatorTapscript
#assert_axioms BtcLean.Script.signatureChecker_checkSchnorr_signWithNonce_codeSeparator
#assert_axioms BtcLean.Script.verifyScript_codeSeparatorTapscript
#assert_axioms BtcLean.Script.scriptCheck_codeSeparatorTapscript
#assert_axioms BtcLean.Script.eval_codeSeparatorPayToPubKeyScript
#assert_axioms BtcLean.Script.witnessProgram?_codeSeparatorPayToPubKeyScript
#assert_axioms BtcLean.Script.isPayToScriptHash_codeSeparatorPayToPubKeyScript
#assert_axioms BtcLean.Script.verifyScript_codeSeparatorPayToPubKey
#assert_axioms BtcLean.Script.scriptCheck_codeSeparatorPayToPubKey
#assert_axioms BtcLean.Script.verifyScript_payToWitnessScriptHashCodeSeparator
#assert_axioms BtcLean.Script.scriptCheck_payToWitnessScriptHashCodeSeparator
#assert_axioms BtcLean.Script.verifyWitnessProgram_opSuccess
#assert_axioms BtcLean.Script.verifyScript_eq_verifyTaproot
#assert_axioms BtcLean.Script.verifyScript_eq_of_body_eq
#assert_axioms BtcLean.Script.findAndDelete_eq_sighash_findAndDelete
#assert_axioms BtcLean.Script.isValidSignatureEncoding_eq_der
#assert_axioms BtcLean.Script.VerifyFlag.bit_injective
#assert_axioms BtcLean.Script.VerifyFlag.ofName?_name
#assert_axioms BtcLean.Script.VerifyFlags.has_ofWord
#assert_axioms BtcLean.Script.VerifyFlags.ofWord_toWord
#assert_axioms BtcLean.Script.VerifyFlags.toWord_ofWord
#assert_axioms BtcLean.Script.VerifyFlags.ofConsensus_le
#assert_axioms BtcLean.Script.PolicyFlags.none_le
#assert_axioms BtcLean.Script.checkMinimalPush_pushEncoding
#assert_axioms BtcLean.Script.Interpreter.readNumberWith_of_true
#assert_axioms BtcLean.Script.Interpreter.matchSignaturesWith_none
#assert_axioms BtcLean.Script.Interpreter.checkMultiSigWith_none
#assert_axioms BtcLean.Script.Interpreter.stepWith_none
#assert_axioms BtcLean.Script.Interpreter.runWith_none
#assert_axioms BtcLean.Script.evalWith_none
#assert_axioms BtcLean.Script.executeWitnessScriptWith_none
#assert_axioms BtcLean.Script.verifyWitnessProgramWith_none
#assert_axioms BtcLean.Script.verifyScriptWith_none
#assert_axioms BtcLean.Script.scriptCheckWith_none
#assert_axioms BtcLean.Script.VerifyFlags.le_insert
#assert_axioms BtcLean.Script.VerifyFlags.insert_consensus
#assert_axioms BtcLean.Script.ScriptNum.read_mono
#assert_axioms BtcLean.Script.Interpreter.readNumberWith_mono
#assert_axioms BtcLean.Script.Interpreter.stepWith_mono
#assert_axioms BtcLean.Script.Interpreter.runWith_mono
#assert_axioms BtcLean.Script.evalStateWith_mono
#assert_axioms BtcLean.Script.evalWith_mono
#assert_axioms BtcLean.Script.eval_of_evalWith
#assert_axioms BtcLean.Script.eval_mono
#assert_axioms BtcLean.Script.verifyScriptWith_mono
#assert_axioms BtcLean.Script.scriptCheckWith_mono
#assert_axioms BtcLean.Script.verifyScript_of_verifyScriptWith
#assert_axioms BtcLean.Script.scriptCheck_of_scriptCheckWith
#assert_axioms BtcLean.Script.verifyScriptWith_of_insert
#assert_axioms BtcLean.Script.verifyScript_mono
#assert_axioms BtcLean.Script.scriptCheck_mono
#assert_axioms BtcLean.Script.Interpreter.matchSignatures_eq_ok_true_iff
#assert_axioms BtcLean.Script.Interpreter.matchSignatures_isOk
#assert_axioms BtcLean.Script.ConditionStack.ofList_cons
#assert_axioms BtcLean.Script.ConditionStack.popBack_ofList_cons
#assert_axioms BtcLean.Script.ConditionStack.toggleTop_ofList_cons
#assert_axioms BtcLean.Script.ConditionStack.allTrue_ofList
#assert_axioms BtcLean.Script.ConditionStack.isEmpty_ofList
#assert_axioms BtcLean.Script.Interpreter.step_pos
#assert_axioms BtcLean.Script.Interpreter.run_pos
#assert_axioms BtcLean.Script.evalState_opcodePosition_le
#assert_axioms BtcLean.Script.toNat_ofNat_opcodePosition
#assert_axioms BtcLean.Script.Interpreter.run_eq_of_reflTransGen_runStep
#assert_axioms BtcLean.Script.Interpreter.opcodePosition_add_length_le_of_reflTransGen_runStep
#assert_axioms BtcLean.Script.Interpreter.opcodePosition_lt_of_reflTransGen_runStep
#assert_axioms BtcLean.Script.Interpreter.toNat_ofNat_opcodePosition_of_reflTransGen_runStep
#assert_axioms BtcLean.Script.Interpreter.step_codeSeparator_tapscript
#assert_axioms BtcLean.Script.Interpreter.CoreOpcode.tables_length
#assert_axioms BtcLean.Script.Interpreter.CoreOpcode.ofByte_names
#assert_axioms BtcLean.Script.Interpreter.CoreOpcode.mem_disabledBytes_iff_core
#assert_axioms BtcLean.Script.Interpreter.CoreOpcode.ofByte_isDisabled_iff_core
#assert_axioms BtcLean.Script.Interpreter.CoreOpcode.isOpSuccess_eq_core
#assert_axioms BtcLean.Script.Interpreter.CoreOpcode.coreTables_exclusive
#assert_axioms BtcLean.Script.Interpreter.CoreOpcode.execute_invalid
#assert_axioms BtcLean.Script.Interpreter.CoreOpcode.conditional_verIf
#assert_axioms BtcLean.Script.Interpreter.CoreOpcode.dispatch_verIf_skipped
#assert_axioms BtcLean.Script.Interpreter.CoreOpcode.dispatch_disabled
#assert_axioms BtcLean.Script.Interpreter.CoreOpcode.ofByte_class_preTapscript
#assert_axioms BtcLean.Script.Interpreter.CoreOpcode.ofByte_class_tapscript
#assert_axioms BtcLean.Script.read_of_isOpSuccess
#assert_axioms BtcLean.Script.OpSuccessScan.scan_eq_iff
#assert_axioms BtcLean.Script.OpSuccessScan.scan_eq_found_iff
#assert_axioms BtcLean.Script.CodeSeparator.executed_byteAfter
#assert_axioms BtcLean.Script.CodeSeparator.executed_tapPosition
#assert_axioms BtcLean.Impl.Btcd.RiscV.CodeSeparator.returns_executed
#assert_axioms BtcLean.Impl.Btcd.RiscV.Tokenizer.stopped_iff_error_or_empty
#assert_axioms BtcLean.Impl.Btcd.RiscV.Tokenizer.reaches_stopping_or_opcode
#assert_axioms BtcLean.Impl.Btcd.RiscV.Tokenizer.returns_false_of_stopped
#assert_axioms BtcLean.Impl.Btcd.RiscV.Tokenizer.advances_ordinal_before_lookup
#assert_axioms BtcLean.Impl.Btcd.RiscV.OpcodeTable.width_eq
#assert_axioms BtcLean.Impl.Btcd.RiscV.OpcodeTable.read_of_width_one
#assert_axioms BtcLean.Impl.Btcd.RiscV.Tokenizer.lookup_selects_width
#assert_axioms BtcLean.Impl.Btcd.RiscV.Tokenizer.entry_selects_width
#assert_axioms BtcLean.Impl.Btcd.RiscV.Tokenizer.oneByte_barrier_choice
#assert_axioms BtcLean.Impl.Btcd.RiscV.Tokenizer.oneByte_fills_barrier
#assert_axioms BtcLean.Impl.Btcd.RiscV.Tokenizer.oneByte_epilogue
#assert_axioms BtcLean.Impl.Btcd.RiscV.Tokenizer.ReturnedOne.scriptView
#assert_axioms BtcLean.Impl.Btcd.RiscV.Tokenizer.returns_one_of_barrier_disabled
#assert_axioms BtcLean.Impl.Btcd.RiscV.WriteBarrier.enters_reservation
#assert_axioms BtcLean.Impl.Btcd.RiscV.WriteBarrier.reaches_flush_of_short
#assert_axioms BtcLean.Impl.Btcd.RiscV.WriteBarrier.selects_flush_path
#assert_axioms BtcLean.Impl.Btcd.RiscV.WriteBarrier.returns_flush_of_dying
#assert_axioms BtcLean.Impl.Btcd.RiscV.WriteBarrier.reaches_systemStack_of_nonpositive
#assert_axioms BtcLean.Impl.Btcd.RiscV.SystemStack.reaches_callback_on_system_stack
#assert_axioms BtcLean.Impl.Btcd.RiscV.SystemStack.read_saved_schedule
#assert_axioms BtcLean.Impl.Btcd.RiscV.SystemStack.reaches_callback_on_user_stack
#assert_axioms BtcLean.Impl.Btcd.RiscV.SystemStack.returns_from_callback
#assert_axioms BtcLean.Impl.Btcd.RiscV.WriteBarrier.Callback.calls_buffer_processor
#assert_axioms BtcLean.Impl.Btcd.RiscV.WriteBarrier.Callback.returns_from_processor
#assert_axioms BtcLean.Impl.Btcd.RiscV.WriteBarrier.Work.reaches_capacity_branch
#assert_axioms BtcLean.Impl.Btcd.RiscV.WriteBarrier.Work.resets_buffer_cursor
#assert_axioms BtcLean.Impl.Btcd.RiscV.WriteBarrier.Work.reaches_cursor_reset
#assert_axioms BtcLean.Impl.Btcd.RiscV.WriteBarrier.Work.selects_shading_path
#assert_axioms BtcLean.Impl.Btcd.RiscV.WriteBarrier.Work.zero_shade_reaches_scan_header
#assert_axioms BtcLean.Impl.Btcd.RiscV.WriteBarrier.Work.skips_first_zero_word
#assert_axioms BtcLean.Impl.Btcd.RiscV.WriteBarrier.Work.skips_zero_word
#assert_axioms BtcLean.Impl.Btcd.RiscV.WriteBarrier.Work.three_zero_words_reach_exit
#assert_axioms BtcLean.Impl.Btcd.RiscV.WriteBarrier.Work.zero_shade_saved_frame
#assert_axioms BtcLean.Impl.Btcd.RiscV.WriteBarrier.Work.calls_from_zero_scan_exit
#assert_axioms BtcLean.Impl.Btcd.RiscV.WriteBarrier.Work.three_zero_words_reach_call
#assert_axioms
  BtcLean.Impl.Btcd.RiscV.WriteBarrier.Work.three_zero_words_reach_call_with_saved_frame
#assert_axioms BtcLean.Impl.Btcd.RiscV.SuccessScan.calls_constructor
#assert_axioms BtcLean.Impl.Btcd.RiscV.SuccessScan.Constructor.returns_initialized
#assert_axioms BtcLean.Impl.Btcd.RiscV.SuccessScan.Constructor.read_resultMemory
#assert_axioms BtcLean.Impl.Btcd.RiscV.SuccessScan.calls_map_with_opcode
#assert_axioms BtcLean.Impl.Btcd.RiscV.SuccessScan.calls_next
#assert_axioms BtcLean.Impl.Btcd.RiscV.SuccessScan.copied_fields
#assert_axioms BtcLean.Impl.Btcd.RiscV.SuccessScan.read_copyMemory
#assert_axioms BtcLean.Impl.Btcd.RiscV.SuccessScan.returns_false_of_empty
#assert_axioms BtcLean.Impl.Btcd.RiscV.SuccessScan.MapLookup.calls_byte_hasher
#assert_axioms BtcLean.Impl.Btcd.RiscV.SuccessScan.ByteHash.returns_byte_hash
#assert_axioms BtcLean.Impl.Btcd.RiscV.SuccessScan.Hash8.returns_hash
#assert_axioms BtcLean.Impl.Btcd.RiscV.SuccessScan.MapLookup.hashes_opcode_before_probe
#assert_axioms BtcLean.Impl.Btcd.RiscV.SuccessScan.Directory.starts_first_probe
#assert_axioms BtcLean.Impl.Btcd.RiscV.SuccessScan.GroupMatch.arrives_with_mask
#assert_axioms BtcLean.Impl.Btcd.RiscV.SuccessScan.GroupMatch.matching_lane_set
#assert_axioms BtcLean.Impl.Btcd.RiscV.SuccessScan.GroupMatch.mask_eq_zero_iff
#assert_axioms BtcLean.Impl.Btcd.RiscV.SuccessScan.GroupMatch.borrow_marks_unequal_lane
#assert_axioms BtcLean.Impl.Btcd.RiscV.SuccessScan.ProbeKey.exists_lowest_lane
#assert_axioms BtcLean.Impl.Btcd.RiscV.SuccessScan.ProbeKey.remaining_eq_clear
#assert_axioms BtcLean.Impl.Btcd.RiscV.SuccessScan.ProbeKey.remaining_lt
#assert_axioms BtcLean.Impl.Btcd.RiscV.SuccessScan.ProbeKey.remaining_high_bits
#assert_axioms BtcLean.Impl.Btcd.RiscV.SuccessScan.FirstProbe.first_group_hit
#assert_axioms BtcLean.Impl.Btcd.RiscV.SuccessScan.FirstProbe.first_match_lowest
#assert_axioms BtcLean.Impl.Btcd.RiscV.SuccessScan.FirstProbe.read_hitMemory
#assert_axioms BtcLean.Impl.Btcd.RiscV.SuccessScan.ProbeKey.returns_byte_equality
#assert_axioms BtcLean.Impl.Btcd.RiscV.SuccessScan.ProbeKey.checks_candidate
#assert_axioms BtcLean.Impl.Btcd.RiscV.SuccessScan.ProbeMiss.vacant_iff
#assert_axioms BtcLean.Impl.Btcd.RiscV.SuccessScan.ProbeMiss.returns_miss
#assert_axioms BtcLean.Impl.Btcd.RiscV.SuccessScan.ProbeMiss.retries_group
#assert_axioms BtcLean.Impl.Btcd.RiscV.SuccessScan.FirstProbe.reaches_candidate_loop
#assert_axioms BtcLean.Impl.Btcd.RiscV.SuccessScan.FirstProbe.first_group_miss
#assert_axioms BtcLean.Impl.Btcd.RiscV.SuccessScan.FirstProbe.read_memory
#assert_axioms BtcLean.Impl.Btcd.RiscV.SuccessScan.ProbeSequence.masked_update
#assert_axioms BtcLean.Impl.Btcd.RiscV.SuccessScan.ProbeSequence.retry_visits_next
#assert_axioms BtcLean.Impl.Btcd.RiscV.SuccessScan.LookupEntry.saved_arguments
#assert_axioms BtcLean.Impl.Btcd.RiscV.SuccessScan.LookupEntry.reaches_probe
#assert_axioms BtcLean.Impl.Btcd.RiscV.SuccessScan.LookupReturn.first_group_miss
#assert_axioms BtcLean.Impl.Btcd.RiscV.SuccessScan.LookupReturn.first_group_hit
#assert_axioms BtcLean.Impl.Btcd.RiscV.SuccessScan.CollisionMiss.returns_false
#assert_axioms BtcLean.Impl.Btcd.RiscV.SuccessScan.CollisionMiss.returns_false_for_0x54
#assert_axioms BtcLean.Impl.Btcd.RiscV.SuccessScan.OneHit.returns_true
#assert_axioms BtcLean.Impl.Btcd.RiscV.SuccessScan.ScanCollision.returns_false
#assert_axioms BtcLean.Impl.Btcd.RiscV.SuccessScan.ScanCollision.returns_false_for_0x54
#assert_axioms BtcLean.Impl.Btcd.RiscV.SuccessScan.calls_map_with_first_token
#assert_axioms BtcLean.Impl.Btcd.RiscV.SuccessScan.enters_first_next
#assert_axioms BtcLean.Impl.Btcd.RiscV.SuccessScan.GroupMatch.candidate_lane_occupied
#assert_axioms BtcLean.Impl.Btcd.RiscV.SuccessScan.CollisionMiss.singleton_tag
#assert_axioms BtcLean.Impl.Btcd.RiscV.SuccessScan.CollisionMiss.replay_collision
#assert_axioms BtcLean.Impl.Btcd.RiscV.SuccessScan.AssignHash.reaches_hash_descriptor
#assert_axioms BtcLean.Impl.Btcd.RiscV.SuccessScan.AssignHash.descriptor_calls_hasher
#assert_axioms BtcLean.Impl.Btcd.RiscV.SuccessScan.AssignHash.calls_hasher
#assert_axioms BtcLean.Impl.Btcd.RiscV.SuccessScan.AssignHash.hashes_key_before_insert
#assert_axioms BtcLean.Impl.Btcd.RiscV.SuccessScan.AssignTableEntry.selects_first_table
#assert_axioms BtcLean.Impl.Btcd.RiscV.SuccessScan.AssignEmptyGroup.reaches_empty_vacancy_search
#assert_axioms BtcLean.Impl.Btcd.RiscV.SuccessScan.AssignVacancy.reaches_growth_available
#assert_axioms BtcLean.Impl.Btcd.RiscV.SuccessScan.AssignSlot.calls_first_key_copy
#assert_axioms BtcLean.Impl.Btcd.RiscV.SuccessScan.AssignFirstCopyCall.reaches_first_key_copy
#assert_axioms BtcLean.Impl.Btcd.RiscV.SuccessScan.TypedCopy.calls_runtime_typed_copy
#assert_axioms BtcLean.Impl.Btcd.RiscV.SuccessScan.RuntimeTypedCopy.calls_one_byte_memmove
#assert_axioms BtcLean.Impl.Btcd.RiscV.SuccessScan.Memmove.copies_one_byte_and_returns
#assert_axioms BtcLean.Impl.Btcd.RiscV.SuccessScan.Memmove.copies_one_byte_forward_and_returns
#assert_axioms BtcLean.Impl.Btcd.RiscV.SuccessScan.RuntimeTypedCopy.returns_after_memmove
#assert_axioms BtcLean.Impl.Btcd.RiscV.SuccessScan.RuntimeTypedCopy.copies_one_byte_and_returns
#assert_axioms BtcLean.Impl.Btcd.RiscV.decode16_direct_push_alu
#assert_axioms BtcLean.Impl.Btcd.RiscV.Tokenizer.directPushTwo_reaches_payload
#assert_axioms BtcLean.Impl.Btcd.RiscV.Tokenizer.directPushTwo_reaches_cursor
#assert_axioms BtcLean.Impl.Btcd.RiscV.Tokenizer.directPushTwo_reaches_barrier_choice
#assert_axioms BtcLean.Impl.Btcd.RiscV.Tokenizer.directPushTwo_publishes_length
#assert_axioms BtcLean.Impl.Btcd.RiscV.Tokenizer.directPushTwo_publishes_pointer
#assert_axioms BtcLean.Impl.Btcd.RiscV.Tokenizer.directPushTwo_success_return
#assert_axioms BtcLean.Impl.Btcd.RiscV.Tokenizer.directPushTwo_finishes
#assert_axioms BtcLean.Impl.Btcd.RiscV.Tokenizer.directPushTwo_independent_read
#assert_axioms BtcLean.Impl.Btcd.RiscV.Tokenizer.DirectPushTwoEntry.cursorFlag
#assert_axioms BtcLean.Impl.Btcd.RiscV.Tokenizer.DirectPushTwoEntry.recordWidth
#assert_axioms BtcLean.Impl.Btcd.RiscV.Tokenizer.DirectPushTwoEntry.lengthFlag
#assert_axioms BtcLean.Impl.Btcd.RiscV.Tokenizer.DirectPushTwoEntry.savedReturn
#assert_axioms BtcLean.Impl.Btcd.RiscV.Tokenizer.directPushTwo_finishes_from_entry
#assert_axioms BtcLean.Impl.Btcd.RiscV.SuccessScan.ProbeSequence.visits_once
#assert_axioms BtcLean.Impl.Btcd.RiscV.SuccessScan.ProbeSequence.reaches_vacancy
#assert_axioms BtcLean.Impl.Btcd.RiscV.SuccessScan.MapKeys.contains_eq
#assert_axioms BtcLean.Impl.Btcd.RiscV.SuccessScan.MapKeys.exists_mapped_key_iff
#assert_axioms BtcLean.Impl.Btcd.RiscV.SuccessScan.MapInit.starts_at_zero
#assert_axioms BtcLean.Impl.Btcd.RiscV.SuccessScan.MapInit.calls_assign
#assert_axioms BtcLean.Impl.Btcd.RiscV.SuccessScan.MapInit.advances_after_assign
#assert_axioms BtcLean.Impl.Btcd.RiscV.SuccessScan.MapInit.publishes_without_barrier
#assert_axioms BtcLean.Impl.Btcd.RiscV.SuccessScan.returns_false_after_next
#assert_axioms BtcLean.Impl.Btcd.RiscV.SuccessScan.returns_true_after_lookup
#assert_axioms BtcLean.Impl.Btcd.RiscV.SuccessScan.retries_after_lookup
#assert_axioms BtcLean.Impl.Btcd.RiscV.SuccessScan.lookup_refines_scan
#assert_axioms BtcLean.Impl.Btcd.RiscV.SuccessScan.next_stop_refines_scan
#assert_axioms BtcLean.Impl.Btcd.RiscV.WriteBarrier.reserves_three
#assert_axioms BtcLean.Impl.Btcd.RiscV.WriteBarrier.returns_from_trampoline
#assert_axioms BtcLean.Impl.Btcd.RiscV.Tokenizer.read_after_barrier_token
#assert_axioms BtcLean.Impl.Btcd.RiscV.Tokenizer.returns_one_of_barrier_room

/-! ## Signature-operation counting -/

#assert_axioms BtcLean.Script.sigOpCount_eq
#assert_axioms BtcLean.Script.sigOpCountFrom_of_read_none
#assert_axioms BtcLean.Script.sigOpCount_le_sigOpcodes
#assert_axioms BtcLean.Script.Token.readAll_length_le
#assert_axioms BtcLean.Script.sigOpCount_le_length
#assert_axioms BtcLean.Script.sigOpCount_accurate_le
#assert_axioms BtcLean.Script.sigOpCount_inaccurate_eq
#assert_axioms BtcLean.Script.isPushOnly_eq_isSome
#assert_axioms BtcLean.Script.payToScriptHashSigOpCount_of_not_isPayToScriptHash
#assert_axioms BtcLean.Script.payToScriptHashSigOpCount_of_lastData
#assert_axioms BtcLean.Script.payToScriptHashSigOpCount_of_not_isPushOnly
#assert_axioms BtcLean.Script.countWitnessSigOps_of_witness_false
#assert_axioms BtcLean.Script.countWitnessSigOps_payToWitnessKeyHash
#assert_axioms BtcLean.Script.countWitnessSigOps_payToWitnessScriptHash
#assert_axioms BtcLean.Script.countWitnessSigOps_of_version_ne_zero
#assert_axioms BtcLean.Script.countWitnessSigOps_taproot
#assert_axioms BtcLean.Script.countWitnessSigOps_nested
#assert_axioms BtcLean.Script.sigOpCost_eq_inputs
#assert_axioms BtcLean.Script.sigOpCost_of_coinbase
#assert_axioms BtcLean.Script.sigOpCost_of_flags
#assert_axioms BtcLean.Script.legacy_le_sigOpCost
#assert_axioms BtcLean.Script.inputSigOpCost_payToWitnessKeyHash
#assert_axioms BtcLean.Script.inputSigOpCost_payToWitnessScriptHash
#assert_axioms BtcLean.Script.inputSigOpCost_taproot
#assert_axioms BtcLean.Script.sigOpCount_payToPubKeyHash
#assert_axioms BtcLean.Script.sigOpCount_payToWitnessKeyHashScript
#assert_axioms BtcLean.Script.sigOpCount_multiSig_accurate
#assert_axioms BtcLean.Script.sigOpCount_multiSig_inaccurate
#assert_axioms BtcLean.Script.blockSigOpCost_of_flags
#assert_axioms BtcLean.Script.legacySigOpCountRule_holds_of_blockSigOpCostWithinLimit
#assert_axioms BtcLean.Consensus.runningSigOpCostWithinLimit_iff
#assert_axioms BtcLean.Consensus.blockSigOpCostWithinLimit_iff_running
#assert_axioms BtcLean.Consensus.not_blockSigOpCostWithinLimit_of_lt
#assert_axioms BtcLean.Consensus.legacySigOpCountRule_check_eq_false

/-! ## Block size, weight and the block rules without chain state -/

#assert_axioms BtcLean.Tx.encode_body_length_le
#assert_axioms BtcLean.Block.strippedSize_eq
#assert_axioms BtcLean.Block.size_eq
#assert_axioms BtcLean.Block.strippedSize_le_size
#assert_axioms BtcLean.Block.length_le_strippedSize
#assert_axioms BtcLean.Tx.WellFormed.not_coinbase
#assert_axioms BtcLean.Tx.checkTransaction_iff
#assert_axioms BtcLean.Consensus.blockLengthRule_check_iff
#assert_axioms BtcLean.Consensus.blockWeightRule_check_iff
#assert_axioms BtcLean.Consensus.coinbaseFirstRule_check_iff
#assert_axioms BtcLean.Consensus.coinbaseUniqueRule_check_iff
#assert_axioms BtcLean.Consensus.checkTransactionsRule_check_iff
#assert_axioms BtcLean.Consensus.legacySigOpsRule_check_iff
#assert_axioms BtcLean.Consensus.checkBlockRule_check_iff
#assert_axioms BtcLean.Block.coinbaseTransactions_iff
#assert_axioms BtcLean.Block.strippedSize_bound_of_weight_le
#assert_axioms BtcLean.Block.length_bound_of_strippedSize_bound
#assert_axioms BtcLean.Block.lengthWithinLimits_of_weight_le
#assert_axioms BtcLean.Block.merkleChecked_iff
#assert_axioms BtcLean.Block.merkleCommits_of_merkleChecked
#assert_axioms BtcLean.Block.merkleCommits_and_not_merkleChecked_of_pair
#assert_axioms BtcLean.Block.not_forall_merkleCommits_imp_merkleChecked
#assert_axioms BtcLean.Consensus.merkleRule_check_iff
#assert_axioms BtcLean.TxOut.witnessCommitment?_isSome_iff
#assert_axioms BtcLean.Block.recordedWitnessCommitment?_isSome_iff
#assert_axioms BtcLean.Block.coreWitnessCommitment?_eq
#assert_axioms BtcLean.Block.witnessMalleationChecked_of_lt
#assert_axioms BtcLean.Block.witnessMalleationChecked_of_le_of_isSome
#assert_axioms BtcLean.Block.witnessMalleationChecked_of_le_of_isNone
#assert_axioms BtcLean.Consensus.witnessRule_check_iff
#assert_axioms BtcLean.Consensus.blockStatelessRule_check_iff
#assert_axioms BtcLean.Block.statelessChecks_iff
#assert_axioms BtcLean.Block.merkleCommits_of_blockStatelessRule

/-! ## Bitcoin Core's ComputeMerkleRoot -/

#assert_axioms BtcLean.Impl.BitcoinCore.computeRoot_eq_root
#assert_axioms BtcLean.Impl.BitcoinCore.computeMerkleRoot_fst
#assert_axioms BtcLean.Impl.BitcoinCore.canonical_of_not_mutated
#assert_axioms BtcLean.Impl.BitcoinCore.eq_of_computeMerkleRoot_eq_of_not_mutated

/-! ## Packed codecs

  Auditing a `PackedCodec` instance covers both of its agreement laws —
  packed encode and decode compute exactly what the spec codec computes —
  and everything they depend on.
-/

#assert_axioms ByteSlice.toList_eq
#assert_axioms BtcLean.Packed.PackedCodec.toList_encode
#assert_axioms BtcLean.Packed.PackedCodec.abstractParse_decode_toByteArray
#assert_axioms BtcLean.Packed.instPackedCodecProd
#assert_axioms BtcLean.Packed.instPackedCodecUInt8
#assert_axioms BtcLean.Packed.instPackedCodecUInt16
#assert_axioms BtcLean.Packed.instPackedCodecUInt32
#assert_axioms BtcLean.Packed.instPackedCodecUInt64
#assert_axioms BtcLean.Packed.instPackedCodecBitVec256
#assert_axioms BtcLean.Packed.instPackedCodecBytes
#assert_axioms BtcLean.Packed.abstractParse_readCompactSize
#assert_axioms BtcLean.Packed.toList_pushCompactSize
#assert_axioms BtcLean.Packed.instPackedCodecCountedList
#assert_axioms BtcLean.Packed.instPackedCodecCountedListBytes
#assert_axioms BtcLean.Packed.instPackedCodecOutPoint
#assert_axioms BtcLean.Packed.instPackedCodecScript
#assert_axioms BtcLean.Packed.instPackedCodecTxIn
#assert_axioms BtcLean.Packed.instPackedCodecTxOut
#assert_axioms BtcLean.Packed.instPackedCodecTxBody
#assert_axioms BtcLean.Packed.abstractParse_readTx
#assert_axioms BtcLean.Packed.toList_pushTx
#assert_axioms BtcLean.Packed.instPackedCodecTx
#assert_axioms BtcLean.Packed.instPackedCodecBlockHeader
#assert_axioms BtcLean.Packed.instPackedCodecBlock
#assert_axioms BtcLean.Packed.abstractParse_decodeBlock
#assert_axioms BtcLean.Packed.toList_encodeBlock

/-! ## BitVM -/

#assert_axioms BtcLean.BitVM.BitCommitment.openings_with_distinct_bits_are_distinct
#assert_axioms BtcLean.BitVM.BitCommitment.commitment_verifies_against_original_opening
#assert_axioms BtcLean.BitVM.BitCommitment.equivocation_refutes_collision_resistance
#assert_axioms BtcLean.BitVM.BitCommitment.CollisionResistance.nonEquivocation
#assert_axioms BtcLean.BitVM.BitCommitment.NonEquivocation.binding
#assert_axioms BtcLean.BitVM.BitCommitment.CollisionResistance.binding

/-! ## LeanScript -/

#assert_axioms LeanScript.read_of_tokenIsDirect
#assert_axioms LeanScript.scan_encodeTokens
#assert_axioms LeanScript.run_encodeTokens
#assert_axioms LeanScript.runTokens_append_eq_ok
#assert_axioms LeanScript.runTokens_skip
#assert_axioms BtcLean.Script.Interpreter.step_if_exec_inv
#assert_axioms LeanScript.Cond.size_eq_length
#assert_axioms LeanScript.Cond.eval_verify
#assert_axioms LeanScript.Cond.eval_holds
#assert_axioms LeanScript.Cond.eval_size
#assert_axioms LeanScript.Cond.satisfy_sound
#assert_axioms LeanScript.Cond.satisfy_complete
#assert_axioms LeanScript.Cond.runTokens_skip
#assert_axioms LeanScript.Cond.run_complete
#assert_axioms LeanScript.Cond.run_sound
#assert_axioms LeanScript.Cond.tokens_direct
#assert_axioms LeanScript.Cond.compile_tokenizes
#assert_axioms LeanScript.Cond.eval_of_accepted
#assert_axioms LeanScript.Cond.accepted_of_eval
#assert_axioms LeanScript.Cond.executeWitnessScript_iff
#assert_axioms LeanScript.Cond.holds_of_accepted
#assert_axioms LeanScript.Cond.accepted_of_satisfy
#assert_axioms LeanScript.Cond.accepted_of_holds
#assert_axioms LeanScript.Prim.tokens_plain
#assert_axioms LeanScript.Prim.eval_holds
#assert_axioms LeanScript.Prim.satisfy_sound
#assert_axioms LeanScript.Prim.satisfy_complete
#assert_axioms LeanScript.Prim.run_complete
#assert_axioms LeanScript.Prim.run_sound
#assert_axioms LeanScript.Prim.spec
#assert_axioms LeanScript.pk_run_complete
#assert_axioms LeanScript.pk_run_sound
#assert_axioms LeanScript.hash_run_complete
#assert_axioms LeanScript.hash_run_sound
#assert_axioms LeanScript.lock_run_complete
#assert_axioms LeanScript.lock_run_sound
#assert_axioms LeanScript.thresh_run_complete
#assert_axioms LeanScript.thresh_run_sound
#assert_axioms BtcLean.Script.Interpreter.checkSignature_tapscript
#assert_axioms BtcLean.Script.Ext.ExtOpcodes.layertree_classify
#assert_axioms BtcLean.Script.Ext.ExtOpcodes.bip_classify
#assert_axioms BtcLean.Script.Ext.scanWith_isOpSuccess
#assert_axioms BtcLean.Script.Ext.xstep_core
#assert_axioms BtcLean.Script.Ext.xstep_ext_exec
#assert_axioms BtcLean.Script.Ext.xstep_ext_skip
#assert_axioms BtcLean.Script.Ext.xrun_eq_of_tokensInactive
#assert_axioms BtcLean.Script.Ext.xscan_eq_of_tokensInactive
#assert_axioms BtcLean.Script.Ext.xExecuteWitnessScript_eq_of_tokensInactive
#assert_axioms BtcLean.Script.Ext.xExecuteWitnessScript_none
#assert_axioms BtcLean.Script.Ext.xVerifyTaproot_none
#assert_axioms BtcLean.Script.Ext.xVerifyWitnessProgram_none
#assert_axioms BtcLean.Script.Ext.xVerifyScript_none
#assert_axioms BtcLean.Script.Ext.xScriptCheck_none
#assert_axioms BtcLean.Script.Ext.xTxCheck_none
#assert_axioms BtcLean.Script.Ext.xTxCheck_eq_true_iff
#assert_axioms BtcLean.Script.Ext.xstep_if_exec
#assert_axioms BtcLean.Script.Ext.xstep_if_exec_inv
#assert_axioms BtcLean.Script.Ext.xstep_if_skip
#assert_axioms BtcLean.Script.Ext.xstep_else
#assert_axioms BtcLean.Script.Ext.xstep_endif
#assert_axioms BtcLean.Script.Ext.xstep_one
#assert_axioms BtcLean.Script.Ext.xstep_one_inv
#assert_axioms BtcLean.Script.Ext.xstep_verify
#assert_axioms BtcLean.Script.Ext.xstep_verify_inv
#assert_axioms BtcLean.Script.Ext.xstep_tapscript_skip
#assert_axioms BtcLean.Script.Ext.xstep_nextByte
#assert_axioms BtcLean.Script.Ext.xstep_of_execute
#assert_axioms BtcLean.Script.Ext.xstep_ok_inv
#assert_axioms BtcLean.Script.Ext.ccvSequential_iff
#assert_axioms BtcLean.Script.Ext.ccvEventsOk_perm
#assert_axioms BtcLean.Script.Ext.ccvTxOk_iff_sequential
#assert_axioms BtcLean.Script.Ext.ccvTxOk_iff_sequential_events
#assert_axioms BtcLean.Script.Ext.xstep_of_execOp
#assert_axioms BtcLean.Script.Ext.xstep_ext_ok_inv
#assert_axioms BtcLean.Script.Ext.opCat_eq_ok_iff
#assert_axioms BtcLean.Script.Ext.opCsfs_eq
#assert_axioms BtcLean.Script.Ext.opTx_inputAmount
#assert_axioms BtcLean.Script.Ext.opTx_outputSingle
#assert_axioms BtcLean.Script.Ext.opTx_eq_ok_cases
#assert_axioms BtcLean.Script.Ext.opCcv_eq
#assert_axioms BtcLean.Script.Ext.opCcv_halt
#assert_axioms BtcLean.Script.Ext.opCcv_eq_ok_iff
#assert_axioms BtcLean.Script.Ext.opCcv_default
#assert_axioms BtcLean.Script.Ext.opCcv_deduct
#assert_axioms BtcLean.Script.Ext.opCcv_ignore
#assert_axioms BtcLean.Script.Ext.opCcv_checkInput
#assert_axioms BtcLean.Script.Ext.ccvCheck_nums_iff
#assert_axioms BtcLean.Script.Ext.ccvKey_eq_bind
#assert_axioms BtcLean.Script.Ext.tweakPubKey_eq_tapScalar
#assert_axioms BtcLean.Script.Ext.natOfBytes_injective
#assert_axioms BtcLean.Script.Ext.ccvSpk_eq_extract
#assert_axioms BtcLean.Script.Ext.ccvSpk_injective_of
#assert_axioms LeanScript.signatureSize_spend
#assert_axioms LeanScript.weightOf_le_witnessSerializedSize
#assert_axioms LeanScript.Leaf.verifyTaproot_eq
#assert_axioms LeanScript.Leaf.verifyTaproot_iff
#assert_axioms LeanScript.Leaf.eval_of_verifyTaproot
#assert_axioms LeanScript.Leaf.verifyScriptPath_singleLeaf
#assert_axioms LeanScript.Policy.size_eq
#assert_axioms LeanScript.Policy.executeWitnessScript_iff
#assert_axioms LeanScript.Policy.weight_le_of_accepted
#assert_axioms LeanScript.Policy.holds_ofBranches
#assert_axioms LeanScript.Policy.holds_ofBranches_iff
#assert_axioms LeanScript.TapTree.leaves_balanced
#assert_axioms LeanScript.TapTree.balanced_isSome
#assert_axioms LeanScript.TapOutput.leaves_ofBranches
#assert_axioms LeanScript.Policy.eval_of_satisfyBranch
#assert_axioms LeanScript.Policy.satisfyBranch_isSome
#assert_axioms LeanScript.Policy.branch_of_verifyTaproot
#assert_axioms LeanScript.Policy.verifyTaproot_of_satisfyBranch
#assert_axioms LeanScript.TapOutput.branch_or_collision_of_verifyScript
#assert_axioms LeanScript.TapOutput.branch_of_verifyScript
#assert_axioms LeanScript.TapOutput.verifyScript_of_satisfyLeaf
#assert_axioms LeanScript.TapOutput.satisfyLeaf_isSome
#assert_axioms LeanScript.InputPlan.sound_ofLeaf
#assert_axioms LeanScript.InputPlan.sound_ofBranch
#assert_axioms LeanScript.InputPlan.witness_ofBranch_isSome
#assert_axioms LeanScript.sigOk_of_signer
#assert_axioms LeanScript.signed_of_signer
#assert_axioms LeanScript.holds_of_verifyTaproot
#assert_axioms LeanScript.accepted_of_signed
#assert_axioms LeanScript.Examples.vault_spend
#assert_axioms LeanScript.Examples.checkSequence_blocks
#assert_axioms LeanScript.Examples.twoOfThree_spend
#assert_axioms LeanScript.Examples.htlc_spend
#assert_axioms LeanScript.Examples.htlc_eq_core
#assert_axioms LeanScript.Examples.htlc.spend
#assert_axioms LeanScript.Examples.htlc.holds_iff
#assert_axioms LeanScript.Examples.htlc.verifyTaproot_of_satisfy
#assert_axioms LeanScript.Examples.vault_eq_core
#assert_axioms LeanScript.Examples.vault.spend
#assert_axioms LeanScript.Examples.twoOfThree_eq_core
#assert_axioms LeanScript.Examples.twoOfThree.spend

/-! ## LeanScript: Taproot outputs (layer b) -/

#assert_axioms LeanScript.verifyTaproot_eq_verifyTaprootWith
#assert_axioms LeanScript.verifyTaprootWith_eq_ok_iff
#assert_axioms LeanScript.TapTree.merkleRootOfPath_of_mem_paths
#assert_axioms LeanScript.TapTree.exists_mem_paths_or_collision
#assert_axioms LeanScript.TapTree.exists_mem_paths_of_root_eq
#assert_axioms LeanScript.LeafSpec.cond
#assert_axioms LeanScript.LeafSpec.raw
#assert_axioms LeanScript.TapOutput.parse_controlBlock
#assert_axioms LeanScript.TapOutput.eq_controlBlock_of_parse
#assert_axioms LeanScript.TapOutput.controlBlock_head_ne_annexTag
#assert_axioms LeanScript.TapOutput.verifyScriptPath_of_mem_controls
#assert_axioms LeanScript.TapOutput.mem_controls_or_collision
#assert_axioms LeanScript.TapOutput.mem_controls_of_verifyScriptPath
#assert_axioms LeanScript.TapOutput.accepted_cases
#assert_axioms LeanScript.TapOutput.accepted_of_scriptPath
#assert_axioms LeanScript.TapOutput.verifyTaprootWith_iff
#assert_axioms LeanScript.TapOutput.verifyScript_iff
#assert_axioms LeanScript.TapOutput.holds_of_verifyScript
#assert_axioms LeanScript.TapOutput.scriptPath_of_verifyScript
#assert_axioms LeanScript.TapOutput.merkleRoot_unspendable
#assert_axioms LeanScript.TapOutput.satisfy_sound
#assert_axioms LeanScript.TapOutput.verifyScript_of_satisfy
#assert_axioms LeanScript.TapOutput.satisfy_complete
#assert_axioms LeanScript.TapOutput.satisfy_cheapest
#assert_axioms LeanScript.TapOutput.txOut_scriptPubKey
#assert_axioms LeanScript.InputPlan.sound_ofOutput
#assert_axioms LeanScript.body_assemble
#assert_axioms LeanScript.inputWitness_assemble
#assert_axioms LeanScript.scriptCheck_assemble
#assert_axioms LeanScript.TapTree.leaves_huffman
#assert_axioms LeanScript.TapTree.huffman_isSome
#assert_axioms LeanScript.Examples.treeVault_spend
#assert_axioms LeanScript.Examples.treeVaultOut_eq
#assert_axioms LeanScript.Examples.treeVaultOut.spend
#assert_axioms LeanScript.Examples.treeVaultOut.spend_or_collision
#assert_axioms LeanScript.Examples.treeVaultOut.plan_sound
#assert_axioms LeanScript.Examples.treeVaultOut.plan_witness_isSome

/-! ## LeanScript: extended outputs and state machines (layer c) -/

#assert_axioms LeanScript.TapTree.root_map
#assert_axioms LeanScript.TapTree.paths_map
#assert_axioms LeanScript.TapTree.hashInputs_map
#assert_axioms LeanScript.verifyTaprootWith_eq_verifyTaprootRun
#assert_axioms LeanScript.verifyTaprootRun_eq_ok_iff
#assert_axioms LeanScript.xVerifyTaproot_eq_verifyTaprootRun
#assert_axioms LeanScript.liftSpend_eq_ok_iff
#assert_axioms LeanScript.xRun_of_tapscript
#assert_axioms LeanScript.XOutput.merkleRoot_toStock
#assert_axioms LeanScript.XOutput.paths_toStock
#assert_axioms LeanScript.XOutput.accepted_cases
#assert_axioms LeanScript.XOutput.scriptPath_of_accepted
#assert_axioms LeanScript.XOutput.parse_control
#assert_axioms LeanScript.XOutput.accepted_of_scriptPath
#assert_axioms LeanScript.XOutput.xVerifyScript_eq_xVerifyTaproot
#assert_axioms LeanScript.XOutput.xVerifyScript_p2tr
#assert_axioms LeanScript.XOutput.xScriptCheck_cases
#assert_axioms LeanScript.xVerifyScript_of_xScriptCheck
#assert_axioms LeanScript.xrunTokens_append
#assert_axioms LeanScript.xrun_encodeTokens
#assert_axioms LeanScript.xExecuteWitnessScript_eq_ok_iff
#assert_axioms LeanScript.xscan_encodeTokens
#assert_axioms LeanScript.xstep_plain
#assert_axioms LeanScript.xstep_op
#assert_axioms LeanScript.xstep_shuffle
#assert_axioms LeanScript.xstep_numEqualVerify
#assert_axioms LeanScript.checkSig_verify_eq
#assert_axioms LeanScript.Env.tapscript_sigOk_eq_true
#assert_axioms LeanScript.xstep_active
#assert_axioms LeanScript.xstep_ccv_nums_eq_ok
#assert_axioms LeanScript.xstep_txInputAmount
#assert_axioms LeanScript.xstep_txOutput
#assert_axioms LeanScript.xrunTokens_cons_eq_ok
#assert_axioms LeanScript.le64_injective
#assert_axioms LeanScript.Machine.reachable_inv
#assert_axioms LeanScript.Compiled.encodes_compile
#assert_axioms LeanScript.Compiled.refinement
#assert_axioms LeanScript.Compiled.completeness
#assert_axioms LeanScript.Compiled.lineage
#assert_axioms LeanScript.Compiled.lineage_inv
#assert_axioms LeanScript.Machine.realises_protocolOutput
#assert_axioms LeanScript.Compiled.lineageAt
#assert_axioms LeanScript.Compiled.refinement_inputs
#assert_axioms LeanScript.XAbs.of_initial
#assert_axioms LeanScript.execute_abs
#assert_axioms LeanScript.execOp_abs
#assert_axioms LeanScript.xstep_inactive
#assert_axioms LeanScript.astep_spec
#assert_axioms LeanScript.arun_spec
#assert_axioms LeanScript.xExecuteWitnessScript_eq_ok_iff_arun
#assert_axioms LeanScript.Machine.Examples.counter_sound
#assert_axioms LeanScript.Machine.Examples.counter_complete
#assert_axioms LeanScript.Machine.Examples.counter
#assert_axioms LeanScript.Machine.Examples.counter_reachable
#assert_axioms LeanScript.Machine.Examples.counterMachine_guard
#assert_axioms LeanScript.Machine.Examples.counterMachine_next
#assert_axioms LeanScript.Machine.Examples.counterMachine_outs
#assert_axioms LeanScript.Machine.Examples.counterMachine_value_commit
#assert_axioms LeanScript.Machine.Examples.counterLeaves.depth_le
#assert_axioms LeanScript.xstep_pushNum
#assert_axioms LeanScript.ScalarSpec.scan
#assert_axioms LeanScript.ScalarSpec.sound
#assert_axioms LeanScript.ScalarSpec.complete
#assert_axioms LeanScript.ScalarSpec.compiled
#assert_axioms LeanScript.Machine.Examples.counter_refinement
#assert_axioms LeanScript.Machine.Examples.counter_lineage
#assert_axioms LeanScript.Layertree.exit1Script_depth2
#assert_axioms LeanScript.Layertree.exit1Script_depth4
#assert_axioms LeanScript.Layertree.Node.parent_sum
#assert_axioms LeanScript.Layertree.exit_conservation
#assert_axioms LeanScript.Layertree.total2_remove_le
#assert_axioms LeanScript.Layertree.reachable_total
#assert_axioms LeanScript.xmk_xmk
#assert_axioms LeanScript.xstep_cat
#assert_axioms LeanScript.xstep_pickAt
#assert_axioms LeanScript.xstep_rollAt
#assert_axioms LeanScript.xstep_opIf
#assert_axioms LeanScript.xrunTokens_skip
#assert_axioms LeanScript.checkSig_verify_any
#assert_axioms LeanScript.checkLockTimeVerify_ok_iff
#assert_axioms LeanScript.ccvCheck_eq_ok_iff
#assert_axioms LeanScript.xrun_ccv_inv
#assert_axioms LeanScript.xrun_ccv_eq
#assert_axioms LeanScript.xrun_addEnc_inv
#assert_axioms LeanScript.Layertree.padz_sound
#assert_axioms LeanScript.Layertree.padz_complete
#assert_axioms LeanScript.Layertree.nonneg_sound
#assert_axioms LeanScript.Layertree.nonneg_complete
#assert_axioms LeanScript.Layertree.condSwap_sound
#assert_axioms LeanScript.Layertree.condSwap_eq
#assert_axioms LeanScript.Layertree.exitAuth_sound
#assert_axioms LeanScript.Layertree.exitAuth_complete_evict
#assert_axioms LeanScript.Layertree.exitAuth_complete_owner
#assert_axioms LeanScript.Layertree.pay_sound
#assert_axioms LeanScript.Layertree.pay_complete
#assert_axioms LeanScript.Layertree.leafJoin_sound
#assert_axioms LeanScript.Layertree.leafJoin_complete
#assert_axioms LeanScript.Layertree.level_sound
#assert_axioms LeanScript.Layertree.level_complete
#assert_axioms LeanScript.Layertree.checkOld_sound
#assert_axioms LeanScript.Layertree.checkOld_complete
#assert_axioms LeanScript.Layertree.final_sound
#assert_axioms LeanScript.Layertree.final_complete_empty
#assert_axioms LeanScript.Layertree.final_complete_output
#assert_axioms LeanScript.Layertree.exit1Tokens_eq
#assert_axioms LeanScript.Layertree.exit_sound
#assert_axioms LeanScript.Layertree.exit_complete
#assert_axioms LeanScript.Layertree.exitLeaf
#assert_axioms LeanScript.Layertree.wellFormed2_remove
#assert_axioms LeanScript.Layertree.pad4_encode_le64
#assert_axioms LeanScript.Layertree.pad4_encode_le32
#assert_axioms LeanScript.Layertree.enc9_encode
#assert_axioms LeanScript.Layertree.levelHash_up
#assert_axioms LeanScript.Layertree.root2_path
#assert_axioms LeanScript.Layertree.root2_remove_path
#assert_axioms LeanScript.Layertree.total2_remove_path
#assert_axioms LeanScript.Layertree.up_hash_inj
#assert_axioms LeanScript.Layertree.exitOldRoot_eq
#assert_axioms LeanScript.Layertree.exitNewRoot_eq
#assert_axioms LeanScript.Layertree.path_match
#assert_axioms LeanScript.Layertree.joinRecord_eq_serialize
#assert_axioms LeanScript.Layertree.lockTime_of_cltv
#assert_axioms LeanScript.Layertree.root2_hash_eq_empty
#assert_axioms LeanScript.Layertree.emptyHash2_eq
#assert_axioms LeanScript.Layertree.exit_refines
#assert_axioms LeanScript.Layertree.exit_complete_machine
#assert_axioms LeanScript.Layertree.exitCompiled
#assert_axioms LeanScript.Layertree.exit_refinement
#assert_axioms LeanScript.Layertree.exit_lineage
#assert_axioms LeanScript.Layertree.levels_sound
#assert_axioms LeanScript.Layertree.levels_complete
#assert_axioms LeanScript.Layertree.exit1Tokens_eqD
#assert_axioms LeanScript.Layertree.exit_soundD
#assert_axioms LeanScript.Layertree.exit_completeD
#assert_axioms LeanScript.Layertree.exitLeafD
#assert_axioms LeanScript.Layertree.rootD_path
#assert_axioms LeanScript.Layertree.rootD_remove_path
#assert_axioms LeanScript.Layertree.foldPath_sum
#assert_axioms LeanScript.Layertree.nodeAt_hash_eq_empty
#assert_axioms LeanScript.Layertree.nodeAt_of_empty
#assert_axioms LeanScript.Layertree.wellFormedD_remove
#assert_axioms LeanScript.Layertree.exit_conservationD
#assert_axioms LeanScript.Layertree.reachable_totalD
#assert_axioms LeanScript.Layertree.levelsAcc_eq
#assert_axioms LeanScript.Layertree.pathOf_bits_posW
#assert_axioms LeanScript.Layertree.path_matchD
#assert_axioms LeanScript.Layertree.foldPath_eqv
#assert_axioms LeanScript.Layertree.exit_refinesD
#assert_axioms LeanScript.Layertree.exit_complete_machineD
#assert_axioms LeanScript.Layertree.exitCompiledD
#assert_axioms LeanScript.Layertree.exit_refinementD
#assert_axioms LeanScript.Layertree.exit_lineageD
#assert_axioms LeanScript.Layertree.exitScriptD_two
#assert_axioms LeanScript.Layertree.join0Script_depth2
#assert_axioms LeanScript.Layertree.join0Script_depth4
#assert_axioms LeanScript.Layertree.joinTokens_eqD
#assert_axioms LeanScript.Layertree.joinTokens_directD
#assert_axioms LeanScript.Layertree.joinScriptD_scan
#assert_axioms LeanScript.Layertree.joinHead_sound
#assert_axioms LeanScript.Layertree.joinHead_complete
#assert_axioms LeanScript.Layertree.join_soundD
#assert_axioms LeanScript.Layertree.join_completeD
#assert_axioms LeanScript.Layertree.joinLeafD
#assert_axioms LeanScript.Layertree.Slot.toNode_hash_length
#assert_axioms LeanScript.Layertree.Slot.toNode_ofOption
#assert_axioms LeanScript.Layertree.wellFormedD_set
#assert_axioms LeanScript.Layertree.rootD_set_path
#assert_axioms LeanScript.Layertree.totalD_set
#assert_axioms LeanScript.Layertree.rootD_two_ofOption
#assert_axioms LeanScript.Layertree.join_conservationD
#assert_axioms LeanScript.Layertree.join_refinesD
#assert_axioms LeanScript.Layertree.join_complete_machineD
#assert_axioms LeanScript.Layertree.layertreeCompiledD
#assert_axioms LeanScript.Layertree.layertree_refinementD
#assert_axioms LeanScript.Layertree.layertree_lineageD

/-! ## Proof of work -/

#assert_axioms BtcLean.Consensus.Pow.setCompact_lt
#assert_axioms BtcLean.Consensus.Pow.setCompact_add_one_lt
#assert_axioms BtcLean.Consensus.Pow.compactSize_getCompact
#assert_axioms BtcLean.Consensus.Pow.compactWord_getCompact
#assert_axioms BtcLean.Consensus.Pow.setCompact_getCompact
#assert_axioms BtcLean.Consensus.Pow.setCompact_getCompact_le
#assert_axioms BtcLean.Consensus.Pow.lt_setCompact_getCompact_add
#assert_axioms BtcLean.Consensus.Pow.mul_le_setCompact_getCompact
#assert_axioms BtcLean.Consensus.Pow.encoded_of_window
#assert_axioms BtcLean.Consensus.Pow.getCompact_setCompact_getCompact
#assert_axioms BtcLean.Consensus.Pow.compactNegative_getCompact
#assert_axioms BtcLean.Consensus.Pow.compactOverflow_getCompact
#assert_axioms BtcLean.Consensus.PowParams.mainnet_interval
#assert_axioms BtcLean.Consensus.PowParams.mainnet_powLimitCompact
#assert_axioms BtcLean.Consensus.Pow.hashToNat_lt
#assert_axioms BtcLean.Consensus.PowParams.deriveTarget_eq_some_iff
#assert_axioms BtcLean.Consensus.PowParams.checkProofOfWork_iff
#assert_axioms BtcLean.Consensus.PowParams.hashToNat_le_powLimit_of_checkProofOfWork
#assert_axioms BtcLean.Consensus.PowParams.proofOfWorkRule
#assert_axioms BtcLean.Consensus.Pow.blockProof_eq_workOfTarget
#assert_axioms BtcLean.Consensus.Pow.blockProof_of_deriveTarget
#assert_axioms BtcLean.Consensus.Pow.blockProof_pos
#assert_axioms BtcLean.Consensus.Pow.blockProof_lt
#assert_axioms BtcLean.Consensus.Pow.workOfTarget_antitone
#assert_axioms BtcLean.Consensus.Pow.chainWork_append
#assert_axioms BtcLean.Consensus.Pow.coreChainWork_eq
#assert_axioms BtcLean.Consensus.PowParams.blockProofEquivalentTime_of_mul
#assert_axioms BtcLean.Consensus.PowParams.clampedTimespan_mem
#assert_axioms BtcLean.Consensus.PowParams.getNextWorkRequired_of_not_boundary
#assert_axioms BtcLean.Consensus.PowParams.getNextWorkRequired_of_boundary
#assert_axioms BtcLean.Consensus.PowParams.getNextWorkRequired_eq_of_head_eq
#assert_axioms BtcLean.Consensus.PowParams.mainnet_retarget_bounds
#assert_axioms BtcLean.Consensus.PowParams.mainnet_calculateNextWorkRequired_bounds
#assert_axioms BtcLean.Consensus.PowParams.mainnet_calculateNextWorkRequired_le_powLimit
#assert_axioms BtcLean.Consensus.PowParams.mainnet_calculateNextWorkRequired_le_mul_four
#assert_axioms BtcLean.Consensus.PowParams.mainnet_calculateNextWorkRequired_lower
#assert_axioms BtcLean.Consensus.PowParams.requiredBitsRule
#assert_axioms BtcLean.Consensus.PowParams.requiredBitsRule_holds_of_not_boundary
#assert_axioms BtcLean.Consensus.PowParams.requiredBitsRule_holds_of_boundary
#assert_axioms BtcLean.Chain.work_append
#assert_axioms BtcLean.Consensus.Pow.encodedSize_mono
#assert_axioms BtcLean.Consensus.Pow.mul_two_lt_pow_encodedSize
#assert_axioms BtcLean.Consensus.Pow.setCompact_getCompact_mono
#assert_axioms BtcLean.Consensus.PowParams.mainnet_retargetBounded
#assert_axioms BtcLean.Consensus.PowParams.retarget_le_powLimit
#assert_axioms BtcLean.Consensus.PowParams.retarget_mono
#assert_axioms BtcLean.Consensus.PowParams.permittedDifficultyTransition_calculateNextWorkRequired
#assert_axioms BtcLean.Consensus.Pow.byteLength_le_of_lt_pow
#assert_axioms BtcLean.Consensus.Pow.encodedSize_le_of_lt
#assert_axioms BtcLean.Consensus.Pow.setCompact_getCompact_of_dvd
#assert_axioms BtcLean.Consensus.Pow.setCompact_getCompact_setCompact
#assert_axioms BtcLean.Consensus.Pow.setCompact_le_setCompact_getCompact
#assert_axioms BtcLean.Consensus.PowParams.instDecidableRetargetArithmeticBounded
#assert_axioms BtcLean.Consensus.PowParams.RetargetBounded.retargetArithmeticBounded
#assert_axioms BtcLean.Consensus.PowParams.mainnet_retargetArithmeticBounded
#assert_axioms BtcLean.Consensus.PowParams.RetargetArithmeticBounded.retarget_mono
#assert_axioms BtcLean.Consensus.PowParams.RetargetArithmeticBounded.retarget_mono_left
open BtcLean.Consensus.PowParams in
#assert_axioms
  RetargetArithmeticBounded.permittedDifficultyTransition_calculateNextWorkRequired

/-! ## Header chains and fork choice -/

#assert_axioms BtcLean.Consensus.HeaderVersionParams.ofChainParams_mainnet
#assert_axioms BtcLean.Consensus.HeaderChainParams.mainnet
#assert_axioms BtcLean.Consensus.HeaderChainParams.mainnet_genesis_hash
#assert_axioms BtcLean.Consensus.HeaderChainParams.mainnet_genesis_prevBlockHash
#assert_axioms BtcLean.Consensus.HeaderChainParams.mainnet_genesis_proofOfWork
#assert_axioms BtcLean.Consensus.DifficultyContext.toHeaderContext_toDifficultyContext
#assert_axioms BtcLean.Consensus.HeaderContext.toDifficultyContext_toHeaderContext
#assert_axioms BtcLean.Consensus.HeaderContext.onTop_prevHeight_add_one
#assert_axioms BtcLean.Consensus.HeaderChainParams.bitsRule_requiredBits_holds_iff
#assert_axioms BtcLean.Consensus.HeaderChainParams.headerRule
#assert_axioms BtcLean.Consensus.HeaderChainParams.linkRule_holds_iff
#assert_axioms BtcLean.Consensus.HeaderChainParams.headerRule_holds_iff
#assert_axioms BtcLean.Consensus.HeaderChainParams.headerRule_link
#assert_axioms BtcLean.Consensus.HeaderChainParams.headerRule_proofOfWork
#assert_axioms BtcLean.Consensus.HeaderChainParams.headerRule_requiredBits
#assert_axioms BtcLean.Consensus.HeaderChainParams.headerRule_medianTimePast
#assert_axioms BtcLean.Consensus.HeaderChainParams.headerRule_version
#assert_axioms BtcLean.Consensus.HeaderChainParams.headerRule_timewarp
#assert_axioms BtcLean.Consensus.HeaderChainParams.headerRule_holds_iff_of_not_bip94
#assert_axioms BtcLean.Consensus.HeaderChainParams.checkHeaderChain_iff
#assert_axioms BtcLean.Consensus.HeaderChainParams.validHeaderChainRule
#assert_axioms BtcLean.Consensus.HeaderChainParams.mainnet_workOfTarget_powLimit
#assert_axioms BtcLean.Consensus.instDecidablePredValidHeaderChain
#assert_axioms BtcLean.Consensus.chainWork_lt_cons_of_proofOfWork
#assert_axioms BtcLean.Consensus.coreChainWork_eq_chainWork_of_lt
#assert_axioms BtcLean.Consensus.ValidHeaderChain.of_append
#assert_axioms BtcLean.Consensus.ValidHeaderChain.getLast?_eq
#assert_axioms BtcLean.Consensus.ValidHeaderChain.headerRule_of_append
#assert_axioms BtcLean.Consensus.ValidHeaderChain.proofOfWork
#assert_axioms BtcLean.Consensus.ValidHeaderChain.target_le_powLimit
#assert_axioms BtcLean.Consensus.ValidHeaderChain.isChain
#assert_axioms BtcLean.IsChain.exists_chain
#assert_axioms BtcLean.Consensus.ValidHeaderChain.tip_commits
#assert_axioms BtcLean.Consensus.ValidHeaderChain.timestampsAfterMedian
#assert_axioms BtcLean.Consensus.ValidHeaderChain.medianTimePast_le
#assert_axioms BtcLean.Consensus.ValidHeaderChain.bits_eq_of_not_boundary
#assert_axioms BtcLean.Consensus.ValidHeaderChain.bits_eq_of_boundary
#assert_axioms BtcLean.Consensus.ValidHeaderChain.mainnet_target_bounds
#assert_axioms BtcLean.Consensus.ValidHeaderChain.mainnet_permittedDifficultyTransition
#assert_axioms BtcLean.Consensus.ValidHeaderChain.chainWork_lt_cons
#assert_axioms BtcLean.Consensus.ValidHeaderChain.length_mul_le_chainWork
#assert_axioms BtcLean.Consensus.Preferred.work_eq
#assert_axioms BtcLean.Consensus.preferred_union_iff
#assert_axioms BtcLean.Consensus.not_preferred_of_lt
#assert_axioms BtcLean.Consensus.exists_preferred
#assert_axioms BtcLean.Consensus.isPreferred_iff
#assert_axioms BtcLean.Consensus.PreferredWithTieBreak.preferred
#assert_axioms BtcLean.Consensus.PreferredWithTieBreak.unique
#assert_axioms BtcLean.Consensus.exists_preferredWithTieBreak
#assert_axioms BtcLean.Consensus.preferred_iff_of_work_eq
#assert_axioms BtcLean.Consensus.preferredWithTieBreak_iff_of_work_eq
#assert_axioms BtcLean.Consensus.coreChainWork_lt_iff
#assert_axioms BtcLean.Consensus.HeaderChainParams.preferredHeaderChain_iff_coreChainWork
#assert_axioms BtcLean.Consensus.HeaderChainParams.preferredWithTieBreak_iff_coreChainWork
#assert_axioms BtcLean.Consensus.HeaderChainParams.preferredHeaderChain_extend
#assert_axioms BtcLean.Consensus.HeaderChainParams.PreferredHeaderChain.chainWork_eq
#assert_axioms BtcLean.Consensus.HeaderChainParams.preferredHeaderChain_union_iff
#assert_axioms BtcLean.Consensus.HeaderChainParams.not_preferredHeaderChain_of_lt
#assert_axioms BtcLean.Consensus.HeaderChainParams.exists_preferredHeaderChain
#assert_axioms BtcLean.Consensus.HeaderChainParams.isPreferredHeaderChain_iff
#assert_axioms BtcLean.Consensus.Pow.blockProof_le_of_deriveTarget
#assert_axioms BtcLean.Consensus.Pow.blockProof_0x01010000
#assert_axioms BtcLean.Consensus.ValidHeaderChain.mainnet_genesis_target
#assert_axioms BtcLean.Consensus.ValidHeaderChain.mainnet_target_add_one_lower
#assert_axioms BtcLean.Consensus.ValidHeaderChain.mainnet_chainWork_lt
#assert_axioms BtcLean.Consensus.ValidHeaderChain.mainnet_coreChainWork_eq
#assert_axioms BtcLean.Consensus.ValidHeaderChain.mainnet_coreChainWork_lt_iff
#assert_axioms
  BtcLean.Consensus.HeaderChainParams.mainnet_preferredHeaderChain_iff_coreChainWork
#assert_axioms BtcLean.Consensus.ValidHeaderChain.parent_target_le_powLimit
#assert_axioms BtcLean.Consensus.ValidHeaderChain.bits_eq_of_getElem?_of_not_boundary
#assert_axioms BtcLean.Consensus.ValidHeaderChain.permittedDifficultyTransition
#assert_axioms BtcLean.Consensus.HeaderChainParams.mainnetMinimalTarget_zero
#assert_axioms BtcLean.Consensus.HeaderChainParams.mainnetMaxChainWork_succ
#assert_axioms BtcLean.Consensus.HeaderChainParams.mainnetMaxChainWork_mono
#assert_axioms BtcLean.Consensus.HeaderChainParams.mainnetMaxChainWork_216063_lt
#assert_axioms BtcLean.Consensus.HeaderChainParams.pow_le_mainnetMaxChainWork_216064
#assert_axioms BtcLean.Consensus.HeaderChainParams.mainnetMinimalTarget_107
#assert_axioms
  BtcLean.Consensus.HeaderChainParams.mainnet_setCompact_calculateNextWorkRequired_of_compressed
#assert_axioms BtcLean.Consensus.ValidHeaderChain.mainnet_minimalTarget_le
#assert_axioms BtcLean.Consensus.ValidHeaderChain.mainnet_blockProof_le_minimalTarget
#assert_axioms BtcLean.Consensus.ValidHeaderChain.mainnet_chainWork_le_maxChainWork
#assert_axioms BtcLean.Consensus.ValidHeaderChain.mainnet_chainWork_lt_of_length_le
#assert_axioms BtcLean.Consensus.ValidHeaderChain.mainnet_coreChainWork_eq_of_length_le
#assert_axioms BtcLean.Consensus.ValidHeaderChain.mainnet_coreChainWork_lt_iff_of_length_le
#assert_axioms
  BtcLean.Consensus.HeaderChainParams.mainnet_preferredHeaderChain_iff_coreChainWork_of_length_le
#assert_axioms
  BtcLean.Consensus.HeaderChainParams.mainnet_preferredWithTieBreak_iff_coreChainWork_of_length_le
#assert_axioms BtcLean.Consensus.HeaderChainParams.mainnet_minimalTarget
#assert_axioms BtcLean.Consensus.HeaderChainParams.mainnet_maxChainWork
#assert_axioms BtcLean.Consensus.HeaderChainParams.maxChainWork_succ
#assert_axioms BtcLean.Consensus.HeaderChainParams.maxChainWork_mono
#assert_axioms BtcLean.Consensus.HeaderChainParams.minimalTarget_le_setCompact_powLimitCompact
#assert_axioms BtcLean.Consensus.PowParams.minDifficultyWalk_eq_some
#assert_axioms BtcLean.Consensus.ValidHeaderChain.minimalTarget_le
#assert_axioms BtcLean.Consensus.ValidHeaderChain.blockProof_le_minimalTarget
#assert_axioms BtcLean.Consensus.ValidHeaderChain.chainWork_le_maxChainWork
#assert_axioms BtcLean.Consensus.ValidHeaderChain.chainWork_lt_of_maxChainWork_lt
#assert_axioms BtcLean.Consensus.HeaderChainParams.testnet3_maxChainWork_216063_lt
#assert_axioms BtcLean.Consensus.HeaderChainParams.pow_le_testnet3_maxChainWork_216064
#assert_axioms BtcLean.Consensus.HeaderChainParams.testnet4_maxChainWork_216063_lt
#assert_axioms BtcLean.Consensus.HeaderChainParams.pow_le_testnet4_maxChainWork_216064
#assert_axioms BtcLean.Consensus.HeaderChainParams.signet_maxChainWork_226007_lt
#assert_axioms BtcLean.Consensus.HeaderChainParams.pow_le_signet_maxChainWork_226008
#assert_axioms BtcLean.Consensus.HeaderChainParams.signet_minimalTarget_112
#assert_axioms BtcLean.Consensus.ValidHeaderChain.testnet3_chainWork_lt_of_length_le
#assert_axioms BtcLean.Consensus.ValidHeaderChain.testnet4_chainWork_lt_of_length_le
#assert_axioms BtcLean.Consensus.ValidHeaderChain.signet_chainWork_lt_of_length_le
#assert_axioms BtcLean.Consensus.ValidHeaderChain.regtest_bits_eq
#assert_axioms BtcLean.Consensus.ValidHeaderChain.regtest_chainWork_eq
#assert_axioms BtcLean.Consensus.ValidHeaderChain.regtest_chainWork_lt_iff
#assert_axioms BtcLean.Consensus.ValidChain.testnet3_blockChainWork_lt_of_length_le
#assert_axioms BtcLean.Consensus.ValidChain.testnet3_coreBlockChainWork_lt_iff_of_length_le
#assert_axioms BtcLean.Consensus.testnet3_preferredBlockChain_iff_coreBlockChainWork_of_length_le
open BtcLean.Consensus in
#assert_axioms
  testnet3_preferredWithTieBreak_blockChainWork_iff_coreBlockChainWork_of_length_le
#assert_axioms BtcLean.Consensus.ValidChain.testnet4_blockChainWork_lt_of_length_le
#assert_axioms BtcLean.Consensus.ValidChain.testnet4_coreBlockChainWork_lt_iff_of_length_le
#assert_axioms BtcLean.Consensus.testnet4_preferredBlockChain_iff_coreBlockChainWork_of_length_le
open BtcLean.Consensus in
#assert_axioms
  testnet4_preferredWithTieBreak_blockChainWork_iff_coreBlockChainWork_of_length_le
#assert_axioms BtcLean.Consensus.ValidChain.signet_blockChainWork_lt_of_length_le
#assert_axioms BtcLean.Consensus.ValidChain.signet_coreBlockChainWork_lt_iff_of_length_le
#assert_axioms BtcLean.Consensus.signet_preferredBlockChain_iff_coreBlockChainWork_of_length_le
#assert_axioms
  BtcLean.Consensus.signet_preferredWithTieBreak_blockChainWork_iff_coreBlockChainWork_of_length_le
#assert_axioms BtcLean.Consensus.ValidChain.regtest_blockChainWork_eq
#assert_axioms BtcLean.Consensus.ValidChain.regtest_blockChainWork_lt_of_length_lt
#assert_axioms BtcLean.Consensus.ValidChain.regtest_coreBlockChainWork_lt_iff_of_length_lt
#assert_axioms BtcLean.Consensus.regtest_preferredBlockChain_iff_coreBlockChainWork_of_length_lt
#assert_axioms
  BtcLean.Consensus.regtest_preferredWithTieBreak_blockChainWork_iff_coreBlockChainWork_of_length_lt


/-! ## Connecting blocks and valid block chains -/

#assert_axioms BtcLean.Consensus.ChainState.height_successor
#assert_axioms BtcLean.Consensus.ChainState.headers_successor
#assert_axioms BtcLean.Consensus.ChainState.chainWork_successor
#assert_axioms BtcLean.Consensus.blockConnectsRule_holds_iff
#assert_axioms BtcLean.Consensus.instDecidableBlockConnects
#assert_axioms BtcLean.Consensus.connectBlock_eq_some_iff
#assert_axioms BtcLean.Consensus.connectBlock_eq_none_iff
#assert_axioms BtcLean.Consensus.connectBlockVerdict_eq_error
#assert_axioms BtcLean.Consensus.connectBlockVerdict_eq_error_first
#assert_axioms BtcLean.Consensus.BlockConnects.spentCoins_spendable
#assert_axioms BtcLean.Consensus.BlockConnects.supplyPremises
#assert_axioms BtcLean.Consensus.BlockConnects.totalValue_successor_le
#assert_axioms BtcLean.Consensus.not_blockConnects_of_blockSpentCoinsCore?_eq_none
#assert_axioms BtcLean.Consensus.ChainState.filteredOf_genesis
#assert_axioms BtcLean.Consensus.ChainState.filteredOf_successor
#assert_axioms BtcLean.Consensus.ChainState.filteredOf_successors
#assert_axioms BtcLean.Consensus.BlocksConnect.totalValue_successors_le
#assert_axioms BtcLean.Consensus.ValidChain.totalValue_mainnet_lt_maxMoney
#assert_axioms BtcLean.Consensus.ChainState.headers_successors
#assert_axioms BtcLean.Consensus.connectBlocks_eq_some_iff
#assert_axioms BtcLean.Consensus.checkValidChain_iff
#assert_axioms BtcLean.Consensus.validChainRule
#assert_axioms BtcLean.Consensus.BlocksConnect.validHeaderChain
#assert_axioms BtcLean.Consensus.ValidChain.validHeaderChain
#assert_axioms BtcLean.Consensus.blocksConnect_append_iff
#assert_axioms BtcLean.Consensus.ValidChain.of_append
#assert_axioms BtcLean.Consensus.ValidChain.blockChainWork_lt
#assert_axioms BtcLean.Consensus.preferredBlockChain_extend
#assert_axioms BtcLean.Consensus.PreferredBlockChain.blockChainWork_eq
#assert_axioms BtcLean.Consensus.PreferredBlockChain.validHeaderChain
#assert_axioms BtcLean.Consensus.not_preferredBlockChain_of_lt
#assert_axioms BtcLean.Consensus.exists_preferredBlockChain
#assert_axioms BtcLean.Consensus.isPreferredBlockChain_iff
#assert_axioms BtcLean.Consensus.blockChainHeaders_length
#assert_axioms BtcLean.Consensus.coreBlockChainWork_eq_of_lt
#assert_axioms BtcLean.Consensus.preferredBlockChain_iff_coreBlockChainWork
#assert_axioms BtcLean.Consensus.preferredWithTieBreak_blockChainWork_iff_coreBlockChainWork
#assert_axioms BtcLean.Consensus.ValidChain.mainnet_blockChainWork_lt_of_length_le
#assert_axioms BtcLean.Consensus.ValidChain.mainnet_coreBlockChainWork_lt_iff_of_length_le
#assert_axioms BtcLean.Consensus.mainnet_preferredBlockChain_iff_coreBlockChainWork_of_length_le
#assert_axioms
  BtcLean.Consensus.mainnet_preferredWithTieBreak_blockChainWork_iff_coreBlockChainWork_of_length_le
#assert_axioms BtcLean.UtxoSet.lookup_spend_congr
#assert_axioms BtcLean.UtxoSet.lookup_create_congr
#assert_axioms BtcLean.UtxoSet.lookup_applyCore_congr
#assert_axioms BtcLean.UtxoSet.lookup_applyCore_of_notMem
#assert_axioms BtcLean.CoinMap.lookup_toUtxoSet
#assert_axioms BtcLean.CoinMap.toUtxoSet_empty
#assert_axioms BtcLean.CoinMap.lookup_restrict
#assert_axioms BtcLean.CoinMap.getElem?_writeBack
#assert_axioms BtcLean.UtxoSet.lookup_applyTxsCore_congr
#assert_axioms BtcLean.UtxoSet.lookup_applyTxsCore_of_notMem
#assert_axioms BtcLean.UtxoSet.blockSpentCoinsCore?_congr
#assert_axioms BtcLean.UtxoSet.checkBlockInputsCore_congr
#assert_axioms BtcLean.Consensus.createsNoUnspent_congr
#assert_axioms BtcLean.Consensus.connectBlockVerdict_find?_congr
#assert_axioms BtcLean.Consensus.fastConnectBlockVerdict_toChainState
#assert_axioms BtcLean.Consensus.fastConnectBlock_toChainState
#assert_axioms BtcLean.Consensus.fastConnectBlocks_toChainState
#assert_axioms BtcLean.Consensus.FastChainState.toChainState_genesis
#assert_axioms BtcLean.Secp256k1.Field.invLoop_spec
#assert_axioms BtcLean.Secp256k1.Field.inv_eq_invEuclid
#assert_axioms BtcLean.Secp256k1.JacobianPoint.toAffine_double
#assert_axioms BtcLean.Secp256k1.JacobianPoint.toAffine_addAffine
#assert_axioms BtcLean.Secp256k1.JacobianPoint.toAffine_addPoint
#assert_axioms BtcLean.Secp256k1.JacobianPoint.reduced_smul
#assert_axioms BtcLean.Secp256k1.JacobianPoint.toAffine_smul
#assert_axioms BtcLean.Secp256k1.Point.smul_eq_smulFast
#assert_axioms BtcLean.TxBody.creates_eq_createsFast
#assert_axioms BtcLean.CoinMap.toUtxoSet_applyCore
#assert_axioms BtcLean.CoinMap.toUtxoSet_ofEntries
#assert_axioms BtcLean.UtxoSet.blockSpentCoinsCore?_eq_fast
#assert_axioms BtcLean.UtxoSet.checkBlockInputsCore_eq_fast
#assert_axioms BtcLean.UtxoSet.applyTxsCore_eq_fast
#assert_axioms BtcLean.Consensus.blockInputsCoreRule_eq_fast

/-! ## Consensus: repeated txids (issue 27) -/

#assert_axioms BtcLean.Tx.outputs_length_le_of_strippedSize
#assert_axioms BtcLean.Consensus.BlockConnects.outputs_length_le
#assert_axioms BtcLean.Consensus.NoTxidCollision.body_eq
#assert_axioms BtcLean.Consensus.NoTxidCollision.of_collisionResistant
#assert_axioms BtcLean.Consensus.NoTxidCollision.mono
#assert_axioms BtcLean.Tx.coinbase_iff_of_body_eq
#assert_axioms BtcLean.UtxoSet.mem_applyCore
#assert_axioms BtcLean.UtxoSet.mem_applyTxsCore_take
#assert_axioms BtcLean.UtxoSet.mem_applyCore_spendable
#assert_axioms BtcLean.UtxoSet.mem_applyTxsCore_take_spendable
#assert_axioms BtcLean.UtxoSet.mem_applyTxsCore_take_of_mem_spends
#assert_axioms BtcLean.UtxoSet.mem_applyTxs_take
#assert_axioms BtcLean.Consensus.BlockConnects.txid_ne_of_createsNoUnspent
#assert_axioms BtcLean.Consensus.BlockConnects.fresh_of_createsNoUnspent
#assert_axioms BtcLean.Consensus.BlockConnects.coreFresh_of_createsNoUnspent
#assert_axioms BtcLean.Consensus.BlockConnects.fresh_of_bip30Enforced

#assert_axioms BtcLean.Consensus.spentStaysSpent_genesis
#assert_axioms BtcLean.Consensus.BlockConnects.txid_new_of_spentStaysSpent
#assert_axioms BtcLean.Consensus.BlockConnects.mem_of_creates_old
#assert_axioms BtcLean.Consensus.BlockConnects.creates_notMem_of_spentStaysSpent
#assert_axioms BtcLean.Consensus.BlockConnects.spentStaysSpent_successor
#assert_axioms BtcLean.Consensus.ChainState.successors_take_succ
#assert_axioms BtcLean.Consensus.ChainState.height_successors
#assert_axioms BtcLean.Consensus.BlocksConnect.getElem
#assert_axioms BtcLean.Consensus.ValidChain.coinbase_of_mem_history
#assert_axioms BtcLean.Consensus.ValidChain.coinbaseNewOrOverwrites
#assert_axioms BtcLean.Consensus.ValidChain.spentStaysSpent
#assert_axioms BtcLean.Consensus.ValidChain.coreFresh
#assert_axioms BtcLean.Consensus.ValidChain.createsNoUnspent
#assert_axioms BtcLean.Consensus.ValidChain.fresh
#assert_axioms BtcLean.Consensus.ChainParams.mainnet_bip34ImpliesBip30Limit_le
#assert_axioms BtcLean.Consensus.ValidChain.coreFresh_mainnet
#assert_axioms BtcLean.Consensus.ValidChain.fresh_mainnet
#assert_axioms BtcLean.Consensus.ValidChain.coinbaseHeightPrefix_prefix_of_repeat
#assert_axioms BtcLean.Consensus.ValidChain.preBip34CoinbaseRepeatsUnspent
#assert_axioms BtcLean.Consensus.ValidChain.coreFresh_mainnet_of_preBip34Data
#assert_axioms BtcLean.Consensus.ValidChain.fresh_mainnet_of_preBip34Data

#assert_axioms BtcLean.Consensus.ChainParams.testnet3Genesis_hash
#assert_axioms BtcLean.Consensus.ChainParams.testnet3Genesis_merkleRoot
#assert_axioms BtcLean.Consensus.PowParams.testnet3_interval
#assert_axioms BtcLean.Consensus.PowParams.testnet3_powLimitCompact
#assert_axioms BtcLean.Consensus.PowParams.testnet3_retargetBounded
#assert_axioms BtcLean.Consensus.HeaderChainParams.testnet3_genesis_hash
#assert_axioms BtcLean.Consensus.HeaderChainParams.testnet3_genesis_proofOfWork

#assert_axioms BtcLean.Consensus.ChainParams.testnet4Genesis_hash
#assert_axioms BtcLean.Consensus.ChainParams.testnet4Genesis_merkleRoot
#assert_axioms BtcLean.Consensus.PowParams.testnet4_interval
#assert_axioms BtcLean.Consensus.PowParams.testnet4_powLimitCompact
#assert_axioms BtcLean.Consensus.PowParams.testnet4_retargetBounded
#assert_axioms BtcLean.Consensus.HeaderChainParams.testnet4_genesis_hash
#assert_axioms BtcLean.Consensus.HeaderChainParams.testnet4_genesis_proofOfWork

#assert_axioms BtcLean.Consensus.ChainParams.signetGenesis_hash
#assert_axioms BtcLean.Consensus.ChainParams.signetGenesis_merkleRoot
#assert_axioms BtcLean.Consensus.PowParams.signet_interval
#assert_axioms BtcLean.Consensus.PowParams.signet_powLimitCompact
#assert_axioms BtcLean.Consensus.PowParams.signet_retargetBounded
#assert_axioms BtcLean.Consensus.HeaderChainParams.signet_genesis_hash
#assert_axioms BtcLean.Consensus.HeaderChainParams.signet_genesis_proofOfWork

#assert_axioms BtcLean.Consensus.ChainParams.regtestGenesis_hash
#assert_axioms BtcLean.Consensus.ChainParams.regtestGenesis_merkleRoot
#assert_axioms BtcLean.Consensus.PowParams.regtest_interval
#assert_axioms BtcLean.Consensus.PowParams.regtest_powLimitCompact
#assert_axioms BtcLean.Consensus.PowParams.regtest_calculateNextWorkRequired
#assert_axioms BtcLean.Consensus.HeaderChainParams.regtest_genesis_hash
#assert_axioms BtcLean.Consensus.HeaderChainParams.regtest_genesis_proofOfWork

#assert_axioms BtcLean.Consensus.HeaderContext.timewarpRule_holds_of_not_bip94
#assert_axioms BtcLean.Consensus.HeaderContext.timewarpRule_holds_iff
#assert_axioms BtcLean.Consensus.HeaderChainParams.headerRuleBip94_holds_iff
#assert_axioms BtcLean.Consensus.validHeaderChainBip94_iff
#assert_axioms BtcLean.Consensus.HeaderChainParams.headerRuleBip94_holds_iff_of_not_bip94
#assert_axioms BtcLean.Consensus.HeaderChainParams.mainnet_headerRuleBip94_holds_iff
#assert_axioms BtcLean.Consensus.ValidHeaderChainBip94.validHeaderChain
#assert_axioms BtcLean.Consensus.validHeaderChainBip94_iff_of_not_bip94
#assert_axioms BtcLean.Consensus.mainnet_validHeaderChainBip94_iff

#assert_axioms BtcLean.Consensus.checkSignetBlockSolution
#assert_axioms BtcLean.Consensus.checkSignetBlockSolution_of_hash_eq_genesis
#assert_axioms BtcLean.Consensus.signetBlockData_length
#assert_axioms BtcLean.Consensus.signetToSign_inputs_ne_nil
#assert_axioms BtcLean.Consensus.signetSolutionRule_holds_of_none
#assert_axioms BtcLean.Consensus.signetSolutionRule_holds_iff
#assert_axioms BtcLean.Script.Token.signetRewrite_length_le
#assert_axioms BtcLean.Consensus.clearSignetSection_length_le
#assert_axioms BtcLean.Consensus.clearSignetSection_length_lt
#assert_axioms BtcLean.Consensus.mainnet_signetSolutionRule_holds

#assert_axioms BtcLean.Consensus.ThresholdChecker.stateFor_of_alwaysActive
#assert_axioms BtcLean.Consensus.ThresholdChecker.stateFor_of_neverActive
#assert_axioms BtcLean.Consensus.ThresholdChecker.stateFor_nil
#assert_axioms BtcLean.Consensus.ThresholdChecker.periodParent_drop
#assert_axioms BtcLean.Consensus.ThresholdChecker.stateForPeriod_drop
#assert_axioms BtcLean.Consensus.ThresholdChecker.stateFor_drop_of_le_mod
#assert_axioms BtcLean.Consensus.ThresholdChecker.step_active
#assert_axioms BtcLean.Consensus.ThresholdChecker.step_failed
#assert_axioms BtcLean.Consensus.ThresholdChecker.start_le_of_stateForPeriod_ne_defined
#assert_axioms BtcLean.Consensus.ThresholdChecker.medianTimePast_periodParent_le
#assert_axioms BtcLean.Consensus.ThresholdChecker.stateForPeriod_active_of_le
#assert_axioms BtcLean.Consensus.ThresholdChecker.stateForPeriod_failed_of_le
#assert_axioms BtcLean.Consensus.ThresholdChecker.stateForPeriod_succ_of_lockedIn

#assert_axioms BtcLean.Consensus.Bip9Deployment.signals_iff
#assert_axioms BtcLean.Consensus.VersionBitsParams.testnet4_taproot_active
#assert_axioms BtcLean.Consensus.VersionBitsParams.signet_taproot_active
#assert_axioms BtcLean.Consensus.VersionBitsParams.regtest_taproot_active
#assert_axioms BtcLean.Consensus.VersionBitsParams.testDummy_failed
#assert_axioms BtcLean.Consensus.VersionBitsParams.mainnet_taproot_active_of_lockedIn
#assert_axioms BtcLean.Consensus.VersionBitsParams.testnet3_taproot_active_of_lockedIn
#assert_axioms BtcLean.UtxoSet.lookup_create_cases
#assert_axioms BtcLean.Consensus.ValidChain.coinbase_creates_mem_of_le_maturity
#assert_axioms BtcLean.Consensus.ValidChain.repeat_creates_mem_of_le_maturity
#assert_axioms BtcLean.Consensus.ValidChain.preBip34CoinbaseRepeatsUnspent_of_maturity
#assert_axioms BtcLean.Consensus.mainnetPreBip34Repeats_eq_append
#assert_axioms BtcLean.Consensus.ValidChain.coreFresh_mainnet_of_preBip34DataMaturity
#assert_axioms BtcLean.Consensus.ValidChain.fresh_mainnet_of_preBip34DataMaturity

#assert_axioms BtcLean.UtxoSet.matureValue_le_totalValue
#assert_axioms BtcLean.UtxoSet.spentValue_le_matureValue
#assert_axioms BtcLean.UtxoSet.matureValue_applyCore_le_of_coinbase
#assert_axioms BtcLean.UtxoSet.matureValue_applyCore_le_of_inputsValid
#assert_axioms BtcLean.Consensus.BlockConnects.matureValue_applyTxsCore_take_le
#assert_axioms BtcLean.Consensus.ValidChain.spentValue_lt_maxMoney_mainnet
#assert_axioms BtcLean.Consensus.ValidChain.inputsValid_iff_mainnet
#assert_axioms BtcLean.UtxoSet.matureValue_applyCore_le_of_cover
#assert_axioms BtcLean.UtxoSet.matureValue_applyTxsCore_take_le
#assert_axioms BtcLean.Consensus.ValidChain.blockInputsValidCore_iff_mainnet

#assert_axioms BtcLean.Consensus.periodSubsidySum_eq
#assert_axioms BtcLean.Consensus.sum_blockSubsidy_le
#assert_axioms BtcLean.Consensus.ChainParams.subsidyBelowMaxMoney_iff
#assert_axioms BtcLean.Consensus.sum_blockSubsidy_lt_maxMoney
#assert_axioms BtcLean.Consensus.ChainParams.mainnet_subsidyBelowMaxMoney
#assert_axioms BtcLean.Consensus.ValidChain.totalValue_lt_maxMoney
#assert_axioms BtcLean.UtxoSet.matureValue_applyCore_add_fee_le_of_cover
#assert_axioms BtcLean.UtxoSet.blockFees_add_matureValue_le
#assert_axioms BtcLean.BlockInputsValidCore.blockFees_le_totalValue
#assert_axioms BtcLean.Consensus.ValidChain.spentValue_lt_maxMoney
#assert_axioms BtcLean.Consensus.ValidChain.inputsValid_iff
#assert_axioms BtcLean.Consensus.ValidChain.blockInputsValidCore_iff
#assert_axioms BtcLean.Consensus.ValidChain.blockFees_lt_maxMoney
#assert_axioms BtcLean.Consensus.ValidChain.feesRule_holds_of_inputs
#assert_axioms BtcLean.BlockInputsValidCore.exists_blockSpentCoinsCore?
#assert_axioms BtcLean.Consensus.ValidChain.feesRule_holds_of_blockInputsValidCore
#assert_axioms BtcLean.Consensus.preBip34CoinbaseRepeatsUnspent_of_bip34Height_le_one
#assert_axioms BtcLean.Consensus.ValidChain.coreFresh_of_bip34Height_le_one
#assert_axioms BtcLean.Consensus.ValidChain.createsNoUnspent_of_bip34Height_le_one
#assert_axioms BtcLean.Consensus.ValidChain.fresh_of_bip34Height_le_one
#assert_axioms BtcLean.Consensus.ChainParams.testnet3_bip34ImpliesBip30Limit_le
#assert_axioms BtcLean.Consensus.ChainParams.testnet4_bip34ImpliesBip30Limit_le
#assert_axioms BtcLean.Consensus.ChainParams.signet_bip34ImpliesBip30Limit_le
#assert_axioms BtcLean.Consensus.ChainParams.regtest_bip34ImpliesBip30Limit_le
#assert_axioms BtcLean.Consensus.ValidChain.coreFresh_testnet4
#assert_axioms BtcLean.Consensus.ValidChain.createsNoUnspent_testnet4
#assert_axioms BtcLean.Consensus.ValidChain.fresh_testnet4
#assert_axioms BtcLean.Consensus.ValidChain.coreFresh_signet
#assert_axioms BtcLean.Consensus.ValidChain.createsNoUnspent_signet
#assert_axioms BtcLean.Consensus.ValidChain.fresh_signet
#assert_axioms BtcLean.Consensus.ValidChain.coreFresh_regtest
#assert_axioms BtcLean.Consensus.ValidChain.createsNoUnspent_regtest
#assert_axioms BtcLean.Consensus.ValidChain.fresh_regtest
#assert_axioms BtcLean.Consensus.ValidChain.coreFresh_testnet3
#assert_axioms BtcLean.Consensus.ValidChain.fresh_testnet3
#assert_axioms BtcLean.Consensus.ValidChain.preBip34CoinbaseRepeatsUnspent_testnet3
#assert_axioms BtcLean.Consensus.ValidChain.coreFresh_testnet3_of_preBip34Data
#assert_axioms BtcLean.Consensus.ValidChain.fresh_testnet3_of_preBip34Data
#assert_axioms BtcLean.Consensus.ChainParams.testnet3_subsidyBelowMaxMoney
#assert_axioms BtcLean.Consensus.ChainParams.testnet4_subsidyBelowMaxMoney
#assert_axioms BtcLean.Consensus.ChainParams.signet_subsidyBelowMaxMoney
#assert_axioms BtcLean.Consensus.ChainParams.regtest_subsidyBelowMaxMoney
#assert_axioms BtcLean.Consensus.ValidChain.totalValue_regtest_le

#assert_axioms BtcLean.Script.checkSignatureEncoding_encode
#assert_axioms BtcLean.Script.SpendContext.checkEcdsa_encode_sign
#assert_axioms BtcLean.Script.eval_keyHashScript
#assert_axioms BtcLean.Script.findAndDelete_keyHashScript
#assert_axioms BtcLean.Script.eval_pushes
#assert_axioms BtcLean.Script.verifyScript_eq_verifyLegacy
#assert_axioms BtcLean.Script.verifyScript_payToPubKeyHash
#assert_axioms BtcLean.Script.scriptCheck_payToPubKeyHash
#assert_axioms BtcLean.Script.scriptCheck_payToPubKeyHash_compressed
#assert_axioms BtcLean.Script.scriptCheck_payToPubKeyHash_uncompressed
#assert_axioms BtcLean.Script.read_pushEncoding
#assert_axioms BtcLean.Script.isPushOnly_pushes
#assert_axioms BtcLean.Script.eval_scriptHashScript
#assert_axioms BtcLean.Script.verifyScript_eq_ok_of_payToScriptHash
#assert_axioms BtcLean.Script.verifyWitnessProgram_keyHash
#assert_axioms BtcLean.Script.verifyScript_payToWitnessPubKeyHash
#assert_axioms BtcLean.Script.scriptCheck_payToWitnessPubKeyHash
#assert_axioms BtcLean.Script.verifyScript_payToScriptHashWitnessPubKeyHash
#assert_axioms BtcLean.Script.scriptCheck_payToScriptHashWitnessPubKeyHash
#assert_axioms BtcLean.Script.encode_append_ne_of_parseSec1
#assert_axioms BtcLean.Script.eval_payToPubKeyScript
#assert_axioms BtcLean.Script.findAndDelete_payToPubKeyScript
#assert_axioms BtcLean.Script.verifyScript_payToPubKey
#assert_axioms BtcLean.Script.scriptCheck_payToPubKey
#assert_axioms BtcLean.Script.scriptCheck_payToPubKey_compressed
#assert_axioms BtcLean.Script.scriptCheck_payToPubKey_uncompressed
#assert_axioms BtcLean.Script.matchSignatures_of_sublist
#assert_axioms BtcLean.Script.checkMultiSig_eq_ok
#assert_axioms BtcLean.Script.eval_multisigScript
#assert_axioms BtcLean.Script.findAndDelete_multisigScript
#assert_axioms BtcLean.Script.multisigScriptCode_multisigScript
#assert_axioms BtcLean.Script.EcdsaSigned.checkEcdsa
#assert_axioms BtcLean.Script.verifyScript_multisig
#assert_axioms BtcLean.Script.scriptCheck_multisig
#assert_axioms BtcLean.Script.verifyScript_payToScriptHashMultisig
#assert_axioms BtcLean.Script.scriptCheck_payToScriptHashMultisig
#assert_axioms BtcLean.Script.verifyScript_payToWitnessScriptHashMultisig
#assert_axioms BtcLean.Script.scriptCheck_payToWitnessScriptHashMultisig
#assert_axioms BtcLean.Script.verifyWitnessProgram_scriptHashMultisig
#assert_axioms BtcLean.Script.verifyScript_payToScriptHashWitnessScriptHashMultisig
#assert_axioms BtcLean.Script.scriptCheck_payToScriptHashWitnessScriptHashMultisig
#assert_axioms BtcLean.Script.connectBlockScriptsRule_holds_of_forall_scriptCheck
#assert_axioms BtcLean.Script.SignedInput.scriptCheck
#assert_axioms BtcLean.Script.connectBlockScriptsRule_holds_of_forall_signedInput
#assert_axioms BtcLean.Script.SignedThresholdTapscript.signedThresholdTapscriptMinimal
#assert_axioms BtcLean.Consensus.ScriptFlagParams.blockScriptFlags_p2sh_of_witness
#assert_axioms BtcLean.Consensus.ScriptFlagParams.mainnet_blockScriptFlags_p2sh_of_witness
#assert_axioms BtcLean.Tx.inputs_length_lt_of_strippedSize
#assert_axioms BtcLean.Tx.WellFormed.inputs_length_lt
#assert_axioms BtcLean.Tx.toNat_ofNat_inputIndex_of_strippedSize
#assert_axioms BtcLean.Tx.WellFormed.toNat_ofNat_inputIndex
#assert_axioms BtcLean.Tx.CheckTransaction.toNat_ofNat_inputIndex
#assert_axioms BtcLean.Block.AllCheckTransaction.toNat_ofNat_inputIndex
#assert_axioms BtcLean.Tx.inputWitness_length_le_encode
#assert_axioms BtcLean.Block.inputWitness_length_le_maxBlockWeight
#assert_axioms BtcLean.Block.toNat_ofNat_opcodePosition_of_inputWitness
#assert_axioms BtcLean.Script.Taproot.mem_of_mem_stripAnnex
#assert_axioms BtcLean.Script.Taproot.mem_of_stripAnnex_reverse_eq_cons_cons
#assert_axioms BtcLean.Block.toNat_ofNat_opcodePosition_of_tapscript
#assert_axioms BtcLean.Block.toNat_ofNat_opcodePosition_of_reflTransGen_runStep
#assert_axioms BtcLean.Block.toNat_ofNat_opcodePosition_of_tapscript_reflTransGen_runStep

#assert_axioms BtcLean.Script.itemInputs_eq_nil_of_coinbase
#assert_axioms BtcLean.Script.itemInputs_eq_range
#assert_axioms BtcLean.Script.connectBlockScriptsRule_holds_iff_items
#assert_axioms BtcLean.Script.scripts_iff_items
#assert_axioms BtcLean.Script.scripts_iff_items_of_blockSpentCoinsCore?_eq_some

end Tests.AxiomAudit
