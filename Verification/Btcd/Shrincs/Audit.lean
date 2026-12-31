import Shrincs.VerifyAudit
import Shrincs.AuthPath
import Shrincs.BalancedBuildSub
import Shrincs.BalancedCacheAuthPath
import Shrincs.BalancedCacheRep
import Shrincs.BalancedCopy
import Shrincs.BuildNodeCache
import Shrincs.CacheBuildBalanced
import Shrincs.CacheBuildFixed
import Shrincs.CacheMap
import Shrincs.CacheRep
import Shrincs.FreshCache
import Shrincs.FxmssAuthPath
import Shrincs.FxmssFold
import Shrincs.FxmssNode
import Shrincs.FxmssSign
import Shrincs.FxmssSubtree
import Shrincs.FxmssTreeFacts
import Shrincs.GenerateKey
import Shrincs.GenerateKeyCached
import Shrincs.Hmac
import Shrincs.KeyMaterial
import Shrincs.KeySpec
import Shrincs.Keys
import Shrincs.LeafSelect
import Shrincs.LeafSize
import Shrincs.NewBalancedCache
import Shrincs.NewNodeCache
import Shrincs.NodeCacheAuthPath
import Shrincs.NodeCacheShared
import Shrincs.NodeRow
import Shrincs.Once
import Shrincs.ParLeaves
import Shrincs.PrfMsg
import Shrincs.SemanticsGuard
import Shrincs.Sign
import Shrincs.SignCached
import Shrincs.SignCachedShared
import Shrincs.SignStateful
import Shrincs.SignStatefulCached
import Shrincs.SignStateless
import Shrincs.SignVerify
import Shrincs.SigningRep
import Shrincs.SlRoot
import Shrincs.SphxSign
import Shrincs.Std
import Shrincs.StdBigEndian
import Shrincs.SyncInit
import Shrincs.TopLayer
import Shrincs.TopLayerShared
import Shrincs.TreeCacheable
import Shrincs.TreeCode
import Shrincs.TreeConstructors
import Shrincs.TreeKeygen
import Shrincs.TreeSign
import Shrincs.UnbalancedNodes
import Shrincs.WaitGroup
import Shrincs.WorkerChunks
import Shrincs.WorkerPool
import Shrincs.WorkerShares
import Shrincs.WorkerSlots
import Shrincs.WotsKeygen
import Shrincs.WotsSecrets
import Shrincs.WotsSign
import Lean

/-!
  # Axiom audit for SHRINCS signing and key generation

  The imported verifier audit also runs when building the complete audit.
  Check signing and key generation under the same axiom policy.
-/

open Lean Elab Command in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``Perennial.ShrincsGo.shl1_u32,
      ``Perennial.ShrincsGo.shl1_add1_u32,
      ``Perennial.ShrincsGo.authBytesLength,
      ``Perennial.ShrincsGo.authBytesStep,
      ``Perennial.ShrincsGo.wpAuthPath,
      ``Perennial.ShrincsGo.wpBalancedBuildSub,
      ``Perennial.ShrincsGo.wpBalancedCacheAuthPath,
      ``Perennial.ShrincsGo.balancedCache_fields,
      ``Perennial.ShrincsGo.ownBalanced_top,
      ``Perennial.ShrincsGo.cacheMask,
      ``Perennial.ShrincsGo.cacheLocal,
      ``Perennial.ShrincsGo.cacheIndex,
      ``Perennial.ShrincsGo.cacheSibling,
      ``Perennial.ShrincsGo.pathFront_length,
      ``Perennial.ShrincsGo.pathFilled_length,
      ``Perennial.ShrincsGo.wpWriteCachedSibling,
      ``Perennial.ShrincsGo.cachedRows_acc,
      ``Perennial.ShrincsGo.wpBuildNodeCache_existing,
      ``Perennial.ShrincsGo.wpBuildNodeCache,
      ``Perennial.ShrincsGo.wpCacheBuildBalanced,
      ``Perennial.ShrincsGo.wpCacheBuildFixed,
      ``Perennial.ShrincsGo.intoValInjNodePos,
      ``Perennial.ShrincsGo.nodeCache_fields,
      ``Perennial.ShrincsGo.freshCache_ownCache,
      ``Perennial.ShrincsGo.partialPath_length,
      ``Perennial.ShrincsGo.wpWriteSibling,
      ``Perennial.ShrincsGo.wpFxmssAuthPath,
      ``Perennial.ShrincsGo.wpFxmssFold,
      ``Perennial.ShrincsGo.wpFxmssNode,
      ``Perennial.ShrincsGo.shr_xor1_u64,
      ``Perennial.ShrincsGo.fxmssSibling_inRange,
      ``Perennial.ShrincsGo.wpWotsCSign_res,
      ``Perennial.ShrincsGo.fxmssSign_of_error,
      ``Perennial.ShrincsGo.fxmssSign_of_ok,
      ``Perennial.ShrincsGo.shift_toNat,
      ``Perennial.ShrincsGo.wpFxmssSubtreeRows,
      ``Perennial.ShrincsGo.wpFxmssSubtree,
      ``Perennial.ShrincsGo.fxmss_leaf,
      ``Perennial.ShrincsGo.fxmss_parent,
      ``Perennial.ShrincsGo.wpGenerateKey,
      ``Perennial.ShrincsGo.wpGenerateKey_of,
      ``Perennial.ShrincsGo.wpWithNodeCache,
      ``Perennial.ShrincsGo.wpGenerateKeyCachedReady,
      ``Perennial.ShrincsGo.wpGenerateKeyCached,
      ``Perennial.ShrincsGo.wpGenerateKeyCached_of,
      ``Perennial.ShrincsGo.xorPrefix_step,
      ``Perennial.ShrincsGo.xorPrefix_getElem,
      ``Perennial.ShrincsGo.zipWith_replicate_right,
      ``Perennial.ShrincsGo.toU8_hmacPad,
      ``Perennial.ShrincsGo.hmacSha256_eq,
      ``Perennial.ShrincsGo.wpUnwrap,
      ``Perennial.ShrincsGo.digest_loc_ne,
      ``Perennial.ShrincsGo.wpUnwrapNew,
      ``Perennial.ShrincsGo.wpFipsNew,
      ``Perennial.ShrincsGo.wpHmacNew,
      ``Perennial.ShrincsGo.hmacWriteSpec,
      ``Perennial.ShrincsGo.wpHmacSum,
      ``Perennial.ShrincsGo.wpNewLeafSecret,
      ``Perennial.ShrincsGo.privateKey_fields,
      ``Perennial.ShrincsGo.auxRep_eq,
      ``Perennial.ShrincsGo.wpCopySeedWindow,
      ``Perennial.ShrincsGo.wpModeSeedBoth,
      ``Perennial.ShrincsGo.w8_eq_iff_toNat,
      ``Perennial.ShrincsGo.shrincsKeygen_invalid,
      ``Perennial.ShrincsGo.shrincsKeygen_valid,
      ``Perennial.ShrincsGo.shrincsKeygen_ok,
      ``Perennial.ShrincsGo.prescribed_ne_custom,
      ``Perennial.ShrincsGo.wpBalancedInvalid,
      ``Perennial.ShrincsGo.wpStructureTreeInvalid,
      ``Perennial.ShrincsGo.wpStructureTreePtr,
      ``Perennial.ShrincsGo.structure_fields,
      ``Perennial.ShrincsGo.wpPubKey,
      ``Perennial.ShrincsGo.wpStructure,
      ``Perennial.ShrincsGo.wpPublicKeySerialize,
      ``Perennial.ShrincsGo.wpPrivateKeySerialize,
      ``Perennial.ShrincsGo.wpParsePublicKey,
      ``Perennial.ShrincsGo.wpParsePrivateKey,
      ``Perennial.ShrincsGo.slice_append_slice,
      ``Perennial.ShrincsGo.slice_two,
      ``Perennial.ShrincsGo.split48,
      ``Perennial.ShrincsGo.slice16_length,
      ``Perennial.ShrincsGo.split82,
      ``Perennial.ShrincsGo.parsedPublicKey_append,
      ``Perennial.ShrincsGo.parsedPublicKey_bytes,
      ``Perennial.ShrincsGo.parsedPrivateKey_append,
      ``Perennial.ShrincsGo.parsedPrivateKey_wellFormed,
      ``Perennial.ShrincsGo.privateKeyOf_pub,
      ``Perennial.ShrincsGo.wpParsePublicKey_serialize,
      ``Perennial.ShrincsGo.wpParsePrivateKey_serialize,
      ``Perennial.ShrincsGo.wpPrivateKeySerialize_of,
      ``Perennial.ShrincsGo.wpPublicKeySerialize_bytes,
      ``Perennial.ShrincsGo.W64_toNat,
      ``Perennial.ShrincsGo.W8_sub,
      ``Perennial.ShrincsGo.W8_sub_u64,
      ``Perennial.ShrincsGo.eq_W64_u8,
      ``Perennial.ShrincsGo.leafSelect_go,
      ``Perennial.ShrincsGo.shrincsSfLeafSelect_lt,
      ``Perennial.ShrincsGo.wpMaxStateCounter,
      ``Perennial.ShrincsGo.wpMaxStateCounterPtr,
      ``Perennial.ShrincsGo.wpLeafAt,
      ``Perennial.ShrincsGo.wpLeafSelect,
      ``Perennial.ShrincsGo.wpLeafSelectPtr,
      ``Perennial.ShrincsGo.wpLeafSignatureSize,
      ``Perennial.ShrincsGo.wpLeafSignatureSizePtr,
      ``Perennial.ShrincsGo.wpNewBalancedCache,
      ``Perennial.ShrincsGo.wpNewNodeCache,
      ``Perennial.ShrincsGo.ownCache_split,
      ``Perennial.ShrincsGo.wpNodeCacheAuthPathWithLock,
      ``Perennial.ShrincsGo.wpNodeCacheAuthPath,
      ``Perennial.ShrincsGo.shareNodeCache,
      ``Perennial.ShrincsGo.wpNodeCacheAuthPathShared,
      ``Perennial.ShrincsGo.nodeRowLookup,
      ``Perennial.ShrincsGo.set_of_lookup,
      ``Perennial.ShrincsGo.wpAcquireFresh,
      ``Perennial.ShrincsGo.wpReleaseFresh,
      ``Perennial.ShrincsGo.wpOnce,
      ``Perennial.ShrincsGo.wpParLeaves,
      ``Perennial.ShrincsGo.fill_set,
      ``Perennial.ShrincsGo.fill_getElem,
      ``Perennial.ShrincsGo.wpPrfMsgSL,
      ``Perennial.ShrincsGo.wpPrfMsgSF,
      ``Perennial.ShrincsGo.SemanticsModel.treeCode_extend,
      ``Perennial.ShrincsGo.SemanticsModel.keyCode_extend,
      ``Perennial.ShrincsGo.SemanticsModel.generateCode_extend,
      ``Perennial.ShrincsGo.SemanticsModel.cacheCode_extend,
      ``Perennial.ShrincsGo.SemanticsModel.syncCode_extend,
      ``Perennial.ShrincsGo.SemanticsModel.cloneCode_extend,
      ``Perennial.ShrincsGo.w8_zero_ne_one,
      ``Perennial.ShrincsGo.leafSelect_inRange,
      ``Perennial.ShrincsGo.shrincsSign_eq,
      ``Perennial.ShrincsGo.shrincsVerify_goSign,
      ``Perennial.ShrincsGo.wpWithStateCounter,
      ``Perennial.ShrincsGo.wpWithAuxRand,
      ``Perennial.ShrincsGo.wpSignCore,
      ``Perennial.ShrincsGo.wpSign,
      ``Perennial.ShrincsGo.wpSign_of,
      ``Perennial.ShrincsGo.wpSignCachedSplit,
      ``Perennial.ShrincsGo.wpSignCachedCold,
      ``Perennial.ShrincsGo.wpSignCached,
      ``Perennial.ShrincsGo.wpSignCached_parsed,
      ``Perennial.ShrincsGo.shareCachedKey,
      ``Perennial.ShrincsGo.wpSignCachedShared,
      ``Perennial.ShrincsGo.toBytesBE_add,
      ``Perennial.ShrincsGo.drop_toBytesBE_8,
      ``Perennial.ShrincsGo.wpSignStatefulWithPath,
      ``Perennial.ShrincsGo.wpSignStateful,
      ``Perennial.ShrincsGo.wpSignStateful_res,
      ``Perennial.ShrincsGo.wpSignStatefulCached,
      ``Perennial.ShrincsGo.wpSignStatefulCached_res,
      ``Perennial.ShrincsGo.wpSignStatelessSplit,
      ``Perennial.ShrincsGo.wpSignStateless,
      ``Perennial.ShrincsGo.wpSign_parsed,
      ``Perennial.ShrincsGo.wpGenerateSignVerify,
      ``Perennial.ShrincsGo.signingRep_same,
      ``Perennial.ShrincsGo.signingRep_fields,
      ``Perennial.ShrincsGo.signingRep_share,
      ``Perennial.ShrincsGo.wpSlRoot,
      ``Perennial.ShrincsGo.wpSphxSign,
      ``Perennial.ShrincsGo.array_cast,
      ``Perennial.ShrincsGo.ofU8_toBytesBE_length,
      ``Perennial.ShrincsGo.syncPkgInit,
      ``Perennial.ShrincsGo.wpTopLayerLeavesSplit,
      ``Perennial.ShrincsGo.wpTopLayerLeaves,
      ``Perennial.ShrincsGo.shareTopLayer,
      ``Perennial.ShrincsGo.wpTopLayerShared,
      ``Perennial.ShrincsGo.wpCacheable,
      ``Perennial.ShrincsGo.wpCacheablePtr,
      ``Perennial.ShrincsGo.prescribed_ne_join,
      ``Perennial.ShrincsGo.shift_sub_one,
      ``Perennial.ShrincsGo.wpUnbalanced,
      ``Perennial.ShrincsGo.wpBalanced,
      ``Perennial.ShrincsGo.tree_fields,
      ``Perennial.ShrincsGo.wpChildren,
      ``Perennial.ShrincsGo.wpStructureTree,
      ``Perennial.ShrincsGo.wpTreeStructure,
      ``Perennial.ShrincsGo.wpTreeStructurePtr,
      ``Perennial.ShrincsGo.shl1_u64,
      ``Perennial.ShrincsGo.shl1_add1_u64,
      ``Perennial.ShrincsGo.depth_eq_u8,
      ``Perennial.ShrincsGo.wpFxmssNodeLeaf,
      ``Perennial.ShrincsGo.sibling_bound,
      ``Perennial.ShrincsGo.shr_xor1_u32,
      ``Perennial.ShrincsGo.wpForsTreeSign,
      ``Perennial.ShrincsGo.wpUnbalancedRows,
      ``Perennial.ShrincsGo.wpUnbalancedNodes,
      ``Perennial.ShrincsGo.wpWaitGroupGo,
      ``Perennial.ShrincsGo.workerPrefix,
      ``Perennial.ShrincsGo.ownChunks,
      ``Perennial.ShrincsGo.ownChunkRows,
      ``Perennial.ShrincsGo.WorkerPool.start,
      ``Perennial.ShrincsGo.splitWorkers,
      ``Perennial.ShrincsGo.workerSlots,
      ``Perennial.ShrincsGo.wpWotsChains,
      ``Perennial.ShrincsGo.wotsStructure_eq,
      ``Perennial.ShrincsGo.wpWotsCSecretAddr,
      ``Perennial.ShrincsGo.wpWotsTWPubKey,
      ``Perennial.ShrincsGo.wpWotsCPubKey,
      ``Perennial.ShrincsGo.wpChainSecrets,
      ``Perennial.ShrincsGo.findSome_range_eq,
      ``Perennial.ShrincsGo.findSome_range_none,
      ``Perennial.ShrincsGo.digits_eq,
      ``Perennial.ShrincsGo.grindStep_eq,
      ``Perennial.ShrincsGo.wotsCGrind_found,
      ``Perennial.ShrincsGo.wotsCGrind_notFound,
      ``Perennial.ShrincsGo.wpAppendNode,
      ``Perennial.ShrincsGo.wpWotsTWSign,
      ``Perennial.ShrincsGo.wpWotsTWSignAt,
      ``Perennial.ShrincsGo.wpWotsCGrind,
      ``Perennial.ShrincsGo.wpWotsCGrind_ok,
      ``Perennial.ShrincsGo.wpWotsCGrind_error,
      ``Perennial.ShrincsGo.wpWotsCSign] do
    let axioms ← liftCoreM (collectAxioms name)
    -- `bv_decide` records each natively checked LRAT certificate as an axiom
    -- named `<decl>._native.bv_decide.ax_*`; match those three components exactly.
    let isBvDecideCertificate : Name → Bool
      | .str (.str (.str _ "_native") "bv_decide") s => s.startsWith "ax_"
      | _ => false
    let extra := axioms.filter fun ax => !allowed.contains ax && !isBvDecideCertificate ax
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
