# Block validation in the binaries

[Current handoff](next.md) · [Code tour](code-tour.md) · [ISA models](../wiki/isa-models.md)

The goal is a theorem for each of the four pinned binaries: the code that
validates a block accepts it exactly if the rule in
[`BtcLean/Consensus`](../BtcLean/Consensus/README.md) does. The scripts of the
inputs are done. This page lists the rest of the code, the rule that each
function has to match, the order of the work and the way to prove one function.

## Status

Sizes are in bytes of machine code, RV64 first and x86-64 second.

| Function | Binary | Theorem |
| --- | --- | --- |
| `GetBlockSubsidy` | Core RV64 | [`leads_blockSubsidy`](../BtcLean/Impl/ISA/RV64/Chain/BlockSubsidy.lean) |
| `base_uint::CompareTo` | Core RV64 | [`leads_uintCompare`](../BtcLean/Impl/ISA/RV64/Chain/UintCompare.lean) |
| `UintToArith256` | Core RV64 | [`leads_uintToArith`](../BtcLean/Impl/ISA/RV64/Chain/UintToArith.lean) |
| `base_uint::EqualTo` | Core RV64 | [`leads_uintEqual`](../BtcLean/Impl/ISA/RV64/Chain/UintEqual.lean) |
| `base_uint::operator<<=` | Core RV64 | [`leads_uintShl`](../BtcLean/Impl/ISA/RV64/Chain/UintShl.lean) |
| `base_uint::operator>>=` | Core RV64 | [`leads_uintShr`](../BtcLean/Impl/ISA/RV64/Chain/UintShr.lean) |
| `base_uint::operator*=` (word) | Core RV64 | [`leads_uintMulWord`](../BtcLean/Impl/ISA/RV64/Chain/UintMulWord.lean) |
| `base_uint::bits` | Core RV64 | [`leads_uintBits`](../BtcLean/Impl/ISA/RV64/Chain/UintBits.lean) |
| `base_uint::operator/=` | Core RV64 | [`leads_uintDiv`](../BtcLean/Impl/ISA/RV64/Chain/UintDiv.lean) |
| `arith_uint256::SetCompact` | Core RV64 | [`leads_setCompact`](../BtcLean/Impl/ISA/RV64/Chain/SetCompact.lean) |
| `arith_uint256::GetCompact` | Core RV64 | [`leads_getCompact`](../BtcLean/Impl/ISA/RV64/Chain/GetCompact.lean) |
| `CheckProofOfWork` | Core RV64 | [`leads_checkProofOfWork`](../BtcLean/Impl/ISA/RV64/Chain/CheckProofOfWork.lean) |
| `CBlockIndex::GetAncestor` | Core RV64 | [`leads_getAncestor`](../BtcLean/Impl/ISA/RV64/Chain/GetAncestor.lean) |
| `CBlockIndex::GetMedianTimePast` | Core RV64 | [`leads_medianTimePast`](../BtcLean/Impl/ISA/RV64/Chain/MedianTimePast.lean) |
| `CalculateSequenceLocks` | Core RV64 | [`leads_calculateSequenceLocks`](../BtcLean/Impl/ISA/RV64/Chain/CalculateSequenceLocks.lean) |
| `SequenceLocks` | Core RV64 | [`leads_sequenceLocks`](../BtcLean/Impl/ISA/RV64/Chain/SequenceLocks.lean) |
| `IsBIP30Repeat` | Core RV64 | [`leads_isBip30Repeat`](../BtcLean/Impl/ISA/RV64/Chain/RepeatBlock.lean) |
| `GetBlockScriptFlags` | Core RV64 | [`leads_blockScriptFlags`](../BtcLean/Impl/ISA/RV64/Chain/ScriptFlags.lean) |
| `CScript::IsPayToScriptHash` | Core RV64 | [`leads_isPayToScriptHash`](../BtcLean/Impl/ISA/RV64/Chain/PayToScriptHash.lean) |
| `GetScriptOp` with a data vector | Core RV64 | [`leads_readToken`](../BtcLean/Impl/ISA/RV64/Chain/ReadToken.lean) |
| `CScript::GetSigOpCount(const CScript&)` | Core RV64 | [`leads_redeemSigOpCount`](../BtcLean/Impl/ISA/RV64/Chain/RedeemSigOps.lean) |
| `CScript::IsPushOnly` | Core RV64 | [`leads_isPushOnly`](../BtcLean/Impl/ISA/RV64/Chain/PushOnly.lean) |
| `CScript::IsWitnessProgram` | Core RV64 | [`leads_isWitnessProgram`](../BtcLean/Impl/ISA/RV64/Chain/WitnessProgram.lean) |
| `WitnessSigOps` | Core RV64 | [`leads_witnessSigOps`](../BtcLean/Impl/ISA/RV64/Chain/WitnessSigOps.lean) |
| `CountWitnessSigOps` | Core RV64 | [`leads_countWitnessSigOps`](../BtcLean/Impl/ISA/RV64/Chain/InputSigOps.lean) |
| `GetP2SHSigOpCount`, given the coin lookup | Core RV64 | [`leads_getP2SHSigOpCount`](../BtcLean/Impl/ISA/RV64/Chain/SigOpCost/Hash.lean) |
| `GetTransactionSigOpCost`, given the coin lookup | Core RV64 | [`leads_getTransactionSigOpCost`](../BtcLean/Impl/ISA/RV64/Chain/SigOpCost.lean) |
| `CCoinsViewCache::AccessCoin`, given `FetchCoin` | Core RV64 | [`accessesCoins`](../BtcLean/Impl/ISA/RV64/Chain/Coins/AccessProof.lean) |
| `CCoinsViewCache::HaveInputs`, given `FetchCoin` | Core RV64 | [`leads_haveInputs`](../BtcLean/Impl/ISA/RV64/Chain/Coins/HaveInputs.lean) |
| `Consensus::CheckTxInputs` up to the reason of a rejection, given `FetchCoin` | Core RV64 | [`leads_checkTxInputs`](../BtcLean/Impl/ISA/RV64/Chain/CheckInputs.lean) |
| `AddCoins`, given `AddCoin` | Core RV64 | [`leads_addCoins`](../BtcLean/Impl/ISA/RV64/Chain/Coins/AddCoins.lean) |
| `UpdateCoins`, given `SpendCoin` and `AddCoin` | Core RV64 | [`leads_updateCoins`](../BtcLean/Impl/ISA/RV64/Chain/Coins/UpdateCoins.lean) |
| `SipHashUint256Extra` | Core RV64 | [`leads_outPointHash`](../BtcLean/Impl/ISA/RV64/Chain/Coins/OutPointHash.lean) |
| `_M_find_before_node` of the coin cache | Core RV64 | [`leads_findNode`](../BtcLean/Impl/ISA/RV64/Chain/Coins/Table/FindNode.lean) |
| `_M_allocate_node` of the coin cache | Core RV64 | [`leads_allocateNode`](../BtcLean/Impl/ISA/RV64/Chain/Coins/Table/AllocateNode.lean) |
| `_M_allocate_buckets` of the coin cache | Core RV64 | [`leads_allocateBuckets`](../BtcLean/Impl/ISA/RV64/Chain/Coins/Table/AllocateBuckets.lean) |
| `_M_rehash` of the coin cache | Core RV64 | [`leads_rehashNodes`](../BtcLean/Impl/ISA/RV64/Chain/Coins/Table/RehashNodes.lean) |
| `_M_insert_unique_node` of the coin cache | Core RV64 | [`leads_insertNode`](../BtcLean/Impl/ISA/RV64/Chain/Coins/Table/InsertNode.lean) |
| `_M_erase` of the coin cache | Core RV64 | [`leads_removeNode`](../BtcLean/Impl/ISA/RV64/Chain/Coins/Table/RemoveNode.lean) |
| `erase` of the coin cache | Core RV64 | [`leads_eraseNode`](../BtcLean/Impl/ISA/RV64/Chain/Coins/Table/EraseNode.lean) |
| `CCoinsViewCache::FetchCoin`, given `GetCoin` of the view below | Core RV64 | [`leads_fetchCoin`](../BtcLean/Impl/ISA/RV64/Chain/Coins/Table/FetchCoin.lean) |
| `CCoinsViewCache::SpendCoin` of the concrete cache | Core RV64 | [`leads_spendCoin`](../BtcLean/Impl/ISA/RV64/Chain/Coins/Table/SpendCoin.lean) |
| `CCoinsViewCache::AddCoin` of the concrete cache | Core RV64 | [`leads_storeCoin`](../BtcLean/Impl/ISA/RV64/Chain/Coins/Table/AddCoin.lean) |
| `CCoinsViewCache::GetCoin`, for a cache on top of any view with a correct `GetCoin` | Core RV64 | [`cache_gets`](../BtcLean/Impl/ISA/RV64/Chain/Coins/Table/GetCoin.lean) |
| `CCoinsViewCache::HaveCoin` | Core RV64 | [`leads_haveCoin`](../BtcLean/Impl/ISA/RV64/Chain/Coins/HaveCoin.lean) |
| The loop over the transactions in `ConnectBlock`, given `CheckInputScripts` | Core RV64 | [`runLoop`](../BtcLean/Impl/ISA/RV64/Chain/Connect/RunLoop.lean) |
| `CalculateNextWorkRequired` | Core RV64 | [`leads_calculateNextWork`](../BtcLean/Impl/ISA/RV64/Chain/CalculateNextWork.lean) |
| `GetNextWorkRequired` | Core RV64 | [`leads_getNextWork`](../BtcLean/Impl/ISA/RV64/Chain/GetNextWork.lean) |
| `GetBlockProof` | Core RV64 | [`leads_getBlockProof`](../BtcLean/Impl/ISA/RV64/Chain/GetBlockProof.lean) |
| `CBlockIndexWorkComparator` | Core RV64 | [`leads_workCompare`](../BtcLean/Impl/ISA/RV64/Chain/WorkCompare.lean) |
| `CBlockIndex::BuildSkip` | Core RV64 | [`leads_buildSkip`](../BtcLean/Impl/ISA/RV64/Chain/BuildSkip.lean) |
| `CBlockHeader::GetHash` | Core RV64 | [`leads_blockHash`](../BtcLean/Impl/ISA/RV64/Chain/BlockHash.lean) |
| `CheckBlockHeader` | Core RV64 | [`leads_checkBlockHeader`](../BtcLean/Impl/ISA/RV64/Chain/CheckBlockHeader.lean) |
| `std::sort` for block times | Core RV64 | [`leads_sortBlockTimes`](../BtcLean/Impl/ISA/RV64/Chain/SortBlockTimes.lean) |
| `ContextualCheckBlockHeader` | Core RV64 | [`leads_contextualCheckBlockHeader`](../BtcLean/Impl/ISA/RV64/Chain/ContextualCheckBlockHeader.lean) |
| `find` in the table of all headers | Core RV64 | [`leads_headerFind`](../BtcLean/Impl/ISA/RV64/Chain/HeaderFind.lean) |
| `_M_rehash` of this table | Core RV64 | [`leads_headerRehash`](../BtcLean/Impl/ISA/RV64/Chain/HeaderRehash.lean) |
| `_M_insert_unique_node` of this table | Core RV64 | [`leads_headerInsert`](../BtcLean/Impl/ISA/RV64/Chain/HeaderInsert.lean) |
| `_M_get_insert_unique_pos` of `std::set<CBlockIndex*>` | Core RV64 | [`leads_entryPlace`](../BtcLean/Impl/ISA/RV64/Chain/EntryPlace.lean) |
| `_M_insert_unique` of this set | Core RV64 | [`leads_entryInsert`](../BtcLean/Impl/ISA/RV64/Chain/EntryInsert.lean) |
| `std::_Rb_tree_increment` | Core RV64 | [`leads_treeNext`](../BtcLean/Impl/ISA/RV64/Chain/TreeNext.lean) |
| `BlockManager::AddToBlockIndex` | Core RV64 | [`leads_addToBlockIndex`](../BtcLean/Impl/ISA/RV64/Chain/AddToBlockIndex.lean) |
| `ChainstateManager::AcceptBlockHeader`, given the log | Core RV64 | [`leads_acceptBlockHeader`](../BtcLean/Impl/ISA/RV64/Chain/AcceptBlockHeader.lean) |
| `std::_Rb_tree_decrement` | Core RV64 | [`leads_treeBack`](../BtcLean/Impl/ISA/RV64/Chain/TreeBack.lean) |
| `_M_get_insert_unique_pos` of the set of candidate tips | Core RV64 | [`leads_tipPlace`](../BtcLean/Impl/ISA/RV64/Chain/Tips/TipPlace.lean) |
| `insert` of this set | Core RV64 | [`leads_tipInsert`](../BtcLean/Impl/ISA/RV64/Chain/Tips/TipInsert.lean) |
| `erase` of this set | Core RV64 | [`leads_tipErase`](../BtcLean/Impl/ISA/RV64/Chain/Tips/TipErase.lean) |
| `Chainstate::FindMostWorkChain`, for a node with all candidate blocks | Core RV64 | [`leads_findMostWork`](../BtcLean/Impl/ISA/RV64/Chain/MostWork/FindMostWork.lean) |
| `CChain::FindFork`, for a chain with a block | Core RV64 | [`leads_findFork`](../BtcLean/Impl/ISA/RV64/Chain/Active/FindFork.lean) |
| `_M_default_append` of `vector<CBlockIndex*>` | Core RV64 | [`leads_chainGrow`](../BtcLean/Impl/ISA/RV64/Chain/Active/ChainGrow.lean) |
| `CChain::SetTip` | Core RV64 | [`leads_setTip`](../BtcLean/Impl/ISA/RV64/Chain/Active/SetTip.lean) |
| `Chainstate::PruneBlockIndexCandidates` | Core RV64 | [`leads_pruneTips`](../BtcLean/Impl/ISA/RV64/Chain/Active/PruneTips.lean) |
| `ChainstateManager::ActiveChainstate`, given the lock functions | Core RV64 | [`leads_activeState`](../BtcLean/Impl/ISA/RV64/Chain/Active/ActiveState.lean) |
| `Chainstate::TryAddBlockIndexCandidate`, for the active chain state | Core RV64 | [`leads_tryAddTip`](../BtcLean/Impl/ISA/RV64/Chain/Active/TryAddTip.lean) |
| `Chainstate::ActivateBestChainStep`, given the functions that it calls | Core RV64 | [`leads_activateStep`](../BtcLean/Impl/ISA/RV64/Chain/Step/ActivateStep.lean) |
| `Chainstate::DisconnectTip`, given the functions that it calls | Core RV64 | [`leads_disconnectTip`](../BtcLean/Impl/ISA/RV64/Chain/Tip/Disconnect.lean) |
| `Chainstate::ConnectTip`, given the functions that it calls | Core RV64 | [`leads_connectTip`](../BtcLean/Impl/ISA/RV64/Chain/Tip/ConnectTip.lean) |
| `CTransaction::GetValueOut` | Core RV64 | [`leads_valueOut`](../BtcLean/Impl/ISA/RV64/Chain/ValueOut.lean) |
| `DataStream::read` | Core RV64 | [`leads_streamRead`](../BtcLean/Impl/ISA/RV64/Parse/StreamRead.lean) |
| `ReadCompactSize` | Core RV64 | [`leads_readCompact`](../BtcLean/Impl/ISA/RV64/Parse/ReadCompact.lean) |
| `prevector::Unserialize` | Core RV64 | [`leads_readScript`](../BtcLean/Impl/ISA/RV64/Parse/ReadScript.lean) |
| `Unserialize` of `vector<CTxIn>` | Core RV64 | [`leads_readInputs`](../BtcLean/Impl/ISA/RV64/Parse/ReadInputs.lean) |
| `Unserialize` of `vector<CTxOut>` | Core RV64 | [`leads_readOutputs`](../BtcLean/Impl/ISA/RV64/Parse/ReadOutputs.lean) |
| `CTransaction::HasWitness` | Core RV64 | [`leads_hasWitness`](../BtcLean/Impl/ISA/RV64/Parse/HasWitness.lean) |
| `CTransaction::ComputeHash` | Core RV64 | [`leads_computeTxid`](../BtcLean/Impl/ISA/RV64/Parse/ComputeTxid.lean) |
| `CTransaction::ComputeWitnessHash` | Core RV64 | [`leads_computeWtxid`](../BtcLean/Impl/ISA/RV64/Parse/ComputeWtxid.lean) |
| `CTransaction::CTransaction` | Core RV64 | [`leads_takeTx`](../BtcLean/Impl/ISA/RV64/Parse/TakeWhole.lean) |
| `UnserializeTransaction` | Core RV64 | [`leads_readTx`](../BtcLean/Impl/ISA/RV64/Parse/ReadTx.lean) |
| `Unserialize` of `vector<CTransactionRef>` | Core RV64 | [`leads_readTxs`](../BtcLean/Impl/ISA/RV64/Parse/ReadTxs.lean) |
| `CBlock::Unserialize` | Core RV64 | [`leads_readBlock`](../BtcLean/Impl/ISA/RV64/Parse/ReadBlock.lean) |
| `CScript::GetSigOpCount` | Core RV64 | [`leads_sigOpCount`](../BtcLean/Impl/ISA/RV64/Chain/SigOps.lean) |
| `GetLegacySigOpCount` | Core RV64 | [`leads_legacySigOpCount`](../BtcLean/Impl/ISA/RV64/Chain/LegacySigOps.lean) |
| `CTransaction::IsCoinBase` | Core RV64 | [`leads_isCoinBase`](../BtcLean/Impl/ISA/RV64/Chain/IsCoinBase.lean) |
| `IsFinalTx` | Core RV64 | [`leads_isFinalTx`](../BtcLean/Impl/ISA/RV64/Chain/IsFinalTx.lean) |
| `ComputeMerkleRoot` | Core RV64 | [`leads_merkleRoot`](../BtcLean/Impl/ISA/RV64/Chain/MerkleStore.lean) |
| `BlockMerkleRoot` | Core RV64 | [`leads_blockMerkleRoot`](../BtcLean/Impl/ISA/RV64/Chain/BlockLeaves.lean) |
| `BlockWitnessMerkleRoot` | Core RV64 | [`leads_witnessMerkleRoot`](../BtcLean/Impl/ISA/RV64/Chain/WitnessLeaves.lean) |
| `ValidationState::Invalid` | Core RV64 | [`leads_invalid`](../BtcLean/Impl/ISA/RV64/Chain/StateInvalid.lean) |
| `CheckMerkleRoot` | Core RV64 | [`leads_checkMerkleRoot`](../BtcLean/Impl/ISA/RV64/Chain/CheckMerkleRoot.lean) |
| `CheckTransaction` | Core RV64 | [`leads_checkTransaction`](../BtcLean/Impl/ISA/RV64/Chain/CheckTransaction.lean) |
| `CheckBlock` | Core RV64 | [`leads_checkBlock`](../BtcLean/Impl/ISA/RV64/Chain/CheckBlock.lean) |
| `CheckWitnessMalleation` | Core RV64 | [`leads_checkWitness`](../BtcLean/Impl/ISA/RV64/Chain/CheckWitness.lean) |
| `ContextualCheckBlock` | Core RV64 | [`leads_contextualCheckBlock`](../BtcLean/Impl/ISA/RV64/Chain/ContextualCheckBlock.lean) |
| `std::set<COutPoint>::insert` | Core RV64 | [`leads_setInsert`](../BtcLean/Impl/ISA/RV64/Chain/SetInsert.lean) |
| `_Rb_tree<COutPoint>::_M_erase` | Core RV64 | [`leads_setErase`](../BtcLean/Impl/ISA/RV64/Chain/SetErase.lean) |
| `HashToBig` | btcd RV64 | [`leads_hashToBig`](../BtcLean/Impl/ISA/RV64/Chain/BtcdHashToBig.lean) |
| `CompactToBig` | btcd RV64 | [`leads_compactToBig`](../BtcLean/Impl/ISA/RV64/Chain/BtcdCompactToBig.lean) |
| `checkProofOfWork` | btcd RV64 | [`leads_checkPow`](../BtcLean/Impl/ISA/RV64/Chain/BtcdCheckPow.lean) |
| `Time.After`, `Before`, `Equal`, `Add` | btcd RV64 | [`leads_timeAdd`](../BtcLean/Impl/ISA/RV64/Chain/BtcdTime.lean) |
| `CheckBlockHeaderSanity` | btcd RV64 | [`leads_headerSanity`](../BtcLean/Impl/ISA/RV64/Chain/BtcdHeaderSanity.lean) |
| `blockNode.RelativeAncestorCtx`, `Ancestor` | btcd RV64 | [`leads_nodeRelative`](../BtcLean/Impl/ISA/RV64/Chain/BtcdNode.lean) |
| `CalcPastMedianTime` | btcd RV64 | [`leads_medianTime`](../BtcLean/Impl/ISA/RV64/Chain/BtcdMedianTime.lean) |
| `assertNoTimeWarp` | btcd RV64 | [`leads_noTimeWarp`](../BtcLean/Impl/ISA/RV64/Chain/BtcdTimeWarp.lean) |
| `BigToCompact` | btcd RV64 | [`leads_bigToCompact`](../BtcLean/Impl/ISA/RV64/Chain/BtcdBigToCompact.lean) |
| `CalcWork` | btcd RV64 | [`leads_calcWork`](../BtcLean/Impl/ISA/RV64/Chain/BtcdCalcWork.lean) |
| `findPrevTestNetDifficulty` | btcd RV64 | [`leads_testNetDifficulty`](../BtcLean/Impl/ISA/RV64/Chain/BtcdTestNetDifficulty.lean) |
| `calcNextRequiredDifficulty` | btcd RV64 | [`leads_nextDifficulty`](../BtcLean/Impl/ISA/RV64/Chain/BtcdNextDifficulty.lean) |
| `VerifyCheckpoint`, `FindPreviousCheckpoint` without checkpoints | btcd RV64 | [`checkpoints_none`](../BtcLean/Impl/ISA/RV64/Chain/BtcdCheckpoints.lean) |
| `CheckBlockHeaderContext` | btcd RV64 | [`leads_headerContext`](../BtcLean/Impl/ISA/RV64/Chain/BtcdHeaderContext.lean) |
| `blockNode.buildAncestor` | btcd RV64 | [`leads_buildAncestor`](../BtcLean/Impl/ISA/RV64/Chain/BtcdBuildAncestor.lean) |
| `initBlockNode` | btcd RV64 | [`leads_initNode`](../BtcLean/Impl/ISA/RV64/Chain/BtcdInitNode.lean) |
| `chainView.Tip` | btcd RV64 | [`leads_viewTip`](../BtcLean/Impl/ISA/RV64/Chain/BtcdViewRead.lean) |
| `chainView.FindFork` | btcd RV64 | [`leads_viewFork`](../BtcLean/Impl/ISA/RV64/Chain/BtcdViewRead.lean) |
| `chainView.Contains` | btcd RV64 | [`leads_viewContains`](../BtcLean/Impl/ISA/RV64/Chain/BtcdViewRead.lean) |
| `chainView.SetTip` | btcd RV64 | [`leads_viewSetTip`](../BtcLean/Impl/ISA/RV64/Chain/BtcdViewFill.lean) |
| `blockIndex.LookupNode` | btcd RV64 | [`leads_indexLookup`](../BtcLean/Impl/ISA/RV64/Chain/BtcdIndexRead.lean) |
| `blockIndex.NodeStatus` | btcd RV64 | [`leads_indexStatus`](../BtcLean/Impl/ISA/RV64/Chain/BtcdIndexRead.lean) |
| `blockIndex.AddNode` | btcd RV64 | [`leads_indexAdd`](../BtcLean/Impl/ISA/RV64/Chain/BtcdIndexAdd.lean) |
| `blockIndex.flushToDB` | btcd RV64 | [`leads_indexFlush`](../BtcLean/Impl/ISA/RV64/Chain/BtcdIndexFlush.lean) |
| `blockIndex.SetStatusFlags` | btcd RV64 | [`leads_indexSetStatus`](../BtcLean/Impl/ISA/RV64/Chain/BtcdSetStatus.lean) |
| `BlockChain.getReorganizeNodes` | btcd RV64 | [`leads_reorganizeNodes`](../BtcLean/Impl/ISA/RV64/Chain/BtcdNodes.lean) |
| `BlockChain.maybeAcceptBlockHeader` | btcd RV64 | [`leads_acceptHeader`](../BtcLean/Impl/ISA/RV64/Chain/BtcdAcceptHeader.lean) |
| The header chain of btcd is a valid one with the most work | btcd RV64 | [`leads_headerChoice`](../BtcLean/Impl/ISA/RV64/Chain/BtcdHeaderChoice.lean) |
| `BlockChain.connectBestChain`, if the blocks of the chosen chain connect | btcd RV64 | [`leads_connectBest`](../BtcLean/Impl/ISA/RV64/Chain/BtcdConnectWhole.lean) |
| `BlockChain.maybeAcceptBlock`, if the blocks of the chosen chain connect | btcd RV64 | [`leads_blockAccept`](../BtcLean/Impl/ISA/RV64/Chain/BtcdBlockAccept.lean) |
| `BlockChain.ProcessBlock`, if no orphan waits for the block, not yet on the new pin | btcd RV64 | [`leads_processBlock`](../BtcLean/Impl/ISA/RV64/Chain/BtcdProcessBlock.lean) |
| `BlockChain.processOrphans`, not yet on the new pin | btcd RV64 | [`leads_orphans`](../BtcLean/Impl/ISA/RV64/Chain/BtcdOrphans.lean) |
| `MsgTx.SerializeSize` | btcd RV64 | [`leads_txSize`](../BtcLean/Impl/ISA/RV64/Chain/BtcdTxSize.lean) |
| `GetBlockWeight` | btcd RV64 | [`leads_blockWeight`](../BtcLean/Impl/ISA/RV64/Chain/BtcdBlockWeight.lean) |
| `CheckTransactionSanity` | btcd RV64 | [`leads_txSanity`](../BtcLean/Impl/ISA/RV64/Chain/BtcdTxSanity.lean) |
| `HashMerkleBranches` | btcd RV64 | [`leads_merkleBranches`](../BtcLean/Impl/ISA/RV64/Chain/BtcdMerkleBranches.lean) |
| `rollingMerkleTreeStore.add` | btcd RV64 | [`leads_merkleAdd`](../BtcLean/Impl/ISA/RV64/Chain/BtcdMerkleLoop.lean) |
| `Tx.Hash` | btcd RV64 | [`leads_txHash`](../BtcLean/Impl/ISA/RV64/Chain/BtcdTxHashCached.lean) |
| `Tx.WitnessHash` | btcd RV64 | [`leads_txWitnessHash`](../BtcLean/Impl/ISA/RV64/Chain/BtcdWitnessHashCached.lean) |
| `CalcMerkleRoot` | btcd RV64 | [`leads_calcMerkleRoot`](../BtcLean/Impl/ISA/RV64/Chain/BtcdRootCalc.lean) |
| `ScriptTokenizer.Next` | btcd RV64 | [`leads_tokenNext`](../BtcLean/Impl/ISA/RV64/Chain/BtcdTokenNext.lean) |
| `countSigOpsV0` | btcd RV64 | [`leads_countScript`](../BtcLean/Impl/ISA/RV64/Chain/BtcdCountScript.lean) |
| `CountSigOps` | btcd RV64 | [`leads_countTx`](../BtcLean/Impl/ISA/RV64/Chain/BtcdCountTx.lean) |
| `checkBlockSanity` with a complete `btcutil.Block` | btcd RV64 | [`leads_blockSanity`](../BtcLean/Impl/ISA/RV64/Chain/BtcdBlockSanity.lean) |
| The first call of `Block.Transactions`, which makes the `btcutil.Tx` list | btcd RV64 | [`leads_newTransactions`](../BtcLean/Impl/ISA/RV64/Chain/BtcdNewTransactions.lean) |
| `checkBlockSanity` with a new `btcutil.Block` without this list | btcd RV64 | [`leads_firstSanity`](../BtcLean/Impl/ISA/RV64/Chain/BtcdFirstSanity.lean) |
| `ExtractWitnessCommitment` | btcd RV64 | [`leads_extractWitness`](../BtcLean/Impl/ISA/RV64/Chain/BtcdExtractWitness.lean) |
| `ValidateWitnessCommitment` | btcd RV64 | [`leads_validateWitness`](../BtcLean/Impl/ISA/RV64/Chain/BtcdCheckWitness.lean) |
| `IsFinalizedTransaction` | btcd RV64 | [`leads_isFinalized`](../BtcLean/Impl/ISA/RV64/Chain/BtcdIsFinalized.lean) |
| `ScriptBuilder.AddInt64`, `AddData`, `NewScriptBuilder` | btcd RV64 | [`leads_addInt`](../BtcLean/Impl/ISA/RV64/Chain/BtcdAddInt.lean) |
| `compareScript` | btcd RV64 | [`leads_compareScript`](../BtcLean/Impl/ISA/RV64/Chain/BtcdCompareScript.lean) |
| `ExtractCoinbaseHeight` | btcd RV64 | [`leads_coinbaseHeight`](../BtcLean/Impl/ISA/RV64/Chain/BtcdCoinbaseHeight.lean) |
| `CheckSerializedHeight` | btcd RV64 | [`leads_serializedHeight`](../BtcLean/Impl/ISA/RV64/Chain/BtcdSerializedHeight.lean) |
| `checkBlockContext`, given `deploymentState` | btcd RV64 | [`leads_blockContext`](../BtcLean/Impl/ISA/RV64/Chain/BtcdBlockContext.lean) |
| `deploymentState`, `thresholdState`, `thresholdStateTransition` | btcd RV64 | [`leads_deploymentState`](../BtcLean/Impl/ISA/RV64/Chain/BtcdDeploymentState.lean) |
| `checkBlockContext` with the votes about CSV and SegWit | btcd RV64 | [`leads_contextVotes`](../BtcLean/Impl/ISA/RV64/Chain/BtcdBlockContextVotes.lean) |
| `checkBlockSanity` and `checkBlockContext` decide the structure of a block | btcd RV64 | [`blockPasses_iff`](../BtcLean/Impl/ISA/RV64/Chain/BlockPasses.lean) |
| `readBlockHeaderBuf` | btcd RV64 | [`leads_readHeader`](../BtcLean/Impl/ISA/RV64/Decode/ReadHeader.lean) |
| `ReadVarIntBuf` | btcd RV64 | [`leads_readVarInt`](../BtcLean/Impl/ISA/RV64/Decode/ReadVarInt.lean) |
| `readScriptBuf` | btcd RV64 | [`leads_readScript`](../BtcLean/Impl/ISA/RV64/Decode/ReadScript.lean) |
| `readTxInBuf` | btcd RV64 | [`leads_readTxIn`](../BtcLean/Impl/ISA/RV64/Decode/ReadTxIn.lean) |
| `readTxOutBuf` | btcd RV64 | [`leads_readTxOut`](../BtcLean/Impl/ISA/RV64/Decode/ReadTxOut.lean) |
| `scriptArena.alloc` | btcd RV64 | [`leads_alloc`](../BtcLean/Impl/ISA/RV64/Decode/ArenaAlloc.lean) |
| `scriptArena.rewindSlow` | btcd RV64 | [`leads_rewind`](../BtcLean/Impl/ISA/RV64/Decode/ArenaRewind.lean) |
| `scriptArena.release` | btcd RV64 | [`leads_release`](../BtcLean/Impl/ISA/RV64/Decode/ArenaRelease.lean) |
| `MsgTx.btcDecode` | btcd RV64 | [`leads_txDecode`](../BtcLean/Impl/ISA/RV64/Decode/TxDecode.lean) |
| `MsgBlock.BtcDecode` | btcd RV64 | [`leads_blockDecode`](../BtcLean/Impl/ISA/RV64/Decode/BlockDecode.lean) |
| `MsgBlock.BtcDecode` for a block that passes `CheckBlock` | btcd RV64 | [`leads_validBlock`](../BtcLean/Impl/ISA/RV64/Decode/ValidBlock.lean) |

Everything else below is open.

These library functions are contracts in the theorems above. Their code is not
proved here:

* the hash code `SHA256D64`,
* `memcpy`, `memmove`, `memset`, `memcmp`, `strlen` and `__clzdi2`
  ([`OutsideCalls.lean`](../BtcLean/Impl/ISA/RV64/Chain/OutsideCalls.lean)),
* `operator new` and `operator delete`,
* the red-black tree functions `_Rb_tree_decrement`, `_Rb_tree_insert_and_rebalance` and
  `_Rb_tree_rebalance_for_erase` of the C++ library
  ([`TreeLibrary.lean`](../BtcLean/Impl/ISA/RV64/Chain/TreeLibrary.lean)),
* the growth policy `_M_need_rehash` of its hash tables
  ([`GrowthLibrary.lean`](../BtcLean/Impl/ISA/RV64/Chain/HeaderTable/GrowthLibrary.lean)),
* the clock `NodeClock::now`
  ([`ClockLibrary.lean`](../BtcLean/Impl/ISA/RV64/Chain/ClockLibrary.lean)),
* `tfm::format`, which prints the version in the reason of a rejection
  ([`FormatLibrary.lean`](../BtcLean/Impl/ISA/RV64/Chain/FormatLibrary.lean)),
* `uint256::ToString` and `tfm::format` for two strings, which print the message
  for a bad transaction in a block
  ([`MessageLibrary.lean`](../BtcLean/Impl/ISA/RV64/Chain/MessageLibrary.lean)),
* the string stream that prints the message for a block over the weight limit
  ([`StreamLibrary.lean`](../BtcLean/Impl/ISA/RV64/Chain/StreamLibrary.lean)),
* the log of `AcceptBlockHeader`, with `IsInitialBlockDownload`, which only chooses the
  level of a message
  ([`LogLibrary.lean`](../BtcLean/Impl/ISA/RV64/Chain/AcceptHeader/LogLibrary.lean)).

`leads_acceptBlockHeader` describes the tree of all headers with
[`HeaderIndexAt`](../BtcLean/Impl/ISA/RV64/Chain/HeaderIndexAt.lean): the hash table, one
entry for each header, the best entry and two sets of entries. The function returns true
for a known header without a failed block, or for a new header that passes all checks.
[`HeaderOutcome.rule`](../BtcLean/Impl/ISA/RV64/Chain/AcceptBlockHeader.lean) turns the
second case into `headerRule` on top of the branch of the previous header, and the index has
the header afterwards. For every rejection
[`Refusal`](../BtcLean/Impl/ISA/RV64/Chain/AcceptHeader/Refusal.lean) has the code and the
reason. The program never writes the fields of a new entry again, so the index holds after
the call for the rights without these bytes.

`leads_findMostWork` describes the set of candidate tips, the set of changed entries, the
active chain and the entries with
[`SelectionAt`](../BtcLean/Impl/ISA/RV64/Chain/MostWork/SelectionAt.lean). The result is
[`Chosen`](../BtcLean/Impl/ISA/RV64/Chain/MostWork/Choice.lean): the entry that
`PreferredWithTieBreak` picks among the candidates that the node can follow, or null if there
is none. A node can follow a candidate if it has stored all blocks from the active chain up to
it and none of them has the flag of a failed block. The program removes only other candidates,
and it marks only entries of this kind
([`Narrowed`](../BtcLean/Impl/ISA/RV64/Chain/MostWork/Narrowed.lean)). The theorem assumes
that the node has stored the blocks of all candidates, so it does not cover the path for a
missing block, which only a node with pruned blocks takes.

The next functions move the active chain to the chosen entry. `leads_setTip` replaces the active
chain by the path to a new entry, for every fork between the two. `leads_tryAddTip` adds an entry
to the candidates exactly if it does not come before the tip, and `leads_pruneTips` removes exactly
the candidates that come before the tip. The lock functions of the thread library are a contract
for a thread that already holds `cs_main`
([`mutexLibrary`](../BtcLean/Impl/ISA/RV64/Chain/Active/MutexLibrary.lean)).

`leads_disconnectTip` and `leads_connectTip` move the tip by one block. Both take the functions
that they call as contracts, among them the check of the block, the coin view, the log and the
write of the state to disk. `leads_connectTip` covers both outcomes of the check. A block that
passes becomes the new tip and the function returns true. For a block that fails, the function
marks its entry as failed, removes it from the candidates and returns false. The contracts
assume that the writes to disk succeed. This includes the undo data that `ConnectBlock` writes,
so the theorem does not cover the third outcome of that function, which is a failed write.

A theorem with contracts says nothing if the contracts, the code and the memory of
the caller cannot hold together. For Core on RV64,
[`CoreModel`](../BtcLean/Impl/ISA/RV64/Chain/CoreModel) rules this out:

* [`coreLibrary`](../BtcLean/Impl/ISA/RV64/Chain/CoreModel/Library.lean) is one library
  that meets all these contracts, and every admitted call has a reply,
* [`first`](../BtcLean/Impl/ISA/RV64/Chain/CoreModel/Images.lean) is one memory with
  all pinned functions and constants, and with further ranges for the arguments,
* [`exists_checkBlock`](../BtcLean/Impl/ISA/RV64/Chain/CoreModel/RunsCheckBlock.lean)
  shows that all assumptions of `leads_checkBlock` hold at once for every block of at
  most 4,000,000 bytes, and `runs_checkBlock` is the theorem without assumptions
  about contracts,
* [`runs_checkWitness`](../BtcLean/Impl/ISA/RV64/Chain/CoreModel/RunsCheckWitness.lean) and
  [`runs_contextualCheckBlock`](../BtcLean/Impl/ISA/RV64/Chain/CoreModel/RunsContextualCheckBlock.lean)
  do the same for `leads_checkWitness` and `leads_contextualCheckBlock`. The chain below the
  block has up to 8,000,000 headers, and its first transaction has an input, as `CheckBlock`
  demands.

* [`runs_acceptBlockHeader`](../BtcLean/Impl/ISA/RV64/Chain/CoreModel/RunsAcceptBlockHeader.lean)
  does the same for `leads_acceptBlockHeader`. The node knows the first block of its network
  alone. For every header the function returns true exactly if the header is this block, or if
  it satisfies `headerRule` on top of it and `futureTimeRule`. `runs_mainnet` is the case of
  the main network.

A new function needs such a corollary too. Add its arguments as ranges behind the
binary, as [`BlockMemory.lean`](../BtcLean/Impl/ISA/RV64/Chain/CoreModel/BlockMemory.lean)
does.

The contracts for x86-64 have the same names and are in
[`X86/Chain`](../BtcLean/Impl/ISA/X86/Chain/ClockLibrary.lean). Their model is
[`X86/Chain/CoreModel`](../BtcLean/Impl/ISA/X86/Chain/CoreModel). It has its own
[library](../BtcLean/Impl/ISA/X86/Chain/CoreModel/Library.lean) and its own
[memory](../BtcLean/Impl/ISA/X86/Chain/CoreModel/Images.lean) with the pinned functions and
constants of this binary, and it takes the allocator, the blocks and the chains from the model
for RV64. [`runs_checkBlock`](../BtcLean/Impl/ISA/X86/Chain/CoreModel/RunsCheckBlock.lean),
[`runs_checkWitness`](../BtcLean/Impl/ISA/X86/Chain/CoreModel/RunsCheckWitness.lean) and
[`runs_contextualCheckBlock`](../BtcLean/Impl/ISA/X86/Chain/CoreModel/RunsContextualCheckBlock.lean)
state the same as on RV64.

### Proved on x86-64

| Function | Binary | Theorem |
| --- | --- | --- |
| `GetBlockSubsidy` | Core x86-64 | [`leads_blockSubsidy`](../BtcLean/Impl/ISA/X86/Chain/BlockSubsidy.lean) |
| `base_uint::CompareTo` | Core x86-64 | [`leads_uintCompare`](../BtcLean/Impl/ISA/X86/Chain/UintCompare.lean) |
| `UintToArith256` | Core x86-64 | [`leads_uintToArith`](../BtcLean/Impl/ISA/X86/Chain/UintToArith.lean) |
| `base_uint::EqualTo` | Core x86-64 | [`leads_uintEqual`](../BtcLean/Impl/ISA/X86/Chain/UintEqual.lean) |
| `base_uint::operator<<=` | Core x86-64 | [`leads_uintShl`](../BtcLean/Impl/ISA/X86/Chain/UintShl.lean) |
| `base_uint::operator>>=` | Core x86-64 | [`leads_uintShr`](../BtcLean/Impl/ISA/X86/Chain/UintShr.lean) |
| `base_uint::operator*=` (word) | Core x86-64 | [`leads_uintMulWord`](../BtcLean/Impl/ISA/X86/Chain/UintMulWord.lean) |
| `base_uint::bits` | Core x86-64 | [`leads_uintBits`](../BtcLean/Impl/ISA/X86/Chain/UintBits.lean) |
| `base_uint::operator/=` | Core x86-64 | [`leads_uintDiv`](../BtcLean/Impl/ISA/X86/Chain/UintDiv.lean) |
| `arith_uint256::SetCompact` | Core x86-64 | [`leads_setCompact`](../BtcLean/Impl/ISA/X86/Chain/SetCompact.lean) |
| `arith_uint256::GetCompact` | Core x86-64 | [`leads_getCompact`](../BtcLean/Impl/ISA/X86/Chain/GetCompact.lean) |
| `CheckProofOfWork` | Core x86-64 | [`leads_checkProofOfWork`](../BtcLean/Impl/ISA/X86/Chain/CheckProofOfWork.lean) |
| `CBlockIndex::GetAncestor` | Core x86-64 | [`leads_getAncestor`](../BtcLean/Impl/ISA/X86/Chain/GetAncestor.lean) |
| `CBlockIndex::GetAncestor` for an entry that may change | Core x86-64 | [`leads_entryAncestor`](../BtcLean/Impl/ISA/X86/Chain/EntryAncestor.lean) |
| `CBlockIndex::GetMedianTimePast` | Core x86-64 | [`leads_medianTimePast`](../BtcLean/Impl/ISA/X86/Chain/MedianTimePast.lean) |
| `CalculateNextWorkRequired` | Core x86-64 | [`leads_calculateNextWork`](../BtcLean/Impl/ISA/X86/Chain/CalculateNextWork.lean) |
| `GetNextWorkRequired` | Core x86-64 | [`leads_getNextWork`](../BtcLean/Impl/ISA/X86/Chain/GetNextWork.lean) |
| `GetBlockProof` | Core x86-64 | [`leads_getBlockProof`](../BtcLean/Impl/ISA/X86/Chain/GetBlockProof.lean) |
| `CBlockIndexWorkComparator` | Core x86-64 | [`leads_workCompare`](../BtcLean/Impl/ISA/X86/Chain/WorkCompare.lean) |
| `CBlockIndex::BuildSkip` | Core x86-64 | [`leads_buildSkip`](../BtcLean/Impl/ISA/X86/Chain/BuildSkip.lean) |
| `CBlockHeader::GetHash` | Core x86-64 | [`leads_blockHash`](../BtcLean/Impl/ISA/X86/Chain/BlockHash.lean) |
| `CheckBlockHeader` | Core x86-64 | [`leads_checkBlockHeader`](../BtcLean/Impl/ISA/X86/Chain/CheckBlockHeader.lean) |
| `std::sort` for block times | Core x86-64 | [`leads_sortBlockTimes`](../BtcLean/Impl/ISA/X86/Chain/SortBlockTimes.lean) |
| `ContextualCheckBlockHeader` | Core x86-64 | [`leads_contextualCheckBlockHeader`](../BtcLean/Impl/ISA/X86/Chain/ContextualCheckBlockHeader.lean) |
| `find` in the table of all headers | Core x86-64 | [`leads_headerFind`](../BtcLean/Impl/ISA/X86/Chain/HeaderFind.lean) |
| `_M_rehash` of this table | Core x86-64 | [`leads_headerRehash`](../BtcLean/Impl/ISA/X86/Chain/HeaderRehash.lean) |
| `_M_insert_unique_node` of this table | Core x86-64 | [`leads_headerInsert`](../BtcLean/Impl/ISA/X86/Chain/HeaderInsert.lean) |
| `_M_get_insert_unique_pos` of `std::set<CBlockIndex*>` | Core x86-64 | [`leads_entryPlace`](../BtcLean/Impl/ISA/X86/Chain/EntryPlace.lean) |
| `std::set<CBlockIndex*>::insert` | Core x86-64 | [`leads_entryInsert`](../BtcLean/Impl/ISA/X86/Chain/EntryInsert.lean) |
| `_Rb_tree_increment` | Core x86-64 | [`leads_treeNext`](../BtcLean/Impl/ISA/X86/Chain/TreeNext.lean) |
| `BlockManager::AddToBlockIndex` | Core x86-64 | [`leads_addToBlockIndex`](../BtcLean/Impl/ISA/X86/Chain/AddToBlockIndex.lean) |
| `AcceptBlockHeader` | Core x86-64 | [`leads_acceptBlockHeader`](../BtcLean/Impl/ISA/X86/Chain/AcceptBlockHeader.lean) |
| `std::_Rb_tree_decrement` | Core x86-64 | [`leads_treeBack`](../BtcLean/Impl/ISA/X86/Chain/TreeBack.lean) |
| `_M_get_insert_unique_pos` of the set of candidate tips | Core x86-64 | [`leads_tipPlace`](../BtcLean/Impl/ISA/X86/Chain/Tips/TipPlace.lean) |
| `insert` of this set | Core x86-64 | [`leads_tipInsert`](../BtcLean/Impl/ISA/X86/Chain/Tips/TipInsert.lean) |
| `erase` of this set | Core x86-64 | [`leads_tipErase`](../BtcLean/Impl/ISA/X86/Chain/Tips/TipErase.lean) |
| `Chainstate::FindMostWorkChain`, for a node with all candidate blocks | Core x86-64 | [`leads_findMostWork`](../BtcLean/Impl/ISA/X86/Chain/MostWork/FindMostWork.lean) |
| `CChain::FindFork`, for a chain with a block | Core x86-64 | [`leads_findFork`](../BtcLean/Impl/ISA/X86/Chain/Active/FindFork.lean) |
| `_M_default_append` of `vector<CBlockIndex*>` | Core x86-64 | [`leads_chainGrow`](../BtcLean/Impl/ISA/X86/Chain/Active/ChainGrow.lean) |
| `CChain::SetTip` | Core x86-64 | [`leads_setTip`](../BtcLean/Impl/ISA/X86/Chain/Active/SetTip.lean) |
| `Chainstate::PruneBlockIndexCandidates` | Core x86-64 | [`leads_pruneTips`](../BtcLean/Impl/ISA/X86/Chain/Active/PruneTips.lean) |
| `ChainstateManager::ActiveChainstate`, given the lock functions | Core x86-64 | [`leads_activeState`](../BtcLean/Impl/ISA/X86/Chain/Active/ActiveState.lean) |
| `Chainstate::TryAddBlockIndexCandidate`, for the active chain state | Core x86-64 | [`leads_tryAddTip`](../BtcLean/Impl/ISA/X86/Chain/Active/TryAddTip.lean) |
| `Chainstate::ActivateBestChainStep`, given the functions that it calls | Core x86-64 | [`leads_activateStep`](../BtcLean/Impl/ISA/X86/Chain/Step/ActivateStep.lean) |
| `ValidationState::Invalid` | Core x86-64 | [`leads_invalid`](../BtcLean/Impl/ISA/X86/Chain/StateInvalid.lean) |
| `std::string(const char*)` | Core x86-64 | [`leads_stringOf`](../BtcLean/Impl/ISA/X86/Chain/StringOf.lean) |
| `std::string::_M_assign` | Core x86-64 | [`leads_assign`](../BtcLean/Impl/ISA/X86/Chain/StringAssign.lean) |
| `std::string::_M_dispose` | Core x86-64 | [`leads_dispose`](../BtcLean/Impl/ISA/X86/Chain/StringDispose.lean) |
| `CScript::GetSigOpCount` | Core x86-64 | [`leads_sigOpCount`](../BtcLean/Impl/ISA/X86/Chain/SigOps.lean) |
| `GetLegacySigOpCount` | Core x86-64 | [`leads_legacySigOpCount`](../BtcLean/Impl/ISA/X86/Chain/LegacySigOps.lean) |
| `CTransaction::IsCoinBase` | Core x86-64 | [`leads_isCoinBase`](../BtcLean/Impl/ISA/X86/Chain/IsCoinBase.lean) |
| `IsFinalTx` | Core x86-64 | [`leads_isFinalTx`](../BtcLean/Impl/ISA/X86/Chain/IsFinalTx.lean) |
| `SerializeTransaction` with a size counter | Core x86-64 | [`leads_transactionLength`](../BtcLean/Impl/ISA/X86/Chain/TransactionLength.lean) |
| `std::set<COutPoint>::insert` | Core x86-64 | [`leads_setInsert`](../BtcLean/Impl/ISA/X86/Chain/SetInsert.lean) |
| `_Rb_tree<COutPoint>::_M_erase` | Core x86-64 | [`leads_setErase`](../BtcLean/Impl/ISA/X86/Chain/SetErase.lean) |
| `CheckTransaction` | Core x86-64 | [`leads_checkTransaction`](../BtcLean/Impl/ISA/X86/Chain/CheckTransaction.lean) |
| `ComputeMerkleRoot` | Core x86-64 | [`leads_computeMerkleRoot`](../BtcLean/Impl/ISA/X86/Chain/MerkleStore.lean) |
| `BlockMerkleRoot` | Core x86-64 | [`leads_txRoot`](../BtcLean/Impl/ISA/X86/Chain/BlockLeaves.lean) |
| `BlockWitnessMerkleRoot` | Core x86-64 | [`leads_wtxRoot`](../BtcLean/Impl/ISA/X86/Chain/WitnessLeaves.lean) |
| `CheckMerkleRoot` | Core x86-64 | [`leads_checkMerkleRoot`](../BtcLean/Impl/ISA/X86/Chain/CheckMerkleRoot.lean) |
| `std::string(const std::string&)` | Core x86-64 | [`leads_stringCopy`](../BtcLean/Impl/ISA/X86/Chain/StringCopy.lean) |
| `CheckBlock` | Core x86-64 | [`leads_checkBlock`](../BtcLean/Impl/ISA/X86/Chain/CheckBlock.lean) |
| `CheckWitnessMalleation` | Core x86-64 | [`leads_checkWitness`](../BtcLean/Impl/ISA/X86/Chain/CheckWitness.lean) |
| `ContextualCheckBlock` | Core x86-64 | [`leads_contextualCheckBlock`](../BtcLean/Impl/ISA/X86/Chain/ContextualCheckBlock.lean) |
| `CalculateSequenceLocks` | Core x86-64 | [`leads_calculateSequenceLocks`](../BtcLean/Impl/ISA/X86/Chain/CalculateSequenceLocks.lean) |
| `SequenceLocks` | Core x86-64 | [`leads_sequenceLocks`](../BtcLean/Impl/ISA/X86/Chain/SequenceLocks.lean) |
| `CScript::IsPayToScriptHash` | Core x86-64 | [`leads_isPayToScriptHash`](../BtcLean/Impl/ISA/X86/Chain/PayToScriptHash.lean) |
| `GetScriptOp` with a data vector | Core x86-64 | [`leads_readToken`](../BtcLean/Impl/ISA/X86/Chain/ReadToken.lean) |
| `CScript::GetSigOpCount(const CScript&)` | Core x86-64 | [`leads_redeemSigOpCount`](../BtcLean/Impl/ISA/X86/Chain/RedeemSigOps.lean) |
| `CScript::IsPushOnly` | Core x86-64 | [`leads_isPushOnly`](../BtcLean/Impl/ISA/X86/Chain/PushOnly.lean) |
| `CScript::IsWitnessProgram` | Core x86-64 | [`leads_isWitnessProgram`](../BtcLean/Impl/ISA/X86/Chain/WitnessProgram.lean) |
| `WitnessSigOps` | Core x86-64 | [`leads_witnessSigOps`](../BtcLean/Impl/ISA/X86/Chain/WitnessSigOps.lean) |
| `CountWitnessSigOps` | Core x86-64 | [`leads_countWitnessSigOps`](../BtcLean/Impl/ISA/X86/Chain/InputSigOps.lean) |
| `GetP2SHSigOpCount`, given the coin lookup | Core x86-64 | [`leads_getP2SHSigOpCount`](../BtcLean/Impl/ISA/X86/Chain/SigOpCost/Hash.lean) |
| `GetTransactionSigOpCost`, given the coin lookup | Core x86-64 | [`leads_getTransactionSigOpCost`](../BtcLean/Impl/ISA/X86/Chain/SigOpCost.lean) |
| the destructor of `CBlockUndo::vtxundo` | Core RV64 | [`leads_undoDispose`](../BtcLean/Impl/ISA/RV64/Chain/Connect/UndoDispose.lean) |
| the coinbase amount in `ConnectBlock` | Core RV64 | [`endReward`](../BtcLean/Impl/ISA/RV64/Chain/Connect/EndReward.lean) |
| `HashToBig` | btcd x86-64 | [`leads_hashToBig`](../BtcLean/Impl/ISA/X86/Chain/BtcdHashToBig.lean) |
| `CompactToBig` | btcd x86-64 | [`leads_compactToBig`](../BtcLean/Impl/ISA/X86/Chain/BtcdCompactToBig.lean) |
| `checkProofOfWork` | btcd x86-64 | [`leads_checkPow`](../BtcLean/Impl/ISA/X86/Chain/BtcdCheckPow.lean) |
| `Time.After`, `Before`, `Equal`, `Add` | btcd x86-64 | [`leads_timeAdd`](../BtcLean/Impl/ISA/X86/Chain/BtcdTime.lean) |
| `CheckBlockHeaderSanity` | btcd x86-64 | [`leads_headerSanity`](../BtcLean/Impl/ISA/X86/Chain/BtcdHeaderSanity.lean) |
| `blockNode.RelativeAncestorCtx`, `Ancestor` | btcd x86-64 | [`leads_nodeRelative`](../BtcLean/Impl/ISA/X86/Chain/BtcdNode.lean) |
| `CalcPastMedianTime` | btcd x86-64 | [`leads_medianTime`](../BtcLean/Impl/ISA/X86/Chain/BtcdMedianTime.lean) |
| `assertNoTimeWarp` | btcd x86-64 | [`leads_noTimeWarp`](../BtcLean/Impl/ISA/X86/Chain/BtcdTimeWarp.lean) |
| `BigToCompact` | btcd x86-64 | [`leads_bigToCompact`](../BtcLean/Impl/ISA/X86/Chain/BtcdBigToCompact.lean) |
| `CalcWork` | btcd x86-64 | [`leads_calcWork`](../BtcLean/Impl/ISA/X86/Chain/BtcdCalcWork.lean) |
| `findPrevTestNetDifficulty` | btcd x86-64 | [`leads_testNetDifficulty`](../BtcLean/Impl/ISA/X86/Chain/BtcdTestNetDifficulty.lean) |
| `calcNextRequiredDifficulty` | btcd x86-64 | [`leads_nextDifficulty`](../BtcLean/Impl/ISA/X86/Chain/BtcdNextDifficulty.lean) |
| `VerifyCheckpoint`, `FindPreviousCheckpoint` without checkpoints | btcd x86-64 | [`checkpoints_none`](../BtcLean/Impl/ISA/X86/Chain/BtcdCheckpoints.lean) |
| `CheckBlockHeaderContext` | btcd x86-64 | [`leads_headerContext`](../BtcLean/Impl/ISA/X86/Chain/BtcdHeaderContext.lean) |
| `blockNode.buildAncestor` | btcd x86-64 | [`leads_buildAncestor`](../BtcLean/Impl/ISA/X86/Chain/BtcdBuildAncestor.lean) |
| `initBlockNode` | btcd x86-64 | [`leads_initNode`](../BtcLean/Impl/ISA/X86/Chain/BtcdInitNode.lean) |
| `chainView.Tip` | btcd x86-64 | [`leads_viewTip`](../BtcLean/Impl/ISA/X86/Chain/BtcdViewRead.lean) |
| `chainView.FindFork` | btcd x86-64 | [`leads_viewFork`](../BtcLean/Impl/ISA/X86/Chain/BtcdViewRead.lean) |
| `chainView.Contains` | btcd x86-64 | [`leads_viewContains`](../BtcLean/Impl/ISA/X86/Chain/BtcdViewRead.lean) |
| `chainView.SetTip` | btcd x86-64 | [`leads_viewSetTip`](../BtcLean/Impl/ISA/X86/Chain/BtcdViewFill.lean) |
| `blockIndex.LookupNode` | btcd x86-64 | [`leads_indexLookup`](../BtcLean/Impl/ISA/X86/Chain/BtcdIndexRead.lean) |
| `blockIndex.NodeStatus` | btcd x86-64 | [`leads_indexStatus`](../BtcLean/Impl/ISA/X86/Chain/BtcdIndexRead.lean) |
| `blockIndex.AddNode` | btcd x86-64 | [`leads_indexAdd`](../BtcLean/Impl/ISA/X86/Chain/BtcdIndexAdd.lean) |
| `blockIndex.flushToDB` | btcd x86-64 | [`leads_indexFlush`](../BtcLean/Impl/ISA/X86/Chain/BtcdIndexFlush.lean) |
| `blockIndex.SetStatusFlags` | btcd x86-64 | [`leads_indexSetStatus`](../BtcLean/Impl/ISA/X86/Chain/BtcdSetStatus.lean) |
| `BlockChain.getReorganizeNodes` | btcd x86-64 | [`leads_reorganizeNodes`](../BtcLean/Impl/ISA/X86/Chain/BtcdNodes.lean) |
| `BlockChain.maybeAcceptBlockHeader` | btcd x86-64 | [`leads_acceptHeader`](../BtcLean/Impl/ISA/X86/Chain/BtcdAcceptHeader.lean) |
| The header chain of btcd is a valid one with the most work | btcd x86-64 | [`leads_headerChoice`](../BtcLean/Impl/ISA/X86/Chain/BtcdHeaderChoice.lean) |
| `MsgTx.SerializeSize` | btcd x86-64 | [`leads_txSize`](../BtcLean/Impl/ISA/X86/Chain/BtcdTxSize.lean) |
| `GetBlockWeight` | btcd x86-64 | [`leads_blockWeight`](../BtcLean/Impl/ISA/X86/Chain/BtcdBlockWeight.lean) |
| `CheckTransactionSanity` | btcd x86-64 | [`leads_txSanity`](../BtcLean/Impl/ISA/X86/Chain/BtcdTxSanity.lean) |
| `HashMerkleBranches` | btcd x86-64 | [`leads_merkleBranches`](../BtcLean/Impl/ISA/X86/Chain/BtcdMerkleBranches.lean) |
| `rollingMerkleTreeStore.add` | btcd x86-64 | [`leads_merkleAdd`](../BtcLean/Impl/ISA/X86/Chain/BtcdMerkleLoop.lean) |
| `Tx.Hash` | btcd x86-64 | [`leads_txHash`](../BtcLean/Impl/ISA/X86/Chain/BtcdTxHashCached.lean) |
| `Tx.WitnessHash` | btcd x86-64 | [`leads_txWitnessHash`](../BtcLean/Impl/ISA/X86/Chain/BtcdWitnessHashCached.lean) |
| `CalcMerkleRoot` | btcd x86-64 | [`leads_calcMerkleRoot`](../BtcLean/Impl/ISA/X86/Chain/BtcdRootCalc.lean) |
| `ScriptTokenizer.Next` | btcd x86-64 | [`leads_tokenNext`](../BtcLean/Impl/ISA/X86/Chain/BtcdTokenNext.lean) |
| `countSigOpsV0` | btcd x86-64 | [`leads_countScript`](../BtcLean/Impl/ISA/X86/Chain/BtcdCountScript.lean) |
| `CountSigOps` | btcd x86-64 | [`leads_countTx`](../BtcLean/Impl/ISA/X86/Chain/BtcdCountTx.lean) |
| `checkBlockSanity` with a complete `btcutil.Block` | btcd x86-64 | [`leads_blockSanity`](../BtcLean/Impl/ISA/X86/Chain/BtcdBlockSanity.lean) |
| The first call of `Block.Transactions`, which makes the `btcutil.Tx` list | btcd x86-64 | [`leads_newTransactions`](../BtcLean/Impl/ISA/X86/Chain/BtcdNewTransactions.lean) |
| `checkBlockSanity` with a new `btcutil.Block` without this list | btcd x86-64 | [`leads_firstSanity`](../BtcLean/Impl/ISA/X86/Chain/BtcdFirstSanity.lean) |
| `ExtractWitnessCommitment` | btcd x86-64 | [`leads_extractWitness`](../BtcLean/Impl/ISA/X86/Chain/BtcdExtractWitness.lean) |
| `ValidateWitnessCommitment` | btcd x86-64 | [`leads_validateWitness`](../BtcLean/Impl/ISA/X86/Chain/BtcdCheckWitness.lean) |
| `IsFinalizedTransaction` | btcd x86-64 | [`leads_isFinalized`](../BtcLean/Impl/ISA/X86/Chain/BtcdIsFinalized.lean) |
| `ScriptBuilder.AddInt64`, `AddData`, `NewScriptBuilder` | btcd x86-64 | [`leads_addInt`](../BtcLean/Impl/ISA/X86/Chain/BtcdAddInt.lean) |
| `compareScript` | btcd x86-64 | [`leads_compareScript`](../BtcLean/Impl/ISA/X86/Chain/BtcdCompareScript.lean) |
| `ExtractCoinbaseHeight` | btcd x86-64 | [`leads_coinbaseHeight`](../BtcLean/Impl/ISA/X86/Chain/BtcdCoinbaseHeight.lean) |
| `CheckSerializedHeight` | btcd x86-64 | [`leads_serializedHeight`](../BtcLean/Impl/ISA/X86/Chain/BtcdSerializedHeight.lean) |
| `blockNode.Header` | btcd x86-64 | [`leads_nodeHeader`](../BtcLean/Impl/ISA/X86/Chain/BtcdNodeHeader.lean) |
| `PastMedianTime` | btcd x86-64 | [`leads_pastMedian`](../BtcLean/Impl/ISA/X86/Chain/BtcdPastMedian.lean) |
| The start of a soft fork, `HasStarted` | btcd x86-64 | [`leads_checkerStarted`](../BtcLean/Impl/ISA/X86/Chain/BtcdVoteAsk.lean) |
| `ForceActive`, `MinerConfirmationWindow` of a soft fork | btcd x86-64 | [`leads_pointerForced`](../BtcLean/Impl/ISA/X86/Chain/BtcdForced.lean) |
| `checkBlockContext`, given `deploymentState` | btcd x86-64 | [`leads_blockContext`](../BtcLean/Impl/ISA/X86/Chain/BtcdBlockContext.lean) |
| `thresholdState`, given `thresholdStateTransition` | btcd x86-64 | [`leads_thresholdState`](../BtcLean/Impl/ISA/X86/Chain/BtcdThresholdState.lean) |
| `deploymentState`, given `thresholdStateTransition` | btcd x86-64 | [`leads_deploymentState`](../BtcLean/Impl/ISA/X86/Chain/BtcdDeploymentState.lean) |
| `checkBlockContext` with the votes about CSV and SegWit, given `thresholdStateTransition` | btcd x86-64 | [`leads_contextVotes`](../BtcLean/Impl/ISA/X86/Chain/BtcdBlockContextVotes.lean) |
| `checkBlockSanity` and `checkBlockContext` decide the structure of a block | btcd x86-64 | [`passes_of_answers`](../BtcLean/Impl/ISA/X86/Chain/BlockPasses.lean) |

## The rule

[`BlockConnects`](../BtcLean/Consensus/ConnectBlock.lean) is the rule for one
block on top of a chain state. Its fields are the targets of the function
proofs. `ValidChain` repeats it from the genesis block, and `Preferred` picks the
valid chain with the most work.

| Milestone | Fields |
| --- | --- |
| M1, headers | `header` |
| M2, block structure | `stateless`, `coinbaseHeight`, `finality` |
| M3, connecting a block | `bip30`, `inputs`, `fees`, `sequenceLocks`, `sigOpCost`, `scripts`, `coinbaseAmount`, and the new coins |
| M4, chain selection | `ValidChain`, `Preferred` |
| M5, parsing | the block codec |

`signet` holds on every other network without a check. The first version of each
theorem assumes that the parameters are those of mainnet.

Both nodes make checks that are not consensus rules. The theorems state them as
conditions of their own:

* a header more than two hours ahead of the clock (`futureTimeRule`),
* checkpoints and Core's `assumevalid`,
* a header chain with too little work, and a block that is already known.

## Bitcoin Core

### Headers (M1)

| Function | Size | Rule |
| --- | --- | --- |
| `base_uint` operations | 50 to 560 each | arithmetic on numbers below 2^256 |
| `UintToArith256`, `ArithToUint256` | 134, 90 | `Pow.hashToNat` |
| `arith_uint256::SetCompact` | 302, 453 | `Pow.setCompact`, `compactNegative`, `compactOverflow` |
| `arith_uint256::GetCompact` | 352, 336 | `Pow.getCompact` |
| `CheckProofOfWork` | 192, 239 | `PowParams.checkProofOfWork` |
| `CalculateNextWorkRequired` | 376, 444 | the retarget in `Consensus/Pow` |
| `GetNextWorkRequired` | 344, 394 | the required bits of the next header |
| `CBlockIndex::GetMedianTimePast` | 450, 550 | `medianTimePast` |
| `CBlockIndex::GetAncestor`, `BuildSkip` | 256, 296 and 102, 116 | the header at a height of the same chain |
| `GetBlockProof` | 436, 529 | the work of a header |
| `CheckBlockHeader` | 282, 345 | proof of work of the block hash |
| `ContextualCheckBlockHeader` | 1848, 2672 | the bits, time, `timewarpRule` and version rules |
| `AcceptBlockHeader` | 1960, 2462 | `headerRule` and the index entry |

### Block structure (M2)

| Function | Size | Rule |
| --- | --- | --- |
| `CheckBlock` | 1210, 1788 | `blockStatelessRule` without the witness part |
| `CheckMerkleRoot`, `BlockMerkleRoot`, `ComputeMerkleRoot` | 400, 494 and 334, 445 and 380, 781 | the merkle root and the mutation flag |
| `CheckTransaction` | 1716, 2927 | the stateless transaction rules |
| `GetLegacySigOpCount`, `CScript::GetSigOpCount` | 142, 144 and 226, 448 | the legacy signature operations |
| `CheckWitnessMalleation`, `BlockWitnessMerkleRoot` | 888, 1047 and 390, 542 | the witness commitment |
| `ContextualCheckBlock` | 2794, 3866 | finality, the coinbase height, the witness commitment, the weight |

### Connecting a block (M3)

| Function | Size | Rule |
| --- | --- | --- |
| `Chainstate::ConnectBlock` | 11178, 14320 | all fields of M3 in Core's order |
| `Consensus::CheckTxInputs` | 4310, 6267 | `blockInputsCoreRule` |
| `CalculateSequenceLocks`, `EvaluateSequenceLocks`, `SequenceLocks` | 452, 508 and 488, 633 and 504, 633 | `sequenceLocksRule` |
| `GetTransactionSigOpCost`, `GetP2SHSigOpCount`, `CountWitnessSigOps`, `WitnessSigOps` | 372, 414 and 330, 377 and 704, 856 and 300, 349 | `connectBlockSigOpCostRule` |
| `GetBlockScriptFlags` | 270, 335 | the flags at a height |
| `IsBIP30Repeat` | 270, 342 | the two exceptions of `bip30Rule` |
| `GetBlockSubsidy` | 72, 78 | `blockSubsidy` |
| `CheckInputScripts` | 3020, 4083 | `connectBlockScriptsRule`, on top of the spend theorems |
| `UpdateCoins`, `CCoinsViewCache::AddCoin`, `SpendCoin`, `FetchCoin`, `AccessCoin`, `HaveInputs` | 1100 down to 68 | the coins after a block |

The cache of coins is a hash table on top of a database. The proof treats the
view as an abstract map from outpoints to coins. The database is a contract.

`CacheAt` is the model of the concrete cache in memory. The memory pool lies inside the
cache object, at offset 56, as in the binary. `CacheAt.start` shows that the words the
constructor of `CCoinsViewCache` stores form such a cache without entries. The proof that
the machine code of the constructor stores them is still open.

### Chain selection (M4)

| Function | Size | Rule |
| --- | --- | --- |
| `CBlockIndexWorkComparator` | 134, 147 | more work first |
| `FindMostWorkChain` | 502, 642 | the best candidate |
| `ActivateBestChainStep`, `ConnectTip`, `DisconnectTip`, `DisconnectBlock` | 1328, 2030 and 3844, 4296 and 1766, 1963 and 1572, 2048 | the move from one chain to another |
| `AcceptBlock`, `AddToBlockIndex`, `ReceivedBlockTransactions`, `InvalidChainFound` | 1906, 1982 and 738, 907 and 1090, 1566 and 694, 782 | the index of headers and blocks |

### Parsing (M5)

`CBlock::Unserialize` (688, 511), `UnserializeTransaction` (3594, 4299) and the
variants of `ReadCompactSize` (about 524, 637).

On RV64 this part is done. [`Parse`](../BtcLean/Impl/ISA/RV64/Parse/README.md) states what is
proved and what it assumes.

## btcd

### Headers (M1)

| Function | Size | Rule |
| --- | --- | --- |
| `CompactToBig`, `BigToCompact`, `HashToBig`, `CalcWork` | 406, 462 and 432, 613 and 240, 200 and 156, 174 | the functions in `Consensus/Pow` |
| `checkProofOfWork` | 578, 750 | `PowParams.checkProofOfWork` |
| `CheckBlockHeaderSanity` | 416, 565 | proof of work and the clock |
| `calcNextRequiredDifficulty` | 1728, 2646 | the required bits |
| `CalcPastMedianTime` | 220, 276 | `medianTimePast` |
| `CheckBlockHeaderContext`, `assertNoTimeWarp` | 1378, 1919 and 294, 478 | the rest of `headerRule` |
| `initBlockNode` | 824, 655 | the index entry and its total work |

`math/big`, `sort` and `time` are packages of the Go library. They are contracts
at first.

This part is proved on RV64 and on x86-64. If the header chain in memory is a
valid chain with the most work among all known chains, then this is still so when
`maybeAcceptBlockHeader` returns
([RV64](../BtcLean/Impl/ISA/RV64/Chain/BtcdHeaderChoice.lean),
[x86-64](../BtcLean/Impl/ISA/X86/Chain/BtcdHeaderChoice.lean)). The theorem holds for
a caller with the usual flags, which check the proof of work.

### Block structure (M2)

| Function | Size | Rule |
| --- | --- | --- |
| `checkBlockSanity` | 1628, 2181 | `blockStatelessRule` without the witness part |
| `CheckTransactionSanity` | 1536, 2039 | the stateless transaction rules |
| `CalcMerkleRoot`, `rollingMerkleTreeStore`, `HashMerkleBranches` | 406, 325 and 2096, 1219 and 336, 244 | the merkle root |
| `CountSigOps` | 186, 239 | the legacy signature operations |
| `ExtractWitnessCommitment`, `ValidateWitnessCommitment` | 398, 410 and 956, 1338 | the witness commitment |
| `ExtractCoinbaseHeight`, `compareScript` | 460, 509 and 242, 357 | `coinbaseHeightRule` |
| `checkBlockContext`, `GetBlockWeight` | 620, 951 and 64, 78 | finality, the weight and the order of the checks |

This part is proved on RV64 and on x86-64. If `checkBlockSanity` and
`checkBlockContext` both return nil, then the block meets the fields `header`,
`stateless`, `coinbaseHeight` and `finality` of `BlockConnects`, or its merkle
tree shows a collision of SHA-256
([RV64](../BtcLean/Impl/ISA/RV64/Chain/BlockPasses.lean),
[x86-64](../BtcLean/Impl/ISA/X86/Chain/BlockPasses.lean)). A block that meets
these rules and has distinct ids gets nil twice.

A block from the network has no list of `btcutil.Tx` structures yet.
`checkBlockSanity` calls `Block.Transactions`, which makes the list and cuts the
stored bytes of the block into those of its transactions. The theorem
`leads_firstSanity` for [RV64](../BtcLean/Impl/ISA/RV64/Chain/BtcdFirstSanity.lean)
and [x86-64](../BtcLean/Impl/ISA/X86/Chain/BtcdFirstSanity.lean) covers this case. If the function accepts the block, then the block has the list that
`checkBlockContext` needs
([`FirstList`](../BtcLean/Impl/ISA/RV64/Chain/Go/FirstList.lean)).

The theorems have these conditions:

* The time of the block is not in the future, and there are no checkpoints. These
  conditions only matter for the direction from the rules to the code.
* The header names the last block of the chain as its parent. `maybeAcceptBlock`
  looks the parent up in the block index.
* `leads_blockContext` takes the state of the deployments CSV and SegWit from a contract
  ([`Deployment`](../BtcLean/Impl/ISA/RV64/Chain/Go/Deployment.lean)). On RV64,
  [`leads_contextVotes`](../BtcLean/Impl/ISA/RV64/Chain/BtcdBlockContextVotes.lean) proves
  the same answer from the code of `deploymentState`, which counts the votes in the block
  index and remembers its answers. It assumes that the votes give the activation heights of
  CSV and SegWit, and that the runtime's maps meet
  [`StateLibrary`](../BtcLean/Impl/ISA/RV64/Chain/Go/StateLibrary.lean).
  On x86-64,
  [`leads_contextVotes`](../BtcLean/Impl/ISA/X86/Chain/BtcdBlockContextVotes.lean) proves the
  same from the code of `deploymentState` and `thresholdState`. It assumes what
  `thresholdStateTransition` returns
  ([`ThresholdStep`](../BtcLean/Impl/ISA/X86/Chain/ThresholdStep.lean)), that the runtime's
  maps meet [`StateLibrary`](../BtcLean/Impl/ISA/X86/Chain/Go/StateLibrary.lean), and the
  contracts for the logger and for slices. Simple functions meet the assumption
  ([`thresholdStep_serves`](../BtcLean/Impl/ISA/X86/Chain/Model/ThresholdStep.lean)) and the
  contract for the maps
  ([`stateLibrary`](../BtcLean/Impl/ISA/X86/Chain/Model/StateMaps.lean)). A proof that all
  conditions of `leads_contextVotes` hold in one memory is open
  ([issue #72](https://github.com/Roasbeef/btclean/issues/72)).

These theorems show that the conditions of each function can hold at once:

* `runs_blockSanity` for [RV64](../BtcLean/Impl/ISA/RV64/Chain/Model/RunsBlockSanity.lean)
  and [x86-64](../BtcLean/Impl/ISA/X86/Chain/Model/RunsBlockSanity.lean),
* `runs_firstSanity` for [RV64](../BtcLean/Impl/ISA/RV64/Chain/Model/RunsFirstSanity.lean)
  and [x86-64](../BtcLean/Impl/ISA/X86/Chain/Model/RunsFirstSanity.lean),
* `runs_checkWitness` for [RV64](../BtcLean/Impl/ISA/RV64/Chain/Model/RunsCheckWitness.lean)
  and [x86-64](../BtcLean/Impl/ISA/X86/Chain/Model/RunsCheckWitness.lean),
* `runs_blockContext` for [RV64](../BtcLean/Impl/ISA/RV64/Chain/Model/RunsBlockContext.lean)
  and [x86-64](../BtcLean/Impl/ISA/X86/Chain/Model/RunsBlockContext.lean),
* `runs_deploymentStates` for
  [RV64](../BtcLean/Impl/ISA/RV64/Chain/Model/RunsVotes.lean). It runs `deploymentState` on a
  chain with one block, for any six soft forks. The run for `leads_contextVotes`, which has the
  block and the soft forks in one memory, is open
  ([issue #72](https://github.com/Roasbeef/btclean/issues/72)).

### Connecting a block (M3)

| Function | Size | Rule |
| --- | --- | --- |
| `checkConnectBlock` | 1778, 2523 | all fields of M3 in btcd's order |
| `checkBIP0030`, `bip0030CheckNeeded` | 818, 997 and 372, 396 | `bip30Rule` |
| `fetchInputUtxos`, `findInputsToFetch` | 758, 925 | the coins that the block spends |
| `GetSigOpCost`, `CountP2SHSigOps` | 538, 757 and 618, 805 | `connectBlockSigOpCostRule` |
| `CheckTransactionInputs` | 1308, 1869 | `blockInputsCoreRule` |
| `connectTransaction` | 624, 817 | the coins after a transaction |
| `calcSequenceLock` | 886, 1109 | `sequenceLocksRule` |
| `deploymentState`, `thresholdState`, `thresholdStateTransition` | 204, 248 and 856, 1140 and 1392, 1426 | the flags at a height |
| `checkBlockScripts`, `validateInput` | 1602, 2450 and 442, 721 | `connectBlockScriptsRule`, on top of the spend theorems |

### Chain selection (M4)

`connectBestChain` (1888, 2653), `connectBlock` (870, 1179), `reorganizeChain`
(1266, 1710), `verifyReorganizationValidity` (2584, 3877), `getReorganizeNodes`
(1098, 1226), `maybeAcceptBlock` (600, 869), `maybeAcceptBlockHeader` (2098,
2740) and `disconnectBlock` (1066, 1319).

The part for headers is proved on RV64 and on x86-64. If the header chain in memory
is a valid one with the most work, then `maybeAcceptBlockHeader` keeps it so
(`leads_headerChoice` for
[RV64](../BtcLean/Impl/ISA/RV64/Chain/BtcdHeaderChoice.lean) and
[x86-64](../BtcLean/Impl/ISA/X86/Chain/BtcdHeaderChoice.lean)).
The theorem has these conditions:

* No other known header has the hash of the new one.
* All known chains are shorter than 2^29 - 1009 blocks.
* The node does not hold a full block that the database does not have yet.
  Otherwise the database can fail, and then the function returns an error.
* The runtime's maps, the database and the logger are contracts
  ([`IndexLibrary`](../BtcLean/Impl/ISA/RV64/Chain/Go/IndexLibrary.lean),
  [`Database`](../BtcLean/Impl/ISA/RV64/Chain/Go/Database.lean),
  [`Logger`](../BtcLean/Impl/ISA/RV64/Chain/Go/Logger.lean)).

`runs_headerChoice` for
[RV64](../BtcLean/Impl/ISA/RV64/Chain/Model/RunsHeaderChoice.lean) and
[x86-64](../BtcLean/Impl/ISA/X86/Chain/Model/RunsHeaderChoice.lean)
shows that these conditions can hold at once. It starts with a chain that only has
the genesis block, for any network such as the main one, and takes any other header.

Of the part for full blocks, `getReorganizeNodes` is proved on both machines
(`leads_reorganizeNodes` for
[RV64](../BtcLean/Impl/ISA/RV64/Chain/BtcdNodes.lean) and
[x86-64](../BtcLean/Impl/ISA/X86/Chain/BtcdNodes.lean)). It returns the
blocks above the last common one of both chains. If a block of the new chain is known
to be invalid, it marks the blocks above that one and returns two empty lists. Then
`connectBestChain` leaves the chain as it is but returns true.
[`runs_reorganizeNodes`](../BtcLean/Impl/ISA/RV64/Chain/Model/RunsNodes.lean) has a memory
with two such chains.

`connectBestChain`, `maybeAcceptBlock` and `ProcessBlock` were proved as whole
functions on RV64 for the previous btcd pin. **On the pin 45552f56 the proofs of
`processOrphans` and `ProcessBlock` don't build yet and are not part of the library**
([`Unfinished`](../BtcLean/Impl/ISA/RV64/Chain/Unfinished.lean),
[`HANDOFF.md`](../HANDOFF.md)). `verifyReorganizationValidity`
([`leads_verify`](../BtcLean/Impl/ISA/RV64/Chain/BtcdVerifyWhole.lean)) and `reorganizeChain`
([`leads_reorganize`](../BtcLean/Impl/ISA/RV64/Chain/BtcdSwitchWhole.lean)) are proved on the
new pin, for a chain without a signet challenge. So are `connectBestChain` and
`maybeAcceptBlock`, if `checkConnectBlock` accepts all blocks of a new chain with more work. If it refuses one, then
btcd now calls `resetBestHeaderIfInvalid`, which has no proof yet.
[`leads_bestCheck`](../BtcLean/Impl/ISA/RV64/Chain/BtcdConnectCheck.lean) goes up to this call
for a block on top of the best chain.

The proofs of the three whole functions keep one rule: the best chain is the first choice
among the known chains that btcd has not refused. If `checkConnectBlock` decides
the consensus rules, then this chain is a preferred valid chain
([`ChainChoice.preferred`](../BtcLean/Impl/ISA/RV64/Chain/PreferredChoice.lean)). The theorems have these
conditions:

* `checkConnectBlock`, the database, the functions for the coins and for the
  orphan pool, and the runtime's maps are contracts
  ([`BestLibs`](../BtcLean/Impl/ISA/RV64/Chain/BestLibs.lean) and
  [`ProcessLibs`](../BtcLean/Impl/ISA/RV64/Chain/ProcessLibs.lean)). The coin cache has all
  coins for a block that `checkConnectBlock` accepts, and the database can save
  the block index.
* For `ProcessBlock`, the flags skip no check, there are no checkpoints, the
  `btcutil.Block` already has its list of transactions, and no orphan waits for
  the block. The function that accepts the waiting orphans, `processOrphans`, is
  proved on its own ([`leads_orphans`](../BtcLean/Impl/ISA/RV64/Chain/BtcdOrphans.lean)).
  It is not yet joined to `ProcessBlock`, and no model shows that its conditions
  can hold at once.

[`runs_connectBest`](../BtcLean/Impl/ISA/RV64/Chain/Model/RunsBestChain.lean),
[`runs_blockAccept`](../BtcLean/Impl/ISA/RV64/Chain/Model/RunsBlockAccept.lean) and
[`runs_processBlock`](../BtcLean/Impl/ISA/RV64/Chain/Model/RunsProcessBlock.lean) show that
the conditions of each theorem can hold at once.

### Parsing (M5)

`MsgBlock.BtcDecode` (1004, 1584), `MsgTx.btcDecode` (3916, 5855),
`readBlockHeaderBuf` (536, 596), `readTxInBuf`, `readTxOutBuf` and
`readScriptBuf` (618, 918).

On RV64 this part is done. [`Decode`](../BtcLean/Impl/ISA/RV64/Decode/README.md) states what is
proved and what it assumes.

### Where btcd differs from the rule

These differences come from reading btcd's source. A theorem has to state each
of them as a condition or prove that it changes no verdict.

* btcd's script flags match the rule only from the activation of Taproot, at
  height 709,632 on mainnet (finding 45 in
  [the btcd findings](../Verification/Btcd/findings.md)). Below 481,824 they lack
  WITNESS.
* btcd checks the witness commitment and the weight only once segwit is active.
  The rule rejects an unexpected witness at every height.
  [`blockPasses_iff`](../BtcLean/Impl/ISA/RV64/Chain/BlockPasses.lean) assumes that
  a block before this height has no witness.
* btcd reads the state of the deployments CSV and SegWit from the version bits of
  the chain. The rule has fixed heights. The theorems about `checkBlockContext` assume
  that both agree: [`leads_blockContext`](../BtcLean/Impl/ISA/RV64/Chain/BtcdBlockContext.lean)
  by the contract [`Deployment`](../BtcLean/Impl/ISA/RV64/Chain/Go/Deployment.lean), and
  [`leads_contextVotes`](../BtcLean/Impl/ISA/RV64/Chain/BtcdBlockContextVotes.lean) by two
  premises about the states that
  [`SoftFork.state`](../BtcLean/Impl/ISA/BlockRules/SoftFork.lean) finds in the votes. The
  theorem of the same name for x86-64 has the same two premises.
* The pinned btcd can accept a block in which a transaction spends an output of a
  later transaction (finding 47 in
  [the btcd findings](../Verification/Btcd/findings.md)). The theorem about the
  whole `checkConnectBlock` has to exclude such blocks as long as the pin does not
  have the fix, btcsuite/btcd
  [`b8cac5f`](https://github.com/btcsuite/btcd/commit/b8cac5f204f37ed94e3bf99002c9aeea46893ed0).
* btcd skips the scripts of blocks up to the latest checkpoint.
* btcd checks the sum of the fees for overflow and not for the money range. The
  range follows from the value of all coins of a valid chain.
* btcd looks for duplicate transaction hashes where Core uses the mutation flag
  of the merkle tree. If no two nodes of the tree collide, then distinct ids do not
  set the flag
  ([`BodyChecked.merkleChecked`](../BtcLean/Impl/ISA/BlockRules/BodyCheck.lean)). In
  the other direction, a block that connects has distinct ids, if it creates no
  unspent outpoint again and shows no collision
  ([`connects_nodup`](../BtcLean/Impl/ISA/BlockRules/BlockStructure.lean)).

## Independent parts

The proofs in one row need nothing from another row except the shared layouts
of a block, a transaction, a header entry and a coin.

| Part | Scope |
| --- | --- |
| A | Core headers and chain selection, M1 and M4 |
| B | Core block structure, M2 |
| C | Core block connection and coins, M3 |
| D | btcd headers and chain selection, M1 and M4 |
| E | btcd block structure, M2 |
| F | btcd block connection and coins, M3 |
| G | Parsing in both nodes, M5 |

Each part starts on RV64, and x86-64 follows. Both processors have a second layer of
instructions with tactics for it. The layer for RV64 is in
[`WideMachine`](../BtcLean/Impl/ISA/RV64/WideMachine.lean), and the one for x86-64 is
in [`X86/Wide`](../BtcLean/Impl/ISA/X86/Wide/Machine.lean).

## How to prove one function on RV64

1. Add the symbol to [`blocks.tsv`](../Verification/ISA/blocks.tsv) and run the
   generator in `Verification/ISA`. It checks the hash of the binary and writes
   the bytes to `BtcLean/Impl/ISA/BlockImages`.
2. State the theorem as
   `Leads p lib ⟨base, r, m⟩ (Returned ⟨base, r, m⟩ ranges fun q heap => result)`.
   `ranges` lists all memory that the function can change, the stack included.
   The premises say which memory is readable (`Shown`), which is writable
   (`Owned`) and which ranges are apart (`Apart`).
   [`Host`](../BtcLean/Impl/ISA/RV64/Chain/Host.lean) has the stack guard and the
   library.
3. Run the code with the tactics of
   [`WideTactic`](../BtcLean/Impl/ISA/RV64/WideTactic.lean):

| Tactic | Effect |
| --- | --- |
| `rv_run code` | runs to the next branch, call or return, or to a listed offset |
| `refine leads_branch (fun yes => ?_) fun no => ?_` | splits a branch |
| `rv_call theorem with q heap changes out` | calls a function by its theorem |
| `rv_return` | closes a return and leaves the claim about the result |
| `rv_fact` | proves one premise of a loop theorem |

A loop is a theorem of its own about the state at its head. The registers are a
free function `u` with one equation for each register that matters and
`Keeps [..] u r` for the ones that are saved. The memory is a free `heap` with a
`Changes` fact and one equation for each stack slot that is read later.
[`UintToArith`](../BtcLean/Impl/ISA/RV64/Chain/UintToArith.lean) is the shortest
example with a call, a loop and a changed array.

## How to prove one function of btcd on RV64

Go code calls the runtime, which moves its own records and hands out new
memory. A list of changed ranges cannot describe that, so the theorems about
btcd have their own form. The files are in
[`Chain/Go`](../BtcLean/Impl/ISA/RV64/Chain/Go/Tactic.lean).

    Ready G S r m rs l depth cost → … →
      Leads G.p G.lib ⟨base, r, m⟩ (Returned G ⟨base, r, m⟩ rs cost fun q heap => result)

* `G : Program` has the permissions, the library, the goroutine and its stack.
* `S : Given` has the inputs that nobody changes: globals, constants and, for
  example, the headers of the chain. This is a set of addresses of any size.
* `rs` lists the ranges that the caller hands over for writing. Go passes
  arguments in registers, but the callee may store them in the frame of the
  caller. Those words, from `r 2 + 8#64` on, are part of `rs`.
* `l` lists other ranges that the function reads. They keep their contents
  across its calls.
* No range of `rs` meets another range of `rs` or `l`. `Ready` asks for this
  because a callee may store its arguments in `rs` before it reads `l`.
* `depth` is the stack that the function needs, as `G.deep + n`. `G.deep` is
  enough for each function of the library.
* `cost` bounds what the function takes from the heap, as a multiple of `G.fee`.

`Returned` says that all other bytes in use are unchanged. New objects appear in
the result as `Fresh G m heap [] range`.

| Tactic | Effect |
| --- | --- |
| `go_start n` | opens the frame of `n` bytes and passes the stack check |
| `go_run` | runs to the next call, return or undecided branch, or to a listed offset |
| `go_call theorem with q heap out` | calls a function by its theorem and adds new objects to the state |
| `go_meet x [5, 10] with q heap` | joins the two sides of a write barrier at the address `x`, keeping registers 5 and 10 |
| `go_copy heap` | runs one of the compiler's loops that copy a hash |
| `go_return` | closes a return and leaves the claim about the result |
| `go_state` | passes the current state to a theorem about the rest of the function |
| `region` | also proves `Same range m heap`, that a range is unchanged |

The runtime functions are the fields of
[`Runtime`](../BtcLean/Impl/ISA/RV64/Chain/Go/Runtime.lean), and those of
`math/big` are in
[`BigLibrary`](../BtcLean/Impl/ISA/RV64/Chain/Go/BigLibrary.lean). Each field has
the form of a theorem about the function, so that a proof of its code can
replace it. [`BtcdHashToBig`](../BtcLean/Impl/ISA/RV64/Chain/BtcdHashToBig.lean)
is a short example with a loop, two calls and a write barrier.

### The contracts must be true of the code

A contract is a claim about machine code that nobody has proved yet. If it is
false for a single state, no program with that code meets it, and each theorem
that uses it is empty for the binary. So a contract has to name every condition
that the code relies on, even one that no caller would break: which ranges are
apart, how long a slice may be, and whether a result is new. `Ready` has the
conditions that all functions share. `Unseen` describes a result that is either
new or in a constant table, such as the one of `convT64`.

A contract can also be too weak. On x86-64 the contract of `wbMove` lets it
write above its return address, where btcd keeps a block header during the call.
[`QuietMove`](../BtcLean/Impl/ISA/X86/Chain/Go/QuietMove.lean) states that it
writes nothing there, as its code in the binary shows.

### The contracts can hold together

A contract that contradicts another one would make each theorem that uses both
of them empty. So each new field needs a function in
[`Chain/Model`](../BtcLean/Impl/ISA/RV64/Chain/Model/Library.lean). This
directory has one simple program that meets all contracts at once:

1. Write the function from states to states. `giveNat` returns a number in a new
   slice, and `take` allocates bytes with any contents.
2. Add it to `table` in `Library.lean`.
3. Prove the field. `leads_serve` reduces it to a claim about one state, and
   `take_grows`, `Grows.stores`, `Grows.trans` and `Grows.returned` prove the
   part about the heap.

Go's maps are contracts, too. [`SetView`](../BtcLean/Impl/ISA/RV64/Chain/Go/SetView.lean)
hides how the runtime stores a set, and `leads_find` and `leads_insert` in
[`Pool`](../BtcLean/Impl/ISA/RV64/Chain/Go/Pool.lean) are the rules for a function
that owns one. The model stores a set as a linked list. The maps of the block
index are linked lists, too
([`IndexMaps`](../BtcLean/Impl/ISA/RV64/Chain/Model/IndexMaps.lean)).

`exists_start` in
[`Exists`](../BtcLean/Impl/ISA/RV64/Chain/Model/Exists.lean) puts the code of
the binary, its constants and any input in the first memory of this program, and
shows that a caller has prepared a call. `runs_hashToBig` applies the theorem
about HashToBig there. A new function should get such a corollary, too: it fails
if a premise of the theorem cannot hold. `exists_call` in
[`ExistsCall`](../BtcLean/Impl/ISA/RV64/Chain/Model/ExistsCall.lean) is the short
way to it. [`RunsDifficulty`](../BtcLean/Impl/ISA/RV64/Chain/Model/RunsDifficulty.lean)
is an example with a chain of up to 4000 blocks and the parameters of a network.
If a function also writes fields of an input object, put these fields right behind
the input and use the fields `behind` and `zero` of `Called`, as
[`RunsContext`](../BtcLean/Impl/ISA/RV64/Chain/Model/RunsContext.lean) does.

If some of its objects are inputs and others are not, write their values into the
page behind the inputs and use `Ready.prepared` in
[`Prepared`](../BtcLean/Impl/ISA/RV64/Chain/Model/Prepared.lean), as
[`RunsHeaderChoice`](../BtcLean/Impl/ISA/RV64/Chain/Model/RunsHeaderChoice.lean) does.

Such a corollary also finds mistakes that Lean does not report. If a module does not
import the name of a constant, then Lean takes this name as a new variable. In a field
of a structure, the field then speaks about every value, and no program satisfies it.

For a function that writes the caches of the transactions of a block, use
`boxed_ready` and `boxes_rows` in
[`Boxed`](../BtcLean/Impl/ISA/RV64/Chain/Model/Boxed.lean), as
[`RunsMerkle`](../BtcLean/Impl/ISA/RV64/Chain/Model/RunsMerkle.lean) does.

## How to prove one function on x86-64

The steps are the same. The machine is in
[`X86/Wide`](../BtcLean/Impl/ISA/X86/Wide). Its decoder reads Core's block code
except `ud2` and `rep movsb`, and btcd's except `adcx`, `adox`, `mulx` and
`syscall`. It leaves out AVX and SHA-NI, so the claims are about a processor on
which the runtime checks do not select those paths.

State the theorem as
`Leads p lib ⟨base, r, f, m, fs⟩ (Returned saved ⟨base, r, f, m, fs⟩ ranges fun q heap => result)`.

- `f` are the flags on entry and `fs` is the thread base. Leave both free.
- `saved` lists the registers that a C++ function keeps. Use `savedGo` for Go.
- The return address is in memory. Every theorem needs
  `Canonical (readLE m (r 4) 8)` and `Shown (reads p) 8 (r 4, 8)`.
- `Forward r` says that the direction flag is clear. It is register 48.
- Permissions are `reads p` and `writes p`. They include the check that the
  address is canonical.
- The stack guard is at `fs + 40`, see
  [`Host`](../BtcLean/Impl/ISA/X86/Chain/Host.lean). Its library has `memcpy`,
  `memmove` and `memset`. The theorems about them are in
  [`ByteLibrary`](../BtcLean/Impl/ISA/X86/Chain/ByteLibrary.lean).

The registers have the numbers of the manual: RAX is 0, RCX 1, RDX 2, RBX 3,
RSP 4, RBP 5, RSI 6, RDI 7, then R8 to R15. XMM register `i` is the pair `16 + 2 * i`
and `17 + 2 * i`.

| RV64 | x86-64 |
| --- | --- |
| `rv_run` | `x_run` |
| `rv_call` | `x_call` |
| `rv_return` | `x_return` |
| `rv_fact` | `x_fact` |
|  | `x_clear heap changes zeros` after `rep stos` with zero |
|  | `x_copied heap changes copy` after `rep movsq` |
| `leads_branch` | the same name in `X86.Wide` |

The predicates of `RV64.Chain` that describe objects in memory, such as `BranchAt`
and `PowParamsAt`, hold on x86-64 too. Write them with `user p`, the permissions
restricted to canonical addresses.
[`GetNextWork`](../BtcLean/Impl/ISA/X86/Chain/GetNextWork.lean) is an example.
`x_tail` follows a jump into another function.

`x_run` leaves a separate goal for each condition that the processor checks, for
example a divisor that is not zero.

`x_call` looks up the numbers in the result of the called function. If the
context has `number m a 32 = v` and no store since then has touched the number,
the result talks about `v`. `simp only [readNumber]` does the same in a goal.
[`CheckProofOfWork`](../BtcLean/Impl/ISA/X86/Chain/CheckProofOfWork.lean) is an
example with seven calls.

A function that builds strings or vectors calls the allocator. Its result is
`Handed H` instead of `Returned saved`, and `x_heap theorem with q heap same keeps out`
calls it, where `H` is the allocator. The return address belongs to the stack in
use, so ask for `H.Owned` with eight bytes more than the stack.
[`Reject`](../BtcLean/Impl/ISA/X86/Chain/Reject.lean) has the calls of a path that
rejects a block or a transaction: build the reason and the message, copy both
into the state and return their blocks.
[`Literals`](../BtcLean/Impl/ISA/X86/Chain/Literals.lean) turns read-only bytes
into the texts for the constructor, and
[`CheckBlockHeader`](../BtcLean/Impl/ISA/X86/Chain/CheckBlockHeader.lean) uses all
of it.

A long function with several rejections is easier in parts.
[`Reached`](../BtcLean/Impl/ISA/X86/Chain/Reached.lean) names the end of a part, and
`Leads.bind` joins two parts. The files in
[`ContextHeader`](../BtcLean/Impl/ISA/X86/Chain/ContextHeader/Desk.lean) are the
example: one theorem for each check, one for each rejection, and
[`ContextualCheckBlockHeader`](../BtcLean/Impl/ISA/X86/Chain/ContextualCheckBlockHeader.lean)
joins them. `leads_invalid` takes the reason first and the message second. If the
code built them in the other order, turn the list of strings with `reorder`.

[`UintToArith`](../BtcLean/Impl/ISA/X86/Chain/UintToArith.lean) is an example
with vector stores and a loop, and
[`BlockSubsidy`](../BtcLean/Impl/ISA/X86/Chain/BlockSubsidy.lean) one with a
division and a variable shift.

## How to prove one function of btcd on x86-64

The files are in [`X86/Chain/Go`](../BtcLean/Impl/ISA/X86/Chain/Go/Tactic.lean).
The heap, the inputs and the state between two calls are the notions from RV64.
`G.base` is the x86-64 program in the form that they expect, so new objects appear
as `Fresh G.base m heap [] range`.

    Ready G S r m rs l depth cost → … →
      Leads G.p G.lib ⟨base, r, f, m, fs⟩
        (Returned G ⟨base, r, f, m, fs⟩ rs cost fun q heap => result)

* Arguments and results are in RAX, RBX, RCX, RDI, RSI, R8, R9, R10 and R11. These
  are the registers 0, 3, 1, 7, 6, 8, 9, 10 and 11.
* `r 4` points to the return address. The words where the callee may store its
  arguments start at `r 4 + 8#64`.
* `depth` is the frame with the saved frame pointer and eight bytes for the return
  address of the next callee. A function that starts with `push %rbp` and
  `sub $0x58,%rsp` needs `G.deep + 104` and starts with `xgo_start 96`.

| RV64 | x86-64 |
| --- | --- |
| `go_start n` | `xgo_start n` |
| `go_run` | `xgo_run` |
| `go_call` | `xgo_call`. A theorem has two more arguments, the flags and the thread base |
| `go_meet` | `xgo_meet` |
| `go_copy` | not needed. The compiler copies a hash with vector registers |
| `go_return` | `xgo_return` |

`xgo_run` also runs loops with a fixed number of rounds.
[`BtcdHashToBig`](../BtcLean/Impl/ISA/X86/Chain/BtcdHashToBig.lean) is a short
example with such a loop, two calls and a write barrier.

[`X86/Chain/Model`](../BtcLean/Impl/ISA/X86/Chain/Model/Library.lean) is the simple
program for this machine. It has the functions that the theorems about headers and
about the structure of a block need. For another function of the library, write its body as a function from states to states,
add it to `table` in `Library.lean` and prove its contract. The code and the constants
of the binary are in `families` and `constants` in
[`Images`](../BtcLean/Impl/ISA/X86/Chain/Model/Images.lean). `exists_call` in
[`ExistsCall`](../BtcLean/Impl/ISA/X86/Chain/Model/ExistsCall.lean) puts them and any
input into one memory, as
[`RunsHeaderChoice`](../BtcLean/Impl/ISA/X86/Chain/Model/RunsHeaderChoice.lean) does.
`exists_boxed` in [`ExistsBoxed`](../BtcLean/Impl/ISA/X86/Chain/Model/ExistsBoxed.lean)
does the same for a block and its `btcutil.Tx` structures.
All inputs and all of the heap lie below `2^47` here, because the theorems assume
canonical addresses.
