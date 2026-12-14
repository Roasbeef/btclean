import BtcLean.Impl.ISA.RV64.Finality
import BtcLean.Impl.ISA.RV64.Guard
import BtcLean.Impl.ISA.RV64.EvalEmpty
import BtcLean.Impl.ISA.RV64.EvalDispatch
import BtcLean.Impl.ISA.RV64.EvalUncounted
import BtcLean.Impl.ISA.RV64.EvalOpcode
import BtcLean.Impl.ISA.RV64.EvalDupRelease
import BtcLean.Impl.ISA.RV64.EvalDupEntry
import BtcLean.Impl.ISA.RV64.EvalDupPath
import BtcLean.Impl.ISA.RV64.EvalDupTop
import BtcLean.Impl.ISA.RV64.EvalDupStep
import BtcLean.Impl.ISA.RV64.EvalDupRead
import BtcLean.Impl.ISA.RV64.EvalDupGrown
import BtcLean.Impl.ISA.RV64.EvalDupReturn
import BtcLean.Impl.ISA.RV64.EvalSeparatorStep
import BtcLean.Impl.ISA.RV64.NumberEntry
import BtcLean.Impl.ISA.RV64.NumberPayload
import BtcLean.Impl.ISA.RV64.Number
import BtcLean.Impl.ISA.RV64.StackMoveEntry
import BtcLean.Impl.ISA.RV64.StackMoveData
import BtcLean.Impl.ISA.RV64.StackMove
import BtcLean.Impl.ISA.RV64.StackCopy
import BtcLean.Impl.ISA.RV64.StackCopyReturn
import BtcLean.Impl.ISA.RV64.StackCopyRelocate
import BtcLean.Impl.ISA.RV64.StackCopyGrowth
import BtcLean.Impl.ISA.RV64.EvalSerialize
import BtcLean.Impl.ISA.RV64.EvalInsert
import BtcLean.Impl.ISA.RV64.EvalNumeric
import BtcLean.Impl.ISA.RV64.EvalLimit
import BtcLean.Impl.ISA.RV64.EvalSuccess
import BtcLean.Impl.ISA.RV64.EvalPushFrame
import BtcLean.Impl.ISA.RV64.EvalPushReturn
import BtcLean.Impl.ISA.RV64.EvalAfterRead
import BtcLean.Impl.ISA.RV64.EvalNopNext
import BtcLean.Impl.ISA.RV64.EvalReadReturn
import BtcLean.Impl.ISA.RV64.EvalReaderCall
import BtcLean.Impl.ISA.RV64.EvalReader
import BtcLean.Impl.ISA.RV64.EvalFirst
import BtcLean.Impl.ISA.RV64.EvalProgram
import BtcLean.Impl.ISA.RV64.EvalNopPrefix
import BtcLean.Impl.ISA.RV64.EvalRunNop
import BtcLean.Impl.ISA.RV64.EvalPositiveReturn
import BtcLean.Impl.ISA.RV64.EvalPositiveNops
import BtcLean.Impl.ISA.RV64.EvalOverCount
import BtcLean.Impl.ISA.RV64.EvalCopyReturn
import BtcLean.Impl.ISA.RV64.Memset
import BtcLean.Impl.ISA.RV64.VerifyStart
import BtcLean.Impl.ISA.RV64.VerifyPairs
import BtcLean.Impl.ISA.RV64.VerifyEmpty
import BtcLean.Impl.ISA.RV64.VerifyTruth
import BtcLean.Impl.ISA.RV64.VerifyPositive
import BtcLean.Impl.ISA.RV64.VerifyShapes
import BtcLean.Impl.ISA.RV64.P2SH
import BtcLean.Impl.ISA.RV64.WitnessDecision
import BtcLean.Impl.ISA.RV64.WitnessCopied
import BtcLean.Impl.ISA.RV64.WitnessProgram
import BtcLean.Impl.ISA.RV64.VerifyDestroy
import BtcLean.Impl.ISA.RV64.VerifyRelease
import BtcLean.Impl.ISA.RV64.VerifyPairOutcome
import BtcLean.Impl.ISA.RV64.VerifyVerdict
import BtcLean.Impl.ISA.RV64.VerifySavedRelease
import BtcLean.Impl.ISA.RV64.VerifySavedSpend
import BtcLean.Impl.ISA.RV64.VerifySavedWitness
import BtcLean.Impl.ISA.RV64.VerifyWitness
import BtcLean.Impl.ISA.RV64.VerifyDecision
import BtcLean.Impl.ISA.RV64.VerifyTemplates
import BtcLean.Impl.ISA.RV64.VerifyTemplateCalls
import BtcLean.Impl.ISA.RV64.VerifyBranches
import BtcLean.Impl.ISA.RV64.VerifyRoute
import BtcLean.Impl.ISA.RV64.VerifyShort
import BtcLean.Impl.ISA.RV64.VerifyContinuation
import BtcLean.Impl.ISA.RV64.VerifyFromPk
import BtcLean.Impl.ISA.RV64.VerifyPositiveSpend
import BtcLean.Impl.ISA.RV64.VerifyWitnessPositive
import BtcLean.Impl.ISA.RV64.VerifyPairExample
import BtcLean.Impl.ISA.RV64.VerifyNopSpend
import BtcLean.Impl.ISA.RV64.VerifyCountSpend
import BtcLean.Impl.ISA.RV64.VerifyMalformedSpend
import BtcLean.Impl.ISA.RV64.VerifyDisabledSpend
import BtcLean.Impl.ISA.RV64.VerifyInvalidSpend
import BtcLean.Impl.ISA.RV64.VerifyStackSpend
import BtcLean.Impl.ISA.RV64.VerifyBadUnlock
import BtcLean.Impl.ISA.RV64.VerifyDirect
import BtcLean.Impl.ISA.RV64.VerifyMalformedNops
import BtcLean.Impl.ISA.RV64.VerifyOpcodeFailure
import BtcLean.Impl.ISA.RV64.VerifyNopsEmpty
import BtcLean.Impl.ISA.RV64.VerifyBothNops
import BtcLean.Impl.ISA.RV64.VerifyNumericUnlock
import BtcLean.Impl.ISA.RV64.VerifyPassStack
import BtcLean.Impl.ISA.RV64.VerifyPassNumber
import BtcLean.Impl.ISA.RV64.VerifyNumericSpend
import BtcLean.Impl.ISA.RV64.VerifyInheritedSpend
import BtcLean.Impl.ISA.RV64.VerifyCopyNumber
import BtcLean.Impl.ISA.RV64.VerifyCopyPair
import BtcLean.Impl.ISA.RV64.VerifyCopyNumberSaved
import BtcLean.Impl.ISA.RV64.VerifySavedReturn
import BtcLean.Impl.ISA.RV64.VerifySavedDecision
import BtcLean.Impl.ISA.RV64.EvalPayloadCall
import BtcLean.Impl.ISA.RV64.EvalPayloadPush
import BtcLean.Impl.ISA.RV64.EvalPayloadReturn
import BtcLean.Impl.ISA.RV64.EvalPayloadSecond
import BtcLean.Impl.ISA.RV64.EvalPayloadTwo
import BtcLean.Impl.ISA.RV64.EvalPayloadBoth
import BtcLean.Impl.ISA.RV64.EvalPayloadSecondCopy
import BtcLean.Impl.ISA.RV64.EvalPayloadSecondGrowth
import BtcLean.Impl.ISA.RV64.EvalPayloadPairReturn
import BtcLean.Impl.ISA.Core.StackItemsRelease
import BtcLean.Impl.ISA.Core.StackItemsBuffer
import BtcLean.Impl.ISA.RV64.EvalPayloadSpare
import BtcLean.Impl.ISA.RV64.EvalPayloadFullItems
import BtcLean.Impl.ISA.RV64.EvalPayloadFullLoop
import BtcLean.Impl.ISA.RV64.EvalPayloadSequenceRuntime
import BtcLean.Impl.ISA.RV64.EvalCopySite
import BtcLean.Impl.ISA.RV64.EvalPayloadSequenceContext
import BtcLean.Impl.ISA.RV64.EvalSplitRead
import BtcLean.Impl.ISA.RV64.EvalSplitPoint
import BtcLean.Impl.ISA.RV64.EvalSplitRuntime
import BtcLean.Impl.ISA.RV64.EvalSplitReturn
import BtcLean.Impl.ISA.RV64.EvalPayloadSequencePosition
import BtcLean.Impl.ISA.RV64.EvalPayloadSequence
import BtcLean.Impl.ISA.RV64.EvalPayloadSequenceAllocator
import BtcLean.Impl.ISA.RV64.EvalPayloadExcess
import BtcLean.Impl.ISA.RV64.VerifyZeroSpend
import BtcLean.Impl.ISA.RV64.VerifyZeroNops
import BtcLean.Impl.ISA.RV64.VerifyNumberSuffix
import BtcLean.Impl.ISA.RV64.VerifyNumberOverLimit
import BtcLean.Impl.ISA.RV64.VerifyZeroOverLimit
import BtcLean.Impl.ISA.RV64.VerifyPushSpend
import BtcLean.Impl.ISA.RV64.VerifyPairStart
import BtcLean.Impl.ISA.RV64.VerifyPairSpend
import BtcLean.Impl.ISA.RV64.VerifyStackFinish
import BtcLean.Impl.ISA.RV64.VerifyStackReturn
import BtcLean.Impl.ISA.RV64.VerifySequencePushed
import BtcLean.Impl.ISA.RV64.VerifySequenceSpend
import BtcLean.Impl.ISA.Core.SequencePoolLayout
import BtcLean.Impl.ISA.Core.SequencePoolReader
import BtcLean.Impl.ISA.Core.SequencePoolSpace
import BtcLean.Impl.ISA.RV64.VerifySequencePoolImages
import BtcLean.Impl.ISA.RV64.VerifySequencePoolLayout
import BtcLean.Impl.ISA.RV64.VerifySequencePoolService
import BtcLean.Impl.ISA.RV64.VerifySequencePoolReader
import BtcLean.Impl.ISA.RV64.VerifySequencePoolAllocate
import BtcLean.Impl.ISA.RV64.VerifySplitPoolRuntime
import BtcLean.Impl.ISA.RV64.VerifyDupPoolRuntime
import BtcLean.Impl.ISA.RV64.VerifyDupTableFixture
import BtcLean.Impl.ISA.RV64.VerifySequencePoolSpace
import BtcLean.Impl.ISA.RV64.VerifySequencePoolIndex
import BtcLean.Impl.ISA.RV64.VerifySequencePoolAddresses
import BtcLean.Impl.ISA.RV64.VerifySequencePoolHistory
import BtcLean.Impl.ISA.RV64.VerifySequencePoolRuntime
import BtcLean.Impl.ISA.Core.SequenceScript
import BtcLean.Impl.ISA.RV64.VerifySequenceFixtureMemory
import BtcLean.Impl.ISA.RV64.VerifySequenceFixtureScripts
import BtcLean.Impl.ISA.RV64.VerifySequenceFixtureStack
import BtcLean.Impl.ISA.RV64.VerifySequenceFixtureRelease
import BtcLean.Impl.ISA.RV64.VerifySplitUnlock
import BtcLean.Impl.ISA.RV64.VerifySplitPass
import BtcLean.Impl.ISA.RV64.VerifySplitPreserve
import BtcLean.Impl.ISA.RV64.VerifySplitReady
import BtcLean.Impl.ISA.RV64.VerifySplitLibrary
import BtcLean.Impl.ISA.RV64.VerifySplitReturn
import BtcLean.Impl.ISA.RV64.VerifySplitFinish
import BtcLean.Impl.ISA.RV64.VerifySplitContext
import BtcLean.Impl.ISA.RV64.VerifySplitResources
import BtcLean.Impl.ISA.RV64.VerifySplitSpend
import BtcLean.Impl.ISA.RV64.VerifySplitEntry
import BtcLean.Impl.ISA.RV64.VerifyUnlockSequence
import BtcLean.Impl.ISA.RV64.VerifyUnlockDup
import BtcLean.Impl.ISA.RV64.VerifyKeyHashFixture
import BtcLean.Impl.ISA.RV64.VerifyKeyHashCopy
import BtcLean.Impl.ISA.RV64.VerifyKeyHashEnter
import BtcLean.Impl.ISA.RV64.VerifyKeyHashDigest
import BtcLean.Impl.ISA.RV64.VerifyKeyHashSha
import BtcLean.Impl.ISA.RV64.VerifyKeyHashShaCall
import BtcLean.Impl.ISA.RV64.VerifyKeyHashWrite
import BtcLean.Impl.ISA.RV64.VerifyKeyHashRipemd
import BtcLean.Impl.ISA.RV64.VerifyKeyHashReturned
import BtcLean.Impl.ISA.RV64.VerifyKeyHashDrop
import BtcLean.Impl.ISA.RV64.VerifyKeyHashAllocate
import BtcLean.Impl.ISA.RV64.VerifyKeyHashCopied
import BtcLean.Impl.ISA.RV64.VerifyKeyHashStacked
import BtcLean.Impl.ISA.RV64.VerifyKeyHashCommitment
import BtcLean.Impl.ISA.RV64.VerifyKeyHashSpare
import BtcLean.Impl.ISA.RV64.VerifyKeyHashReadCommitment
import BtcLean.Impl.ISA.RV64.VerifyKeyHashPushCommitment
import BtcLean.Impl.ISA.RV64.VerifyKeyHashEqualEntry
import BtcLean.Impl.ISA.RV64.VerifyKeyHashCompared
import BtcLean.Impl.ISA.RV64.VerifyKeyHashAfterOperands
import BtcLean.Impl.ISA.RV64.VerifyKeyHashPrepareBoolean
import BtcLean.Impl.ISA.RV64.VerifyKeyHashBooleanFilled
import BtcLean.Impl.ISA.RV64.VerifyKeyHashBooleanDecision
import BtcLean.Impl.ISA.RV64.VerifyKeyHashDecisionFrame
import BtcLean.Impl.ISA.RV64.VerifyKeyHashFailureEval
import BtcLean.Impl.ISA.RV64.VerifyKeyHashReject
import BtcLean.Impl.ISA.RV64.VerifyKeyHashCheckSig
import BtcLean.Impl.ISA.RV64.VerifyKeyHashSignature
import BtcLean.Impl.ISA.RV64.VerifyKeyHashBound
import BtcLean.Impl.ISA.RV64.VerifySequenceFixtureEntry
import BtcLean.Impl.ISA.RV64.VerifySequenceFixtureWitnessMemory
import BtcLean.Impl.ISA.RV64.VerifySequenceFixtureWitnessStack
import BtcLean.Impl.ISA.RV64.VerifySequenceFixtureWitness
import BtcLean.Impl.ISA.RV64.VerifySequenceExample
import BtcLean.Impl.ISA.RV64.VerifyStackExcessSpend
import BtcLean.Impl.ISA.RV64.VerifyOversizeSpend
import BtcLean.Impl.ISA.RV64.EngineResult
import BtcLean.Impl.ISA.RV64.EngineWitnessAgreement
import BtcLean.Impl.ISA.RV64.EngineWitnessZeroReadback
import BtcLean.Impl.ISA.RV64.EngineClear
import BtcLean.Impl.ISA.RV64.EngineFields
import BtcLean.Impl.ISA.RV64.EnginePair
import BtcLean.Impl.ISA.RV64.EngineSetup
import BtcLean.Impl.ISA.RV64.EngineHeaders
import BtcLean.Impl.ISA.RV64.EngineLoop
import BtcLean.Impl.ISA.RV64.EngineParse
import BtcLean.Impl.ISA.RV64.ParseEntry
import BtcLean.Impl.ISA.RV64.NextAccess
import BtcLean.Impl.ISA.RV64.ParseEmpty
import BtcLean.Impl.ISA.RV64.NextOneAccess
import BtcLean.Impl.ISA.RV64.ParseIteration
import BtcLean.Impl.ISA.RV64.ParseWidthOne
import BtcLean.Impl.ISA.RV64.EngineAdvance
import BtcLean.Impl.ISA.RV64.EngineParsing
import BtcLean.Impl.ISA.RV64.EngineParsed
import BtcLean.Impl.ISA.RV64.EngineAssign
import BtcLean.Impl.ISA.RV64.EngineStackCall
import BtcLean.Impl.ISA.RV64.EngineStackStores
import BtcLean.Impl.ISA.RV64.EngineStackInit
import BtcLean.Impl.ISA.RV64.EngineStacks
import BtcLean.Impl.ISA.RV64.EngineSelect
import BtcLean.Impl.ISA.RV64.EngineTokenizer
import BtcLean.Impl.ISA.RV64.EngineTransaction
import BtcLean.Impl.ISA.RV64.EngineSuccess
import BtcLean.Impl.ISA.RV64.EngineWidthOne
import BtcLean.Impl.ISA.RV64.EngineParseComplete
import BtcLean.Impl.ISA.RV64.EngineUnexpected
import BtcLean.Impl.ISA.RV64.EngineWitnessAbsent
import BtcLean.Impl.ISA.RV64.BuildWitness
import BtcLean.Impl.ISA.RV64.EnginePushPair
import BtcLean.Impl.ISA.RV64.EnginePushParsed
import BtcLean.Impl.ISA.RV64.EnginePushComplete
import BtcLean.Impl.ISA.RV64.EnginePushRejected
import BtcLean.Impl.ISA.RV64.EngineParseRejected
import BtcLean.Impl.ISA.RV64.ParseRejected
import BtcLean.Impl.ISA.RV64.ExecuteEntry
import BtcLean.Impl.ISA.RV64.ExecuteStep
import BtcLean.Impl.ISA.RV64.ExecuteReadFirst
import BtcLean.Impl.ISA.RV64.ExecutePushPath
import BtcLean.Impl.ISA.RV64.ExecuteDupKept
import BtcLean.Impl.ISA.RV64.ExecuteDupStep
import BtcLean.Impl.ISA.RV64.ExecutePushEntry
import BtcLean.Impl.ISA.RV64.ExecuteSecondPush
import BtcLean.Impl.ISA.RV64.ExecuteSwitchHeader
import BtcLean.Impl.ISA.RV64.ExecuteSwitchSelect
import BtcLean.Impl.ISA.RV64.ExecuteSwitchTemp
import BtcLean.Impl.ISA.RV64.ExecuteSwitchCopy
import BtcLean.Impl.ISA.RV64.ExecuteSwitchFresh
import BtcLean.Impl.ISA.RV64.ExecuteSwitchInstall
import BtcLean.Impl.ISA.RV64.ExecuteSwitchFields
import BtcLean.Impl.ISA.RV64.ExecuteSwitchStep
import BtcLean.Impl.ISA.RV64.ExecuteSwitchState
import BtcLean.Impl.ISA.RV64.ExecuteSwitchReady
import BtcLean.Impl.ISA.RV64.ExecuteLockFields
import BtcLean.Impl.ISA.RV64.ExecuteSwitchFirst
import BtcLean.Impl.ISA.RV64.ExecuteSplitStack
import BtcLean.Impl.ISA.RV64.ExecuteSplitDrop
import BtcLean.Impl.ISA.RV64.ExecuteSplitCondition
import BtcLean.Impl.ISA.RV64.ExecuteSplitObserve
import BtcLean.Impl.ISA.RV64.ExecuteSplitReturn
import BtcLean.Impl.ISA.RV64.ExecuteSplitPush
import BtcLean.Impl.ISA.RV64.ExecuteSplitRun
import BtcLean.Impl.ISA.RV64.ExecuteSplitSpend
import BtcLean.Impl.ISA.RV64.ExecuteSwitchLoop
import BtcLean.Impl.ISA.RV64.ExecuteSwitchSequence
import BtcLean.Impl.ISA.RV64.ExecuteLockDup
import BtcLean.Impl.ISA.RV64.ExecuteSwitchDup
import BtcLean.Impl.ISA.RV64.ExecuteSwitchPair
import BtcLean.Impl.ISA.RV64.ExecuteSwitch
import BtcLean.Impl.ISA.RV64.ExecutePushSequence
import BtcLean.Impl.ISA.RV64.ExecutePushFinish
import BtcLean.Impl.ISA.RV64.ExecuteReadPayload
import BtcLean.Impl.ISA.RV64.ExecuteInvoke
import BtcLean.Impl.ISA.RV64.ExecuteNext
import BtcLean.Impl.ISA.RV64.ExecuteOpcode
import BtcLean.Impl.ISA.RV64.ExecuteChecks
import BtcLean.Impl.ISA.RV64.ExecuteDispatch
import BtcLean.Impl.ISA.RV64.ExecuteZeroEntry
import BtcLean.Impl.ISA.RV64.ExecuteZeroPush
import BtcLean.Impl.ISA.RV64.ExecuteZeroCall
import BtcLean.Impl.ISA.RV64.ExecuteZero
import BtcLean.Impl.ISA.RV64.ExecuteSecondToken
import BtcLean.Impl.ISA.RV64.ExecuteNopSpend
import BtcLean.Impl.ISA.RV64.ExecuteNops
import BtcLean.Impl.ISA.RV64.ExecuteLimit
import BtcLean.Impl.ISA.RV64.ExecuteDrop
import BtcLean.Impl.ISA.RV64.ExecuteDropBox
import BtcLean.Impl.ISA.RV64.ExecuteDropRuntime
import BtcLean.Impl.ISA.RV64.ExecuteDropped
import BtcLean.Impl.ISA.RV64.ExecuteFinish
import BtcLean.Impl.ISA.RV64.ExecuteCondition
import BtcLean.Impl.ISA.RV64.ExecuteCheckEntry
import BtcLean.Impl.ISA.RV64.ExecuteNip
import BtcLean.Impl.ISA.RV64.ExecutePop
import BtcLean.Impl.ISA.RV64.ExecuteToPop
import BtcLean.Impl.ISA.RV64.ExecuteObserve
import BtcLean.Impl.ISA.RV64.ExecutePayloadObserve
import BtcLean.Impl.ISA.RV64.ExecutePayloadSpend
import BtcLean.Impl.ISA.RV64.ExecutePushSpend
import BtcLean.Impl.ISA.RV64.ExecutePushOverLimit
import BtcLean.Impl.ISA.RV64.ExecutePushLimitWitness
import BtcLean.Impl.ISA.RV64.ExecutePushAbsent
import BtcLean.Impl.ISA.RV64.ExecutePushUnexpected
import BtcLean.Impl.ISA.RV64.ExecutePayloadAbsent
import BtcLean.Impl.ISA.RV64.ExecutePayloadUnexpected
import BtcLean.Impl.ISA.RV64.ExecuteFalse
import BtcLean.Impl.ISA.RV64.ExecuteFalseBox
import BtcLean.Impl.ISA.RV64.ExecuteFalseReturn
import BtcLean.Impl.ISA.RV64.ExecuteZeroSpend
import BtcLean.Impl.ISA.RV64.ExecutePositiveEntry
import BtcLean.Impl.ISA.RV64.ExecuteNumberEntry
import BtcLean.Impl.ISA.RV64.ExecuteNumberBytes
import BtcLean.Impl.ISA.RV64.ExecuteNumberPush
import BtcLean.Impl.ISA.RV64.ExecuteNumberCall
import BtcLean.Impl.ISA.RV64.ExecuteNumberEncode
import BtcLean.Impl.ISA.RV64.ExecuteNumberReturn
import BtcLean.Impl.ISA.RV64.ExecutePositiveCall
import BtcLean.Impl.ISA.RV64.ExecuteNumberStack
import BtcLean.Impl.ISA.RV64.ExecuteNumberResult
import BtcLean.Impl.ISA.RV64.ExecutePositive
import BtcLean.Impl.ISA.RV64.ExecutePositiveDrop
import BtcLean.Impl.ISA.RV64.ExecutePositiveFinish
import BtcLean.Impl.ISA.RV64.ExecutePositiveCondition
import BtcLean.Impl.ISA.RV64.ExecutePopPositive
import BtcLean.Impl.ISA.RV64.ExecuteObservePositive
import BtcLean.Impl.ISA.RV64.ExecutePositiveReturn
import BtcLean.Impl.ISA.RV64.ExecutePositiveSpend
import BtcLean.Impl.ISA.RV64.ExecuteNumberSuffix
import BtcLean.Impl.ISA.RV64.ExecuteNumberSuffixAbsent
import BtcLean.Impl.ISA.RV64.ExecuteNumberOverLimit
import BtcLean.Impl.ISA.RV64.ExecuteOverLimit
import BtcLean.Impl.ISA.X86.EngineResult
import BtcLean.Impl.ISA.X86.EngineWitnessPositive
import BtcLean.Impl.ISA.X86.EngineWitnessZeroReadback
import BtcLean.Impl.ISA.X86.EngineClear
import BtcLean.Impl.ISA.X86.EngineFields
import BtcLean.Impl.ISA.X86.EnginePair
import BtcLean.Impl.ISA.X86.EngineObject
import BtcLean.Impl.ISA.X86.EngineSetup
import BtcLean.Impl.ISA.X86.EngineHeaders
import BtcLean.Impl.ISA.X86.EngineLoop
import BtcLean.Impl.ISA.X86.EngineParse
import BtcLean.Impl.ISA.X86.ParseEntry
import BtcLean.Impl.ISA.X86.NextAccess
import BtcLean.Impl.ISA.X86.ParseEmpty
import BtcLean.Impl.ISA.X86.NextOneAccess
import BtcLean.Impl.ISA.X86.ParseIteration
import BtcLean.Impl.ISA.X86.ParseWidthOne
import BtcLean.Impl.ISA.X86.EngineParsed
import BtcLean.Impl.ISA.X86.EngineStackStores
import BtcLean.Impl.ISA.X86.EngineStacks
import BtcLean.Impl.ISA.X86.EngineTokenizer
import BtcLean.Impl.ISA.X86.EngineWidthOne
import BtcLean.Impl.ISA.X86.EngineParseComplete
import BtcLean.Impl.ISA.X86.EngineWitnessUnexpected
import BtcLean.Impl.ISA.X86.EngineWitnessAbsent
import BtcLean.Impl.ISA.X86.BuildWitnessReturn
import BtcLean.Impl.ISA.X86.EnginePushPair
import BtcLean.Impl.ISA.X86.EnginePushParsed
import BtcLean.Impl.ISA.X86.EnginePushComplete
import BtcLean.Impl.ISA.X86.EnginePushRejected
import BtcLean.Impl.ISA.X86.EngineParseRejected
import BtcLean.Impl.ISA.X86.ScanRejected
import BtcLean.Impl.ISA.X86.PushOnly
import BtcLean.Impl.ISA.X86.ExecuteInvoke
import BtcLean.Impl.ISA.X86.ExecuteReadFirst
import BtcLean.Impl.ISA.X86.ExecutePushPath
import BtcLean.Impl.ISA.X86.ExecutePushEntry
import BtcLean.Impl.ISA.X86.ExecuteSecondPush
import BtcLean.Impl.ISA.X86.ExecuteSwitchIndex
import BtcLean.Impl.ISA.X86.ExecuteSwitchSelect
import BtcLean.Impl.ISA.X86.ExecuteSwitchScratch
import BtcLean.Impl.ISA.X86.ExecuteSwitchCopy
import BtcLean.Impl.ISA.X86.ExecuteSwitchFresh
import BtcLean.Impl.ISA.X86.ExecuteSwitchReset
import BtcLean.Impl.ISA.X86.ExecuteSwitchRestore
import BtcLean.Impl.ISA.X86.ExecuteSwitchStep
import BtcLean.Impl.ISA.X86.ExecuteSplitDrop
import BtcLean.Impl.ISA.X86.ExecuteSwitchPair
import BtcLean.Impl.ISA.X86.ExecuteSwitchFields
import BtcLean.Impl.ISA.X86.ExecuteSwitchLive
import BtcLean.Impl.ISA.X86.ExecuteSwitchReady
import BtcLean.Impl.ISA.X86.ExecuteSplitStack
import BtcLean.Impl.ISA.X86.ExecuteSplitCond
import BtcLean.Impl.ISA.X86.ExecuteSplitPop
import BtcLean.Impl.ISA.X86.ExecuteSplitReturn
import BtcLean.Impl.ISA.X86.ExecuteSplitRun
import BtcLean.Impl.ISA.X86.ExecuteSplitSpend
import BtcLean.Impl.ISA.X86.ExecuteSwitch
import BtcLean.Impl.ISA.X86.ExecuteUnlockLoop
import BtcLean.Impl.ISA.X86.ExecutePushSequence
import BtcLean.Impl.ISA.X86.ExecutePushCondition
import BtcLean.Impl.ISA.X86.ExecuteOpcode
import BtcLean.Impl.ISA.X86.ExecuteDispatch
import BtcLean.Impl.ISA.X86.ExecuteHandler
import BtcLean.Impl.ISA.X86.ExecuteZero
import BtcLean.Impl.ISA.X86.ExecuteSecondToken
import BtcLean.Impl.ISA.X86.ExecuteDupCharge
import BtcLean.Impl.ISA.X86.ExecuteNopSpend
import BtcLean.Impl.ISA.X86.ExecuteNops
import BtcLean.Impl.ISA.X86.ExecuteDrop
import BtcLean.Impl.ISA.X86.ExecuteDropBox
import BtcLean.Impl.ISA.X86.ExecuteDropRuntime
import BtcLean.Impl.ISA.X86.ExecuteDropped
import BtcLean.Impl.ISA.X86.ExecuteFinish
import BtcLean.Impl.ISA.X86.ExecuteCondition
import BtcLean.Impl.ISA.X86.ExecuteObserve
import BtcLean.Impl.ISA.X86.ExecutePayloadSpend
import BtcLean.Impl.ISA.X86.ExecutePushSpend
import BtcLean.Impl.ISA.X86.ExecutePushOverLimit
import BtcLean.Impl.ISA.X86.ExecutePushLimitWitness
import BtcLean.Impl.ISA.X86.ExecutePushAbsent
import BtcLean.Impl.ISA.X86.ExecutePushUnexpected
import BtcLean.Impl.ISA.X86.ExecutePayloadAbsent
import BtcLean.Impl.ISA.X86.ExecutePayloadUnexpected
import BtcLean.Impl.ISA.X86.ExecuteZeroSpend
import BtcLean.Impl.ISA.X86.ExecuteNumberStack
import BtcLean.Impl.ISA.X86.ExecuteNumberResult
import BtcLean.Impl.ISA.X86.ExecuteObservePositive
import BtcLean.Impl.ISA.X86.ExecutePositiveSpend
import BtcLean.Impl.ISA.X86.ExecuteNumberSuffix
import BtcLean.Impl.ISA.X86.ExecuteNumberSuffixAbsent
import BtcLean.Impl.ISA.X86.ExecuteOverNumber
import BtcLean.Impl.ISA.X86.Opcode
import BtcLean.Impl.ISA.X86.EvalEmpty
import BtcLean.Impl.ISA.X86.EvalDispatch
import BtcLean.Impl.ISA.X86.NumberEntry
import BtcLean.Impl.ISA.X86.NumberPayload
import BtcLean.Impl.ISA.X86.Number
import BtcLean.Impl.ISA.X86.StackMoveEntry
import BtcLean.Impl.ISA.X86.StackMoveData
import BtcLean.Impl.ISA.X86.StackMove
import BtcLean.Impl.ISA.X86.EvalSerialize
import BtcLean.Impl.ISA.X86.EvalInsert
import BtcLean.Impl.ISA.X86.EvalNumeric
import BtcLean.Impl.ISA.X86.EvalLimit
import BtcLean.Impl.ISA.X86.EvalSuccess
import BtcLean.Impl.ISA.X86.EvalPushReturn
import BtcLean.Impl.ISA.X86.EvalAfterRead
import BtcLean.Impl.ISA.X86.EvalReaderCall
import BtcLean.Impl.ISA.X86.EvalReader
import BtcLean.Impl.ISA.X86.EvalFirst
import BtcLean.Impl.ISA.X86.EvalProgram
import BtcLean.Impl.ISA.X86.EvalPositiveReturn
import BtcLean.Impl.ISA.X86.VerifyEmpty
import BtcLean.Impl.ISA.X86.VerifyCopyReady
import BtcLean.Impl.ISA.X86.VerifySavedCall
import BtcLean.Impl.ISA.X86.VerifySavedDecision
import BtcLean.Impl.ISA.X86.VerifySavedSpend
import BtcLean.Impl.ISA.X86.VerifySavedWitness
import BtcLean.Impl.ISA.X86.VerifyTruth
import BtcLean.Impl.ISA.X86.VerifyPositive
import BtcLean.Impl.ISA.X86.VerifyShapes
import BtcLean.Impl.ISA.X86.VerifyNumberShapes
import BtcLean.Impl.ISA.X86.VerifyTemplates
import BtcLean.Impl.ISA.X86.VerifyTemplateCalls
import BtcLean.Impl.ISA.X86.VerifyDecision
import BtcLean.Impl.ISA.X86.VerifyBranches
import BtcLean.Impl.ISA.X86.VerifyPublish
import BtcLean.Impl.ISA.X86.VerifyDestroy
import BtcLean.Impl.ISA.X86.VerifyRelease
import BtcLean.Impl.ISA.X86.VerifyPairOutcome
import BtcLean.Impl.ISA.X86.VerifyOutcome
import BtcLean.Impl.ISA.X86.VerifyShort
import BtcLean.Impl.ISA.X86.VerifyContinuation
import BtcLean.Impl.ISA.X86.VerifyFromPk
import BtcLean.Impl.ISA.X86.VerifyReachPk
import BtcLean.Impl.ISA.X86.VerifyPositiveSpend
import BtcLean.Impl.ISA.X86.VerifyWitnessAgreement
import BtcLean.Impl.ISA.X86.VerifyPairExample
import BtcLean.Impl.ISA.X86.StackCopyEntry
import BtcLean.Impl.ISA.X86.StackCopyData
import BtcLean.Impl.ISA.X86.StackCopy
import BtcLean.Impl.ISA.X86.StackCopyReturn
import BtcLean.Impl.ISA.X86.StackCopyGrowth
import BtcLean.Impl.ISA.X86.StackCopyGrowthReturn
import BtcLean.Impl.ISA.X86.StackCopyGrowCopy
import BtcLean.Impl.ISA.X86.MemmoveRuntime
import BtcLean.Impl.ISA.X86.EvalCopyCall
import BtcLean.Impl.ISA.X86.EvalCopy
import BtcLean.Impl.ISA.X86.EvalPayloadReady
import BtcLean.Impl.ISA.X86.EvalPayloadReturn
import BtcLean.Impl.ISA.X86.EvalPayloadSecond
import BtcLean.Impl.ISA.X86.EvalPayloadBoth
import BtcLean.Impl.ISA.X86.EvalPayloadReserve
import BtcLean.Impl.ISA.X86.EvalPayloadAppend
import BtcLean.Impl.ISA.X86.EvalPayloadTwo
import BtcLean.Impl.ISA.X86.EvalPayloadTwoReturn
import BtcLean.Impl.ISA.X86.EvalPayloadPairRun
import BtcLean.Impl.ISA.X86.EvalPayloadSpare
import BtcLean.Impl.ISA.X86.EvalPayloadFullItems
import BtcLean.Impl.ISA.X86.EvalPayloadSequenceBegin
import BtcLean.Impl.ISA.X86.EvalPayloadSequenceStep
import BtcLean.Impl.ISA.X86.EvalPayloadSequence
import BtcLean.Impl.ISA.X86.EvalPayloadSequenceAllocator
import BtcLean.Impl.ISA.X86.EvalPayloadExcess
import BtcLean.Impl.ISA.X86.EvalCopyReturn
import BtcLean.Impl.ISA.X86.EvalDupRequest
import BtcLean.Impl.ISA.X86.EvalDupEntry
import BtcLean.Impl.ISA.X86.EvalDupRelease
import BtcLean.Impl.ISA.X86.EvalDupHandler
import BtcLean.Impl.ISA.X86.VerifyUnlockCopy
import BtcLean.Impl.ISA.X86.EvalDupReturn
import BtcLean.Impl.ISA.X86.VerifyZero
import BtcLean.Impl.ISA.X86.VerifyZeroSpend
import BtcLean.Impl.ISA.X86.VerifyPushSpend
import BtcLean.Impl.ISA.X86.VerifyPairChoice
import BtcLean.Impl.ISA.X86.VerifyPairSpend
import BtcLean.Impl.ISA.X86.VerifyStackFinish
import BtcLean.Impl.ISA.X86.VerifyStackTest
import BtcLean.Impl.ISA.X86.VerifyStackBranches
import BtcLean.Impl.ISA.X86.VerifySequenceSpend
import BtcLean.Impl.ISA.X86.VerifySequencePoolLayout
import BtcLean.Impl.ISA.X86.VerifySequencePoolService
import BtcLean.Impl.ISA.X86.VerifySequencePoolSupply
import BtcLean.Impl.ISA.X86.VerifySequencePoolPaths
import BtcLean.Impl.ISA.X86.VerifySequencePoolInsert
import BtcLean.Impl.ISA.X86.VerifySequencePoolHistory
import BtcLean.Impl.ISA.X86.VerifySequencePoolReader
import BtcLean.Impl.ISA.X86.VerifySequencePoolFirst
import BtcLean.Impl.ISA.X86.VerifySequencePoolAdd
import BtcLean.Impl.ISA.X86.VerifySequencePoolRuntime
import BtcLean.Impl.ISA.X86.VerifySequencePoolMemory
import BtcLean.Impl.ISA.X86.VerifySequencePoolScripts
import BtcLean.Impl.ISA.X86.VerifySequencePoolCaller
import BtcLean.Impl.ISA.X86.VerifySplitBranch
import BtcLean.Impl.ISA.X86.VerifySplitInputs
import BtcLean.Impl.ISA.X86.VerifySplitUnlock
import BtcLean.Impl.ISA.X86.VerifySplitStack
import BtcLean.Impl.ISA.X86.VerifySplitCall
import BtcLean.Impl.ISA.X86.VerifySplitPath
import BtcLean.Impl.ISA.X86.VerifySplitContext
import BtcLean.Impl.ISA.X86.VerifySplitReady
import BtcLean.Impl.ISA.X86.EvalSplitRead
import BtcLean.Impl.ISA.X86.EvalSplitPoint
import BtcLean.Impl.ISA.X86.EvalSplitGrow
import BtcLean.Impl.ISA.X86.EvalSplitRuntime
import BtcLean.Impl.ISA.X86.EvalSplitReturn
import BtcLean.Impl.ISA.X86.VerifySplitDecision
import BtcLean.Impl.ISA.X86.VerifySplitResult
import BtcLean.Impl.ISA.X86.VerifySplitFinish
import BtcLean.Impl.ISA.X86.VerifySplitRuntime
import BtcLean.Impl.ISA.X86.VerifySplitSpend
import BtcLean.Impl.ISA.Core.SplitScript
import BtcLean.Impl.ISA.X86.VerifySplitPoolMemory
import BtcLean.Impl.ISA.X86.VerifySplitPoolScripts
import BtcLean.Impl.ISA.X86.VerifySplitPoolRuntime
import BtcLean.Impl.ISA.X86.VerifySplitPool
import BtcLean.Impl.ISA.X86.VerifyDupPool
import BtcLean.Impl.ISA.X86.VerifyUnlockKeyHash
import BtcLean.Impl.ISA.X86.VerifyUnlockPoolKeyHash
import BtcLean.Impl.ISA.X86.VerifyUnlockPoolCopy
import BtcLean.Impl.ISA.X86.VerifyUnlockPoolHash
import BtcLean.Impl.ISA.X86.VerifyUnlockDigest
import BtcLean.Impl.ISA.X86.VerifyUnlockSha
import BtcLean.Impl.ISA.X86.VerifyUnlockShaConstructor
import BtcLean.Impl.ISA.X86.VerifyUnlockShaWriter
import BtcLean.Impl.ISA.X86.VerifyUnlockShaInitial
import BtcLean.Impl.ISA.X86.VerifyUnlockShaThrough
import BtcLean.Impl.ISA.X86.VerifyUnlockHashReturned
import BtcLean.Impl.ISA.X86.VerifyUnlockHashRemoved
import BtcLean.Impl.ISA.X86.VerifyUnlockHashCopied
import BtcLean.Impl.ISA.X86.VerifyUnlockHashComplete
import BtcLean.Impl.ISA.X86.VerifyUnlockReadCommitment
import BtcLean.Impl.ISA.X86.VerifyUnlockPushCommitment
import BtcLean.Impl.ISA.X86.VerifyUnlockEqualEntry
import BtcLean.Impl.ISA.X86.VerifyUnlockCompare
import BtcLean.Impl.ISA.X86.VerifyUnlockCompared
import BtcLean.Impl.ISA.X86.EvalEqualPopLiteral
import BtcLean.Impl.ISA.X86.EvalEqualPopDigest
import BtcLean.Impl.ISA.X86.VerifyUnlockCompareStack
import BtcLean.Impl.ISA.X86.VerifyUnlockOperandRelease
import BtcLean.Impl.ISA.X86.VerifyUnlockCompareControl
import BtcLean.Impl.ISA.X86.VerifyUnlockOperandPair
import BtcLean.Impl.ISA.X86.VerifyUnlockOperands
import BtcLean.Impl.ISA.X86.VerifyUnlockAfterOperands
import BtcLean.Impl.ISA.X86.EvalEqualSelect
import BtcLean.Impl.ISA.X86.VerifyUnlockBooleanData
import BtcLean.Impl.ISA.X86.VerifyUnlockBoolean
import BtcLean.Impl.ISA.X86.VerifyUnlockCaller
import BtcLean.Impl.ISA.X86.VerifyUnlockCallerStart
import BtcLean.Impl.ISA.X86.VerifyUnlockCallerRead
import BtcLean.Impl.ISA.X86.VerifyUnlockCallerSelect
import BtcLean.Impl.ISA.X86.EvalEqualSize
import BtcLean.Impl.ISA.X86.EvalEqualSlot
import BtcLean.Impl.ISA.X86.VerifyUnlockBooleanRequest
import BtcLean.Impl.ISA.X86.VerifyUnlockBooleanReady
import BtcLean.Impl.ISA.X86.VerifyUnlockBooleanAllocated
import BtcLean.Impl.ISA.X86.EvalEqualPrepare
import BtcLean.Impl.ISA.X86.EvalEqualInline
import BtcLean.Impl.ISA.X86.EvalEqualPublish
import BtcLean.Impl.ISA.X86.VerifyUnlockBooleanCopy
import BtcLean.Impl.ISA.X86.VerifyUnlockBooleanPublish
import BtcLean.Impl.ISA.X86.VerifyUnlockBooleanItem
import BtcLean.Impl.ISA.X86.VerifyUnlockBooleanPlaced
import BtcLean.Impl.ISA.X86.VerifyUnlockBooleanFrame
import BtcLean.Impl.ISA.X86.VerifyUnlockBooleanStack
import BtcLean.Impl.ISA.X86.VerifyUnlockBooleanResult
import BtcLean.Impl.ISA.X86.EvalEqualBranch
import BtcLean.Impl.ISA.X86.VerifyUnlockBooleanBranch
import BtcLean.Impl.ISA.X86.VerifyUnlockBooleanRelease
import BtcLean.Impl.ISA.X86.VerifyUnlockBooleanFailure
import BtcLean.Impl.ISA.X86.VerifyUnlockBooleanExit
import BtcLean.Impl.ISA.X86.VerifyStackNull
import BtcLean.Impl.ISA.X86.VerifyStackBeforeNull
import BtcLean.Impl.ISA.X86.VerifyStackPairNull
import BtcLean.Impl.ISA.X86.VerifyStackReturnNull
import BtcLean.Impl.ISA.X86.VerifyUnlockFailureCleanup
import BtcLean.Impl.ISA.X86.VerifyUnlockFailureReturn
import BtcLean.Impl.ISA.X86.VerifyUnlockReject
import BtcLean.Impl.ISA.X86.EvalEqualPopCall
import BtcLean.Impl.ISA.X86.EvalEqualPopSave
import BtcLean.Impl.ISA.X86.EvalEqualPopEnd
import BtcLean.Impl.ISA.X86.EvalEqualPopMemory
import BtcLean.Impl.ISA.X86.EvalEqualPopDelete
import BtcLean.Impl.ISA.X86.EvalEqualPopStack
import BtcLean.Impl.ISA.X86.EvalEqualPopLimit
import BtcLean.Impl.ISA.X86.VerifyUnlockPopCall
import BtcLean.Impl.ISA.X86.VerifyUnlockPopDelete
import BtcLean.Impl.ISA.X86.VerifyUnlockPopRelease
import BtcLean.Impl.ISA.X86.VerifyUnlockPopFrame
import BtcLean.Impl.ISA.X86.VerifyUnlockPopStorage
import BtcLean.Impl.ISA.X86.VerifyUnlockPopDepth
import BtcLean.Impl.ISA.X86.VerifyUnlockPopMatch
import BtcLean.Impl.ISA.X86.VerifyUnlockSigReads
import BtcLean.Impl.ISA.X86.VerifyUnlockSigFields
import BtcLean.Impl.ISA.X86.VerifyUnlockSigLoop
import BtcLean.Impl.ISA.X86.VerifyUnlockSigRead
import BtcLean.Impl.ISA.X86.VerifyUnlockSigReady
import BtcLean.Impl.ISA.X86.VerifyUnlockSigAt
import BtcLean.Impl.ISA.X86.VerifyUnlockCheckSig
import BtcLean.Impl.ISA.X86.EvalCheckSigStart
import BtcLean.Impl.ISA.X86.EvalCheckSigPrepare
import BtcLean.Impl.ISA.X86.EvalCheckSigInvoke
import BtcLean.Impl.ISA.X86.EvalCheckSigFrame
import BtcLean.Impl.ISA.X86.EvalCheckSigArguments
import BtcLean.Impl.ISA.X86.EvalCheckSigRequest
import BtcLean.Impl.ISA.X86.VerifyUnlockSigMemory
import BtcLean.Impl.ISA.X86.VerifyUnlockSigCall
import BtcLean.Impl.ISA.X86.VerifyUnlockSignature
import BtcLean.Impl.ISA.X86.VerifyUnlockSigInputs
import BtcLean.Impl.ISA.X86.VerifyUnlockSigLiteral
import BtcLean.Impl.ISA.X86.VerifyUnlockSigBound
import BtcLean.Impl.ISA.X86.VerifyUnlockSigReach
import BtcLean.Impl.ISA.RV64.VerifySplitFixtureMemory
import BtcLean.Impl.ISA.RV64.VerifySplitFixtureScripts
import BtcLean.Impl.ISA.RV64.VerifySplitFixture
import BtcLean.Impl.ISA.RV64.VerifyDupFixture
import BtcLean.Impl.ISA.RV64.VerifySplitFixtureStack
import BtcLean.Impl.ISA.X86.VerifySplitPrior
import BtcLean.Impl.ISA.X86.VerifySplitEntry
import BtcLean.Impl.ISA.X86.VerifySequencePool
import BtcLean.Impl.ISA.Core.SequenceWitness
import BtcLean.Impl.ISA.X86.VerifySequencePoolWitnessMemory
import BtcLean.Impl.ISA.X86.VerifySequencePoolWitness
import BtcLean.Impl.ISA.X86.VerifySequenceExample
import BtcLean.Impl.ISA.X86.VerifyStackExcessSpend
import BtcLean.Impl.ISA.X86.VerifyZeroNops
import BtcLean.Impl.ISA.X86.VerifyNumberSuffix
import BtcLean.Impl.ISA.X86.VerifyOverZero
import BtcLean.Impl.ISA.X86.VerifyOverNumber
import BtcLean.Impl.ISA.X86.RepStosq
import BtcLean.Impl.ISA.X86.Movdqa
import BtcLean.Impl.ISA.X86.EvalItemScripts
import BtcLean.Impl.ISA.Spend.EmptyAgreement
import BtcLean.Impl.ISA.Spend.ZeroAgreement
import BtcLean.Impl.ISA.Spend.ZeroNopsAgreement
import BtcLean.Impl.ISA.Spend.NumberSuffixAgreement
import BtcLean.Impl.ISA.Spend.PayloadAgreement
import BtcLean.Impl.ISA.Spend.PairAgreement
import BtcLean.Impl.ISA.Spend.SequenceAgreement
import BtcLean.Impl.ISA.Spend.PushLimitAgreement
import BtcLean.Impl.ISA.Spend.PushSequenceBtcd
import BtcLean.Impl.ISA.Spend.PushLimitBtcd
import BtcLean.Impl.ISA.RV64.EngineWitnessPushReadback
import BtcLean.Impl.ISA.RV64.EngineWitnessSequenceWitMemory
import BtcLean.Impl.ISA.RV64.EngineWitnessSequenceWitSetup
import BtcLean.Impl.ISA.RV64.EngineWitnessSequenceWitCalls
import BtcLean.Impl.ISA.RV64.EngineWitnessSequenceWitEntry
import BtcLean.Impl.ISA.RV64.EngineWitnessSequenceWit
import BtcLean.Impl.ISA.RV64.EngineWitnessSequenceLimit
import BtcLean.Impl.ISA.RV64.EngineWitnessSplitMemory
import BtcLean.Impl.ISA.RV64.EngineWitnessSplitSetup
import BtcLean.Impl.ISA.RV64.EngineWitnessSplit
import BtcLean.Impl.ISA.RV64.ExecuteMemEqual
import BtcLean.Impl.ISA.Spend.KeyHashRejectRV64
import BtcLean.Impl.ISA.RV64.ExecuteCheckSigEnter
import BtcLean.Impl.ISA.RV64.EngineWitnessCheckSigStack
import BtcLean.Impl.ISA.RV64.EngineWitnessCheckSigPop
import BtcLean.Impl.ISA.RV64.EngineWitnessCheckSigKey
import BtcLean.Impl.ISA.RV64.EngineWitnessCheckSigSignature
import BtcLean.Impl.ISA.RV64.EngineWitnessCheckSigKept
import BtcLean.Impl.ISA.RV64.ExecuteCheckSigSave
import BtcLean.Impl.ISA.RV64.ExecuteCheckSigClear
import BtcLean.Impl.ISA.RV64.ExecuteCheckSigLoop
import BtcLean.Impl.ISA.RV64.ExecuteCheckSigBase
import BtcLean.Impl.ISA.RV64.EngineWitnessCheckSigLegacy
import BtcLean.Impl.ISA.RV64.EngineWitnessCheckSigPrepare
import BtcLean.Impl.ISA.RV64.EngineWitnessCheckSigBase
import BtcLean.Impl.ISA.RV64.EngineWitnessVerifierLayout
import BtcLean.Impl.ISA.RV64.EngineWitnessVerifierWords
import BtcLean.Impl.ISA.RV64.EngineWitnessVerifierScripts
import BtcLean.Impl.ISA.RV64.ExecuteVerifierEnter
import BtcLean.Impl.ISA.RV64.ExecuteVerifierCall
import BtcLean.Impl.ISA.RV64.ExecuteParserEnter
import BtcLean.Impl.ISA.RV64.ExecuteParserCall
import BtcLean.Impl.ISA.RV64.ExecuteParserSaved
import BtcLean.Impl.ISA.RV64.EngineWitnessParserPath
import BtcLean.Impl.ISA.RV64.EngineWitnessParserInputs
import BtcLean.Impl.ISA.RV64.ExecuteEncodingSave
import BtcLean.Impl.ISA.RV64.ExecuteEncodingSpills
import BtcLean.Impl.ISA.RV64.ExecuteEncodingLink
import BtcLean.Impl.ISA.RV64.ExecuteEncodingCall
import BtcLean.Impl.ISA.RV64.ExecuteEncodingFrame
import BtcLean.Impl.ISA.RV64.EngineWitnessEncodingRead
import BtcLean.Impl.ISA.RV64.ExecutePolicyStart
import BtcLean.Impl.ISA.RV64.ExecutePolicyMasks
import BtcLean.Impl.ISA.RV64.ExecutePolicyReturn
import BtcLean.Impl.ISA.RV64.ExecutePolicyLinks
import BtcLean.Impl.ISA.RV64.EngineWitnessPolicyFrame
import BtcLean.Impl.ISA.RV64.EngineWitnessPolicyState
import BtcLean.Impl.ISA.RV64.EngineWitnessPolicyPath
import BtcLean.Impl.ISA.RV64.EngineWitnessVerifierKey
import BtcLean.Impl.ISA.RV64.EngineWitnessVerifierEncoding
import BtcLean.Impl.ISA.RV64.EngineWitnessVerifierParser
import BtcLean.Impl.ISA.RV64.EngineWitnessVerifierReceiver
import BtcLean.Impl.ISA.RV64.EngineWitnessVerifierTransaction
import BtcLean.Impl.ISA.RV64.EngineWitnessBaseVerifier
import BtcLean.Impl.ISA.RV64.EngineWitnessCheckSigPopped
import BtcLean.Impl.ISA.RV64.EngineWitnessCheckSigLoaded
import BtcLean.Impl.ISA.RV64.EngineWitnessCheckSigDispatch
import BtcLean.Impl.ISA.RV64.EngineWitnessEqualFinished
import BtcLean.Impl.ISA.RV64.EngineWitnessEqualVerified
import BtcLean.Impl.ISA.RV64.EngineWitnessEqualDecision
import BtcLean.Impl.ISA.RV64.EngineWitnessEqualPlaced
import BtcLean.Impl.ISA.RV64.EngineWitnessEqualCompared
import BtcLean.Impl.ISA.RV64.EngineWitnessEqualLoaded
import BtcLean.Impl.ISA.RV64.EngineWitnessEqualDispatch
import BtcLean.Impl.ISA.RV64.EngineWitnessKeyHashPushed
import BtcLean.Impl.ISA.RV64.EngineWitnessLock
import BtcLean.Impl.ISA.RV64.EngineWitnessLockedEqual
import BtcLean.Impl.ISA.RV64.EngineWitnessLockedCheckSig
import BtcLean.Impl.ISA.RV64.EngineWitnessLockedVerifier
import BtcLean.Impl.ISA.RV64.EngineWitnessLockedHash
import BtcLean.Impl.ISA.RV64.EngineWitnessHashStep
import BtcLean.Impl.ISA.RV64.EngineWitnessHashPublished
import BtcLean.Impl.ISA.RV64.EngineWitnessHashResult
import BtcLean.Impl.ISA.RV64.EngineWitnessSumResult
import BtcLean.Impl.ISA.RV64.EngineWitnessWriteResult
import BtcLean.Impl.ISA.RV64.EngineWitnessRipemdEntry
import BtcLean.Impl.ISA.RV64.EngineWitnessRipemd
import BtcLean.Impl.ISA.RV64.EngineWitnessShaResult
import BtcLean.Impl.ISA.RV64.EngineWitnessShaEntry
import BtcLean.Impl.ISA.RV64.EngineWitnessDigestEntry
import BtcLean.Impl.ISA.RV64.EngineWitnessHashRequest
import BtcLean.Impl.ISA.RV64.EngineWitnessHashMapped
import BtcLean.Impl.ISA.RV64.EngineWitnessKeyHashDispatch
import BtcLean.Impl.ISA.RV64.EngineWitnessKeyHash
import BtcLean.Impl.ISA.RV64.EngineWitnessDup
import BtcLean.Impl.ISA.X86.EngineWitnessPushReadback
import BtcLean.Impl.ISA.X86.EngineWitnessSequenceWitMemory
import BtcLean.Impl.ISA.X86.EngineWitnessSequenceWitSetup
import BtcLean.Impl.ISA.X86.EngineWitnessSequenceWitCalls
import BtcLean.Impl.ISA.X86.EngineWitnessSequenceWitEntry
import BtcLean.Impl.ISA.X86.EngineWitnessSequenceWit
import BtcLean.Impl.ISA.X86.EngineWitnessSequenceLimit
import BtcLean.Impl.ISA.X86.EngineWitnessSplitMemory
import BtcLean.Impl.ISA.X86.EngineWitnessSplitSetup
import BtcLean.Impl.ISA.X86.EngineWitnessDigestFinish
import BtcLean.Impl.ISA.X86.EngineWitnessHashRequest
import BtcLean.Impl.ISA.X86.EngineWitnessHashMapped
import BtcLean.Impl.ISA.X86.EngineWitnessShaResult
import BtcLean.Impl.ISA.X86.EngineWitnessShaEntry
import BtcLean.Impl.ISA.X86.EngineWitnessRipemd
import BtcLean.Impl.ISA.X86.EngineWitnessRipemdEntry
import BtcLean.Impl.ISA.X86.EngineWitnessWriteResult
import BtcLean.Impl.ISA.X86.EngineWitnessSumResult
import BtcLean.Impl.ISA.X86.EngineWitnessHashReturned
import BtcLean.Impl.ISA.X86.EngineWitnessHashPublished
import BtcLean.Impl.ISA.X86.EngineWitnessHashStep
import BtcLean.Impl.ISA.X86.EngineWitnessHashReady
import BtcLean.Impl.ISA.X86.EngineWitnessKeyHashPushed
import BtcLean.Impl.ISA.X86.ExecuteEqualCheck
import BtcLean.Impl.ISA.X86.ExecuteMemEqual
import BtcLean.Impl.ISA.X86.EngineWitnessEqual
import BtcLean.Impl.ISA.X86.EngineWitnessEqualDispatch
import BtcLean.Impl.ISA.X86.EngineWitnessEqualCompared
import BtcLean.Impl.ISA.X86.EngineWitnessEqualPlaced
import BtcLean.Impl.ISA.X86.BtReg
import BtcLean.Impl.ISA.X86.Cmove
import BtcLean.Impl.ISA.X86.PushFrame
import BtcLean.Impl.ISA.X86.EngineWitnessEqualTested
import BtcLean.Impl.ISA.X86.EngineWitnessEqualDecision
import BtcLean.Impl.ISA.X86.EngineWitnessEqualVerified
import BtcLean.Impl.ISA.X86.EngineWitnessEqualFinished
import BtcLean.Impl.ISA.X86.EngineWitnessCheckSigDispatch
import BtcLean.Impl.ISA.X86.EngineWitnessCheckSigLoaded
import BtcLean.Impl.ISA.X86.EngineWitnessCheckSigPopped
import BtcLean.Impl.ISA.X86.EngineWitnessInstalled
import BtcLean.Impl.ISA.X86.EngineWitnessInstalledHash
import BtcLean.Impl.ISA.X86.ExecuteCheckSigEnter
import BtcLean.Impl.ISA.X86.EngineWitnessInstalledEqual
import BtcLean.Impl.ISA.X86.EngineWitnessBaseVerifier
import BtcLean.Impl.ISA.X86.EngineWitnessVerifierTransaction
import BtcLean.Impl.ISA.X86.ExecuteBasePath
import BtcLean.Impl.ISA.X86.EngineWitnessVerifierParser
import BtcLean.Impl.ISA.X86.EngineWitnessVerifierEncoding
import BtcLean.Impl.ISA.X86.EngineWitnessVerifierKey
import BtcLean.Impl.ISA.X86.EngineWitnessVerifierParsed
import BtcLean.Impl.ISA.X86.EngineWitnessVerifierReturned
import BtcLean.Impl.ISA.X86.EngineWitnessHashCall
import BtcLean.Impl.ISA.X86.EngineWitnessKeyHash
import BtcLean.Impl.ISA.X86.EngineWitnessDup
import BtcLean.Impl.ISA.X86.EngineWitnessSplit
import BtcLean.Impl.ISA.Spend.SequenceFixture
import BtcLean.Impl.ISA.Spend.TxOverlay
import BtcLean.Impl.ISA.Spend.TxSubset
import BtcLean.Impl.ISA.Spend.TxInstalled
import BtcLean.Impl.ISA.Spend.TxStorage
import BtcLean.Impl.ISA.Spend.TxLayout
import BtcLean.Impl.ISA.Spend.TxGaps
import BtcLean.Impl.ISA.Spend.TxAccess
import BtcLean.Impl.ISA.Spend.TxSelected
import BtcLean.Impl.ISA.Spend.TxView
import BtcLean.Impl.ISA.Spend.TxEntries
import BtcLean.Impl.ISA.Spend.TxBodyAt
import BtcLean.Impl.ISA.Spend.TxFixture
import BtcLean.Impl.ISA.Spend.SplitFixture
import BtcLean.Impl.ISA.Spend.SequenceWitnessFields
import BtcLean.Impl.ISA.Spend.SequenceWitnessBound
import BtcLean.Impl.ISA.Spend.SequenceBound
import BtcLean.Impl.ISA.Spend.PushWitness
import BtcLean.Impl.ISA.Spend.SequenceBoundary
import BtcLean.Impl.ISA.Spend.SequenceWitnessFour
import BtcLean.Impl.ISA.Spend.TxRecord
import BtcLean.Impl.ISA.Spend.TxRecordArray
import BtcLean.Impl.ISA.Spend.TxLimits
import BtcLean.Impl.ISA.Spend.SplitPush
import BtcLean.Impl.ISA.Spend.SequenceFour
import BtcLean.Impl.ISA.Spend.SequenceSpends
import BtcLean.Impl.ISA.Spend.SplitFour
import BtcLean.Impl.ISA.Spend.SplitBoundary
import BtcLean.Impl.ISA.Spend.DupSpends
import BtcLean.Impl.ISA.Spend.DupFour
import BtcLean.Impl.ISA.Spend.DupBoundary
import BtcLean.Impl.ISA.RipemdReply
import BtcLean.Impl.ISA.DigestEqual
import BtcLean.Impl.ISA.Core.Memcmp
import BtcLean.Impl.ISA.Core.ShaState
import BtcLean.Impl.ISA.Core.RipemdFinalize
import BtcLean.Impl.ISA.ShaReply
import BtcLean.Impl.ISA.Core.ShaFinalize
import BtcLean.Impl.ISA.Digest
import BtcLean.Impl.ISA.VerifyMessage
import BtcLean.Impl.ISA.TrueInfo
import BtcLean.Impl.ISA.Spend.KeyHashComparisons
import BtcLean.Impl.ISA.Spend.KeyHashRejections
import BtcLean.Impl.ISA.Spend.KeyHashVerdict
import BtcLean.Impl.ISA.Spend.KeyHashSignatures
import BtcLean.Impl.ISA.Spend.KeyHashBoundary
import BtcLean.Impl.ISA.Spend.KeyHashDigest
import BtcLean.Impl.ISA.Spend.KeyHashResults
import BtcLean.Impl.ISA.Spend.KeyHashRejectX86
import BtcLean.Impl.ISA.Spend.KeyHashStacks
import BtcLean.Impl.ISA.Spend.SplitSpends
import BtcLean.Impl.ISA.Spend.PairWitness
import BtcLean.Impl.ISA.Spend.SequenceWitness
import BtcLean.Impl.ISA.Spend.ZeroOverLimitAgreement
import BtcLean.Impl.ISA.Spend.NumberOverLimitAgreement
import BtcLean.Impl.ISA.Spend.NumberSuffixUnexpected
import BtcLean.Impl.ISA.Spend.NumberSuffixAbsent
import BtcLean.Impl.ISA.Spend.PositiveAgreement
import BtcLean.Impl.ISA.Spend.PositiveWitness
import BtcLean.Impl.ISA.RV64.CoreFinality
import BtcLean.Impl.ISA.RV64.GetOp
import BtcLean.Impl.ISA.RV64.GetOpEntry
import BtcLean.Impl.ISA.RV64.GetOpOne
import BtcLean.Impl.ISA.RV64.GetOpChecked
import BtcLean.Impl.ISA.RV64.GetOpNull
import BtcLean.Impl.ISA.RV64.SigOps
import BtcLean.Impl.ISA.RV64.GetOpAlloc
import BtcLean.Impl.ISA.RV64.GetOpClear
import BtcLean.Impl.ISA.RV64.GetOpCopy
import BtcLean.Impl.ISA.RV64.GetOpCapacity
import BtcLean.Impl.ISA.RV64.GetOpReuse
import BtcLean.Impl.ISA.RV64.GetOpRoom
import BtcLean.Impl.ISA.RV64.GetOpVector
import BtcLean.Impl.ISA.RV64.GetOpFresh
import BtcLean.Impl.ISA.RV64.GetOpInstall
import BtcLean.Impl.ISA.RV64.GetOpGrow
import BtcLean.Impl.ISA.RV64.GetOpRelease
import BtcLean.Impl.ISA.RV64.GetOpGrowth
import BtcLean.Impl.ISA.RV64.GetOpCheckedGrowth
import BtcLean.Impl.ISA.RV64.GetOpExpand
import BtcLean.Impl.ISA.RV64.GetOpResult
import BtcLean.Impl.ISA.RV64.GetOpCheckedResult
import BtcLean.Impl.ISA.X86.Finality
import BtcLean.Impl.ISA.X86.CoreFinality
import BtcLean.Impl.ISA.X86.GetOp
import BtcLean.Impl.ISA.X86.GetOpOne
import BtcLean.Impl.ISA.X86.GetOpChecked
import BtcLean.Impl.ISA.X86.GetOpNull
import BtcLean.Impl.ISA.X86.SigOps
import BtcLean.Impl.ISA.X86.GetOpAlloc
import BtcLean.Impl.ISA.X86.GetOpClear
import BtcLean.Impl.ISA.X86.GetOpCopy
import BtcLean.Impl.ISA.X86.GetOpCapacity
import BtcLean.Impl.ISA.X86.GetOpReuse
import BtcLean.Impl.ISA.X86.GetOpRoom
import BtcLean.Impl.ISA.X86.GetOpVector
import BtcLean.Impl.ISA.X86.GetOpFresh
import BtcLean.Impl.ISA.X86.GetOpInstall
import BtcLean.Impl.ISA.X86.GetOpGrow
import BtcLean.Impl.ISA.X86.GetOpRelease
import BtcLean.Impl.ISA.X86.GetOpGrowth
import BtcLean.Impl.ISA.X86.GetOpExpand
import BtcLean.Impl.ISA.X86.GetOpResult
import BtcLean.Impl.ISA.X86.GetOpCheckedResult
import BtcLean.Impl.ISA.RV64.Tokenizer
import BtcLean.Impl.ISA.RV64.OneByte
import BtcLean.Impl.ISA.X86.OneByte
import BtcLean.Impl.ISA.RV64.Push
import BtcLean.Impl.ISA.X86.Push
import BtcLean.Impl.ISA.RV64.Success
import BtcLean.Impl.ISA.X86.Success
import BtcLean.Impl.ISA.RV64.Failure
import BtcLean.Impl.ISA.X86.Failure
import BtcLean.Impl.ISA.RV64.ScanEntry
import BtcLean.Impl.ISA.X86.ScanEntry
import BtcLean.Impl.ISA.RV64.ScanResult
import BtcLean.Impl.ISA.RV64.ScanChecked
import BtcLean.Impl.ISA.RV64.ScanRejected
import BtcLean.Impl.ISA.RV64.PushOnly
import BtcLean.Impl.ISA.RV64.PushOnlyFailed
import BtcLean.Impl.ISA.X86.ScanResult
import BtcLean.Impl.ISA.RV64.Reserve
import BtcLean.Impl.ISA.X86.Reserve
import BtcLean.Impl.ISA.RV64.Flush
import BtcLean.Impl.ISA.X86.Flush
import BtcLean.Impl.ISA.RV64.Reload
import BtcLean.Impl.ISA.X86.Reload
import BtcLean.Impl.ISA.RV64.Retry
import BtcLean.Impl.ISA.X86.Retry
import BtcLean.Impl.ISA.RV64.Flushed
import BtcLean.Impl.ISA.X86.Flushed
import BtcLean.Impl.ISA.RV64.BarrierResult
import BtcLean.Impl.ISA.X86.BarrierResult
import BtcLean.Impl.ISA.RV64.Three
import BtcLean.Impl.ISA.X86.Three
import BtcLean.Impl.ISA.RV64.EnabledOne
import BtcLean.Impl.ISA.X86.EnabledOne
import BtcLean.Impl.ISA.RV64.LogPair
import BtcLean.Impl.ISA.X86.LogPair
import BtcLean.Impl.ISA.RV64.EnabledFailure
import BtcLean.Impl.ISA.RV64.EnabledPush
import BtcLean.Impl.ISA.RV64.EnabledResult
import BtcLean.Impl.ISA.X86.EnabledFailure
import BtcLean.Impl.ISA.X86.EnabledPush
import BtcLean.Impl.ISA.X86.EnabledResult
import Lean

/-!
  # Check the proof dependencies of the linked replays

  The original proofs and the block proofs share contracts and trace
  composition lemmas. Inspect the elaborated dependencies, including types.
  Use the original results as controls for the two manual step rules.
-/

open Lean BtcLean.Impl
open BtcLean.Impl.Btcd.RiscV

-- Each proof starts with an empty visited set. Only the direct children
-- of a declaration are shared across proofs in this fixed environment.
private abbrev Graph := Std.HashMap Name (Array Name)

private partial def visit (env : Environment) (n : Name) :
    StateM (Std.HashSet Name × Graph) Unit := do
  if (← get).1.contains n then return
  modify fun (seen, edges) => (seen.insert n, edges)
  let children ← match (← get).2[n]? with
    | some children => pure children
    | none => do
      let children := match env.find? n with
        | some c => c.getUsedConstantsAsSet.toArray
        | none => #[]
      modify fun (seen, edges) => (seen, edges.insert n children)
      pure children
  for child in children do visit env child

-- Compile the service and helper checks separately from the path loop.
-- Neither pass shares a visited set between roots.
set_option maxHeartbeats 800000 in
set_option maxRecDepth 2048 in
run_cmd do
  let env ← getEnv
  let deps := fun n => ((visit env n).run ({}, {})).2.1
  for (entry, general) in [
      (``ISA.RV64.Eval.Payload.Sequence.Inherited.read, ``ISA.RV64.Eval.Payload.Sequence.Inherited.afterRead),
      (``ISA.RV64.Eval.Payload.Sequence.Position.growth, ``ISA.RV64.Eval.Payload.Sequence.Context.growthAt),
      (``ISA.RV64.Eval.handlerAtWithCursor, ``ISA.RV64.Eval.handlerAtWithState),
      (``ISA.RV64.Eval.handlerAt, ``ISA.RV64.Eval.handlerAtWithCursor),
      (``ISA.RV64.Eval.Dup.enter, ``ISA.RV64.Eval.handlerAtWithCursor),
      (``ISA.RV64.Eval.Payload.Sequence.Current.insert,
        ``ISA.RV64.Eval.Payload.Sequence.Position.insert),
      (``ISA.RV64.Eval.Payload.Sequence.Current.full,
        ``ISA.RV64.Eval.Payload.Sequence.Position.full),
      (``ISA.RV64.Eval.Payload.Sequence.Current.spare,
        ``ISA.RV64.Eval.Payload.Sequence.Position.spare),
      (``ISA.RV64.Eval.Payload.Sequence.allowSpills,
        ``ISA.RV64.Eval.Payload.Sequence.allowSpillsAt),
      (``ISA.RV64.Eval.Payload.Sequence.advance,
        ``ISA.RV64.Eval.Payload.Sequence.advanceAt),
      (``ISA.RV64.Eval.Payload.Sequence.Stable.afterInsert,
        ``ISA.RV64.Eval.Payload.Sequence.Stable.insertAt),
      (``ISA.RV64.Eval.Payload.Sequence.finish,
        ``ISA.RV64.Eval.Payload.Sequence.finishAt),
      (``ISA.RV64.Eval.Payload.Sequence.Position.returned,
        ``ISA.RV64.Eval.Payload.Sequence.Store.success),
      (``ISA.RV64.Verify.PairTables.after, ``ISA.RV64.Verify.PairTables.afterAt),
      (``ISA.RV64.Verify.PairLibrary.after, ``ISA.RV64.Verify.PairLibrary.afterAt),
      (``ISA.RV64.Verify.setupSequence, ``ISA.RV64.Verify.setupSequenceAt),
      (``ISA.RV64.Verify.sequenceStack, ``ISA.RV64.Verify.sequenceStackAt),
      (``ISA.RV64.Verify.Pushed.unlock, ``ISA.RV64.Verify.unlockFrame),
      (``ISA.RV64.Verify.SplitGaps.resume, ``ISA.RV64.Verify.SplitGaps.resumeToken),
      (``ISA.RV64.Eval.Payload.Sequence.Current.returned,
        ``ISA.RV64.Eval.Payload.Sequence.Position.returned)] do
    unless (env.find? entry).get!.getUsedConstantsAsSet.contains general do
      throwError "{entry} missing direct edge to {general}"
  let poolDeps := deps ``ISA.RV64.VerifySequencePool.excess
  for part in [``ISA.RV64.VerifySequencePool.runtime, ``ISA.RV64.VerifySequencePool.pending,
      ``ISA.RV64.VerifySequencePool.reached, ``ISA.RV64.VerifySequencePool.place,
      ``ISA.RV64.VerifySequencePool.first, ``ISA.RV64.VerifySequencePool.full,
      ``ISA.RV64.VerifySequencePool.spare, ``ISA.RV64.VerifySequencePool.insertion,
      ``ISA.RV64.VerifySequencePool.initial, ``ISA.RV64.VerifySequencePool.readerRuntime,
      ``ISA.RV64.VerifySequencePool.allocator, ``ISA.RV64.VerifySequencePool.nextReader,
      ``ISA.RV64.VerifySequencePool.releases, ``ISA.RV64.VerifySequencePool.atDelete,
      ``ISA.RV64.VerifySequencePool.readerRelease, ``ISA.RV64.VerifySequencePool.read,
      ``ISA.RV64.VerifySequencePool.readerAddress, ``ISA.RV64.VerifySequencePool.headerAddress,
      ``ISA.RV64.VerifySequencePool.dataAddress, ``ISA.RV64.VerifySequencePool.headerReply,
      ``ISA.RV64.VerifySequencePool.dataReply, ``ISA.RV64.VerifySequencePool.given,
      ``ISA.RV64.VerifySequencePool.given_abi, ``ISA.RV64.VerifySequencePool.unchanged,
      ``ISA.RV64.VerifySequencePool.privateTag, ``ISA.RV64.VerifySequencePool.moves,
      ``ISA.RV64.VerifySequencePool.moved, ``ISA.Core.SequencePool.Earlier.append,
      ``ISA.Core.SequencePool.Low.firstHeader, ``ISA.Core.SequencePool.Low.firstPayload,
      ``ISA.Core.SequencePool.Earlier.growth, ``ISA.Core.SequencePool.reader_fresh,
      ``ISA.Core.SequencePool.Reserved.payloadFresh, ``ISA.Core.SequencePool.space] do
    unless poolDeps.contains part do throwError "The RV64 pool proof omits {part}"
  let entry := ``ISA.RV64.VerifySequencePool.unlockHeap
  let direct := (env.find? entry).get!.getUsedConstantsAsSet
  let used := deps entry
  for part in [``ISA.RV64.VerifySequencePool.readerRuntime,
      ``ISA.RV64.VerifySequencePool.initial,
      ``ISA.RV64.VerifySequencePool.releases] do
    unless direct.contains part do throwError "{entry} missing direct edge to {part}"
  for part in [``ISA.RV64.VerifySequencePool.allocator,
      ``ISA.RV64.VerifySequencePool.readerAddress,
      ``ISA.RV64.VerifySequencePool.headerReply,
      ``ISA.RV64.VerifySequencePool.dataReply,
      ``ISA.RV64.VerifySequencePool.atDelete] do
    unless used.contains part do throwError "{entry} omits {part}"
  for (caller, parts) in [
      (``ISA.RV64.VerifySequencePool.insertionAt,
        [``ISA.RV64.VerifySequencePool.growAt]),
      (``ISA.RV64.VerifySequencePool.growAt,
        [``ISA.RV64.VerifySequencePool.largerAddress,
         ``ISA.RV64.VerifySequencePool.headerReply,
         ``ISA.RV64.VerifySequencePool.dataReply,
         ``ISA.RV64.VerifySequencePool.atDelete,
         ``ISA.Core.SequencePool.Earlier.growth]),
      (``ISA.RV64.VerifySequencePool.dupRuntime,
        [``ISA.RV64.VerifySequencePool.dupAllocate,
         ``ISA.RV64.VerifySequencePool.dupAppend,
         ``ISA.RV64.VerifySequencePool.moves,
         ``ISA.RV64.VerifySequencePool.dupReleases]),
      (``ISA.RV64.VerifySequencePool.dupAllocate,
        [``ISA.RV64.VerifySequencePool.dupReply,
         ``ISA.RV64.VerifySequencePool.inherited,
         ``ISA.RV64.VerifyPairExample.allocated,
         ``ISA.Core.SequencePool.reader_fresh]),
      (``ISA.RV64.VerifySequencePool.dupAddress,
        [``ISA.RV64.VerifySequencePool.dupReply]),
      (``ISA.RV64.VerifySequencePool.dupAppend,
        [``ISA.RV64.VerifySequencePool.growAt,
         ``ISA.RV64.VerifySequencePool.inherited,
         ``ISA.RV64.VerifySequencePool.dupAddress,
         ``ISA.RV64.VerifySequencePool.moves]),
      (``ISA.RV64.VerifySequencePool.dupReleases,
        [``ISA.RV64.VerifySequencePool.atDelete]),
      (``ISA.RV64.VerifySplitFixture.dispatch,
        [``ISA.RV64.EngineWitness.Segment.mapped, ``ISA.Core.SplitScript.frame,
         ``ISA.RV64.VerifySplitFixture.dupTable]),
      (``ISA.RV64.VerifySplitFixture.dupTable,
        [``ISA.RV64.EngineWitness.Segment.mapped,
         ``ISA.Core.SplitScript.frame]),
      (``ISA.RV64.Verify.DupTable.after,
        [``ISA.RV64.Verify.Protected.mapped,
         ``ISA.RV64.Verify.Fields.outside])] do
    let direct := (env.find? caller).get!.getUsedConstantsAsSet
    for part in parts do
      unless direct.contains part do throwError "{caller} missing direct edge to {part}"
  let dup := deps ``ISA.RV64.VerifySequencePool.dupRuntime
  for part in [``ISA.RV64.VerifySequencePool.first,
      ``ISA.RV64.VerifySequencePool.dupReply,
      ``ISA.RV64.VerifySequencePool.given_abi,
      ``ISA.RV64.VerifySequencePool.moved,
      ``ISA.RV64.VerifySequencePool.unchanged,
      ``ISA.Core.SequencePool.Earlier.belowReader,
      ``ISA.Core.SequencePool.Earlier.growth,
      ``ISA.Core.SequencePool.reader_fresh,
      ``ISA.RV64.VerifySequencePool.atDelete] do
    unless dup.contains part do throwError "The concrete RV64 OP_DUP service omits {part}"
  for part in [``ISA.RV64.VerifySequencePool.insertionAt,
      ``ISA.RV64.VerifySequencePool.splitRuntime,
      ``ISA.RV64.VerifySequencePool.readerAddress] do
    if dup.contains part then throwError "OP_DUP service wrongly takes the push path {part}"
  let entry := ``ISA.RV64.VerifySequencePool.splitRuntime
  let direct := (env.find? entry).get!.getUsedConstantsAsSet
  let used := deps entry
  for part in [``ISA.RV64.VerifySequencePool.inherited,
      ``ISA.RV64.VerifySequencePool.allocator,
      ``ISA.RV64.VerifySequencePool.readerAddress,
      ``ISA.RV64.VerifySequencePool.insertionAt,
      ``ISA.RV64.VerifySequencePool.releases] do
    unless direct.contains part do throwError "{entry} missing direct edge to {part}"
  for part in [``ISA.RV64.VerifySequencePool.first,
      ``ISA.RV64.VerifySequencePool.headerAddress,
      ``ISA.RV64.VerifySequencePool.dataAddress,
      ``ISA.RV64.VerifySequencePool.moves,
      ``ISA.RV64.VerifySequencePool.dataReply,
      ``ISA.RV64.VerifySequencePool.atDelete,
      ``ISA.Core.SequencePool.Earlier.growth,
      ``ISA.Core.SequencePool.Earlier.belowReader,
      ``ISA.Core.SequencePool.reader_fresh] do
    unless used.contains part do throwError "{entry} omits {part}"
  let entry := ``ISA.RV64.VerifySequencePool.insertion
  let direct := (env.find? entry).get!.getUsedConstantsAsSet
  let used := deps entry
  for part in [``ISA.RV64.VerifySequencePool.insertionAt] do
    unless direct.contains part do throwError "{entry} missing direct edge to {part}"
  for part in [``ISA.RV64.VerifySequencePool.moves,
      ``ISA.RV64.VerifySequencePool.atDelete,
      ``ISA.RV64.VerifySequencePool.dataReply,
      ``ISA.RV64.VerifySequencePool.largerAddress] do
    unless used.contains part do throwError "{entry} omits {part}"
  let entryDeps := deps ``ISA.RV64.VerifySequenceFixture.entryLimit
  for part in [``ISA.Core.SequenceScript.readSize, ``ISA.Core.SequenceScript.script,
      ``ISA.RV64.VerifySequenceFixture.entry, ``ISA.RV64.VerifySequenceFixture.releases,
      ``ISA.RV64.VerifySequenceFixture.loaded, ``ISA.RV64.VerifySequenceFixture.locking,
      ``ISA.RV64.VerifySequenceFixture.tables, ``ISA.RV64.VerifySequenceFixture.library,
      ``ISA.RV64.VerifySequencePool.excess, ``ISA.RV64.VerifySequencePool.runtime,
      ``ISA.RV64.VerifySequencePool.fills, ``ISA.RV64.VerifySequencePool.atDelete] do
    unless entryDeps.contains part do throwError "The RV64 entry proof omits {part}"
  for (root, required) in [
      (``ISA.RV64.VerifySplitFixture.body,
        [``ISA.RV64.VerifySequenceFixture.kept, ``ISA.RV64.VerifyWitness.away,
         ``ISA.RV64.VerifySequenceFixture.outside]),
      (``ISA.RV64.VerifySplitFixture.stub,
        [``ISA.RV64.VerifySequenceFixture.kept, ``ISA.RV64.VerifyWitness.away,
         ``ISA.RV64.VerifySequenceFixture.outside]),
      (``ISA.RV64.VerifySplitFixture.loaded,
        [``ISA.RV64.VerifySequenceFixture.loaded, ``ISA.Core.SplitScript.frame,
         ``ISA.Core.SplitScript.apart]),
      (``ISA.RV64.VerifySplitFixture.environment,
        [``ISA.RV64.VerifySequenceFixture.environment, ``ISA.Core.SplitScript.frame]),
      (``ISA.RV64.VerifySplitFixture.ready,
        [``ISA.RV64.VerifySequenceFixture.ready, ``ISA.Core.SplitScript.frame]),
      (``ISA.RV64.VerifySplitFixture.sigRangeInPage,
        [``ISA.RV64.VerifySequenceFixture.kept, ``ISA.RV64.VerifySequenceFixture.readable,
         ``ISA.RV64.VerifyWitness.away]),
      (``ISA.RV64.VerifySplitFixture.unlockingInPage,
        [``ISA.Core.SplitScript.scriptsInPage, ``ISA.RV64.VerifySplitFixture.locking]),
      (``ISA.RV64.VerifySplitFixture.sigRange,
        [``ISA.RV64.VerifySequenceFixture.kept, ``ISA.RV64.VerifySequenceFixture.readable,
         ``ISA.RV64.VerifyWitness.away]),
      (``ISA.RV64.VerifySplitFixture.locking,
        [``ISA.RV64.VerifySequenceFixture.locking, ``ISA.Core.SplitScript.frame,
         ``ISA.Core.Storage.after, ``ISA.Core.ScriptRange.after]),
      (``ISA.RV64.VerifySplitFixture.unlocking,
        [``ISA.Core.SplitScript.scripts, ``ISA.RV64.VerifySplitFixture.locking]),
      (``ISA.RV64.VerifySplitFixture.suffix,
        [``ISA.RV64.VerifySequenceFixture.suffix, ``ISA.Core.SplitScript.frame]),
      (``ISA.RV64.VerifySplitFixture.legacy,
        [``ISA.RV64.VerifySplitFixture.stub, ``ISA.RV64.VerifySplitFixture.suffix,
         ``ISA.RV64.VerifyWitness.away]),
      (``ISA.RV64.VerifySplitFixture.copy,
        [``ISA.RV64.VerifySequenceFixture.copy, ``ISA.RV64.VerifySplitFixture.suffix,
         ``ISA.Core.SplitScript.frame]),
      (``ISA.RV64.VerifySplitFixture.tables,
        [``ISA.RV64.VerifySequenceFixture.tables, ``ISA.Core.SplitScript.frame]),
      (``ISA.RV64.VerifySplitFixture.library,
        [``ISA.RV64.VerifySequenceFixture.library, ``ISA.Core.SplitScript.frame]),
      (``ISA.RV64.VerifySplitFixture.pushLibrary,
        [``ISA.RV64.VerifySplitFixture.library, ``ISA.RV64.VerifySequencePool.moves])] do
    let direct := (env.find? root).get!.getUsedConstantsAsSet
    for part in required do
      unless direct.contains part do throwError "{root} missing direct edge to {part}"
  for root in [``ISA.X86.Verify.SequencePool.entry, ``ISA.X86.Verify.SequencePool.entryLimit] do
    let used := deps root
    for part in [``ISA.X86.Verify.SequencePool.runtime, ``ISA.X86.Verify.SequencePool.history,
        ``ISA.X86.Verify.SequencePool.Layout.insert, ``ISA.X86.Verify.SequencePool.Supply.added,
        ``ISA.X86.Verify.SequencePool.Supply.grew, ``ISA.X86.Verify.SequencePool.headerAt,
        ``ISA.X86.Verify.SequencePool.payloadAt, ``ISA.X86.Verify.SequencePool.deleteAt,
        ``ISA.X86.Verify.SequencePool.Supply.allocations, ``ISA.X86.Verify.SequencePool.library,
        ``ISA.X86.Verify.SequencePool.privateTag, ``ISA.X86.Verify.SequencePool.stackReleases,
        ``ISA.Core.SequenceScript.readSize, ``ISA.Core.SequenceScript.script,
        ``ISA.Core.SequencePool.Earlier.arrayFresh, ``ISA.Core.SequencePool.reader_fresh,
        ``ISA.Core.SequencePool.Reserved.payloadFresh, ``ISA.X86.CheckedTrace.frame] do
      unless used.contains part do throwError "{root} omits {part}"
  for root in [``ISA.X86.Verify.SequencePool.Witness.entry,
      ``ISA.X86.Verify.SequencePool.Witness.entryLimit] do
    let used := deps root
    for part in [``ISA.Core.SequenceWitness.cursors, ``ISA.Core.SequenceWitness.frame,
        ``ISA.X86.Verify.SequencePool.Witness.vector,
        ``ISA.X86.Verify.SequencePool.Witness.suffix,
        ``ISA.X86.Verify.SequencePool.Witness.locking] do
      unless used.contains part do throwError "{root} omits {part}"
  for root in [``ISA.RV64.VerifySequenceFixture.Witness.entry,
      ``ISA.RV64.VerifySequenceFixture.Witness.entryLimit] do
    let used := deps root
    for part in [``ISA.Core.SequenceWitness.cursors, ``ISA.Core.SequenceWitness.frame,
        ``ISA.RV64.VerifySequenceFixture.Witness.vector,
        ``ISA.RV64.VerifySequenceFixture.Witness.suffix,
        ``ISA.RV64.VerifySequenceFixture.Witness.locking] do
      unless used.contains part do throwError "{root} omits {part}"
  for (n, required) in [
      (``ISA.Core.StackItems.Owned.withReader, ``ISA.Core.StackItems.Owned.extended),
      (``ISA.Core.StackItems.Owned.afterInsert, ``ISA.Core.StackItems.Owned.fresh)] do
    unless (deps n).contains required do throwError "{n} missing {required}"
  for n in [``ISA.X86.Eval.Payload.FullStack.appendItems,
            ``ISA.X86.Eval.Payload.SpareStack.appendItems] do
    let direct := (env.find? n).get!.getUsedConstantsAsSet
    for part in [``ISA.Core.StackItems.Owned.appendWithArray,
        ``ISA.Core.StackItems.Contents.append] do
      unless direct.contains part do throwError "{n} missing direct edge to {part}"
  for n in [``ISA.RV64.Eval.Payload.Full.Result.appendItems,
            ``ISA.RV64.Eval.Payload.Spare.Result.appendItems] do
    let used := deps n
    if n == ``ISA.RV64.Eval.Payload.Full.Result.appendItems then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.Core.StackItems.Contents.append,
          ``ISA.Core.StackItems.Owned.appendWithArray,
          ``ISA.Core.StackItems.Owned.framed] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``ISA.Core.StackItems.Owned.append] do
        unless used.contains part do throwError "{n} missing transitive edge to {part}"
    if n == ``ISA.RV64.Eval.Payload.Spare.Result.appendItems then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.Core.StackItems.Contents.append,
          ``ISA.Core.StackItems.Owned.appendWithArray,
          ``ISA.Core.StackItems.Owned.protectedReads] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``ISA.Core.StackItems.Owned.append] do
        unless used.contains part do throwError "{n} missing transitive edge to {part}"
  for (proof, part) in [
      (``ISA.Ripemd.StateAt.words, ``BtcLean.Ripemd160.initialHash),
      (``ISA.Ripemd.Initial.write, ``ISA.Ripemd.write),
      (``ISA.Core.Ripemd.StateAt, ``BtcLean.Ripemd160.initialHash),
      (``ISA.Core.Ripemd.Initial.after, ``ISA.Core.Ripemd.StateAt.after),
      (``ISA.Core.Ripemd.Buffered.after, ``ISA.Core.Ripemd.StateAt.after),
      (``ISA.Core.Ripemd.written, ``ISA.ShaReply.reads),
      (``ISA.Core.Ripemd.written, ``ISA.Core.Sha.installed),
      (``ISA.Core.Ripemd.writeFramed, ``ISA.Core.Sha.installFramed),
      (``ISA.Core.Ripemd.Buffered.input, ``ISA.ShaReply.reads),
      (``ISA.Core.Ripemd.finalize, ``BtcLean.Ripemd160.ripemd160),
      (``ISA.Core.Ripemd.finalize, ``BtcLean.Ripemd160.pad),
      (``ISA.Core.Ripemd.finalizeRead, ``ISA.Core.Ripemd.finalizeFramed),
      (``ISA.Core.Ripemd.Buffered.block, ``ISA.Core.Ripemd.Buffered.input),
      (``ISA.Core.Ripemd.Buffered.digest, ``ISA.Core.Ripemd.Buffered.input),
      (``ISA.Core.Ripemd.Buffered.digest, ``ISA.Core.Ripemd.finalizeFramed),
      (``ISA.Core.Ripemd.Buffered.digest, ``ISA.Core.Sha.installed),
      (``ISA.Core.Sha.Initial, ``BtcLean.Sha256.initialHash),
      (``ISA.Core.Sha.Initial.after, ``DisjointRead.field),
      (``ISA.DigestEqual.agrees, ``BtcLean.Hash160.hash160_length),
      (``ISA.DigestEqual.agrees, ``List.ext_getElem),
      (``ISA.Ripemd.Buffered.digest, ``ISA.ShaReply.reads),
      (``ISA.Ripemd.Buffered.digest, ``ISA.Ripemd.sum),
      (``ISA.Ripemd.sum, ``ISA.ShaReply.argument),
      (``ISA.Ripemd.sum, ``BtcLean.Ripemd160.ripemd160),
      (``ISA.Core.Sha.rounds, ``BtcLean.Sha256.compress),
      (``ISA.Core.Sha.rounds, ``BtcLean.Sha256.toWords),
      (``ISA.Core.Sha.rounds, ``ISA.Core.Sha.block),
      (``ISA.Core.Sha.rounds_pad, ``BtcLean.Sha256.sha256State),
      (``ISA.Core.Sha.rounds_pad, ``BtcLean.Sha256.pad),
      (``ISA.Core.Sha.rounds_pad, ``ISA.Core.Sha.rounds),
      (``ISA.Core.Sha.resume, ``ISA.Core.Sha.rounds_append),
      (``ISA.Core.Sha.resume, ``ISA.Core.Sha.rounds_pad),
      (``ISA.Core.Memcmp.Result, ``BitVec.toInt),
      (``ISA.Core.Memcmp.Result, ``BitVec.truncate),
      (``ISA.Core.Memcmp.Response, ``ISA.Core.Memcmp.bytes),
      (``ISA.Core.Memcmp.Response, ``ISA.Core.Memcmp.Result),
      (``ISA.Core.Memcmp.Result.prefix, ``List.compare_cons_cons),
      (``ISA.Core.Memcmp.Result.first, ``List.compare_cons_cons),
      (``ISA.Core.Memcmp.Result.first, ``UInt8.toNat),
      (``ISA.Core.Memcmp.Result.first, ``Nat.compare_eq_ite_lt),
      (``ISA.Core.Memcmp.Result.zero, ``BitVec.toInt_inj),
      (``ISA.Core.Memcmp.Response.possible, ``ISA.Core.Memcmp.Response.canonical),
      (``ISA.Core.Memcmp.Response.zero, ``ISA.Core.Memcmp.reads),
      (``ISA.Core.Memcmp.Response.zero, ``ISA.Core.Memcmp.Result.zero),
      (``ISA.Core.Memcmp.Response.canonical, ``ISA.Core.Memcmp.Response),
      (``ISA.Core.Sha.write, ``ISA.Core.Sha.chaining),
      (``ISA.Core.Sha.write, ``ISA.Core.Sha.complete),
      (``ISA.Core.Sha.write, ``ISA.Core.Sha.pending),
      (``ISA.Core.Sha.write, ``ISA.Core.Sha.rounds),
      (``ISA.Core.Sha.write, ``ISA.Core.Sha.save),
      (``ISA.Core.Sha.write, ``ISA.Core.Sha.install),
      (``ISA.Core.Sha.write, ``ISA.ShaReply.argument),
      (``ISA.Core.Sha.written, ``ISA.Core.Sha.Initial.words),
      (``ISA.Core.Sha.written, ``ISA.Core.Sha.sizeRounds),
      (``ISA.Core.Sha.written, ``ISA.Core.Sha.pending_length),
      (``ISA.Core.Sha.written, ``ISA.ShaReply.reads),
      (``ISA.Core.Sha.written, ``ISA.Core.Sha.chaining_save),
      (``ISA.Core.Sha.written, ``ISA.Core.Sha.saveFramed),
      (``ISA.Core.Sha.written, ``ISA.Core.Sha.installed),
      (``ISA.Core.Sha.writeFramed, ``ISA.Core.Sha.installFramed),
      (``ISA.Core.Sha.writeFramed, ``ISA.Core.Sha.saveFramed),
      (``ISA.Core.Sha.finalBlocks, ``ISA.ShaReply.argument),
      (``ISA.Core.Sha.finalBlocks, ``ISA.Core.Sha.padding),
      (``ISA.Core.Sha.finish, ``ISA.Core.Sha.chaining),
      (``ISA.Core.Sha.finish, ``ISA.Core.Sha.finalBlocks),
      (``ISA.Core.Sha.finish, ``ISA.Core.Sha.rounds),
      (``ISA.Core.Sha.Buffered.padded, ``ISA.ShaReply.reads),
      (``ISA.Core.Sha.Buffered.padded, ``ISA.Core.Sha.pending_length),
      (``ISA.Core.Sha.Buffered.finish, ``ISA.Core.Sha.resume),
      (``ISA.Core.Sha.Buffered.finish, ``ISA.Core.Sha.Buffered.padded),
      (``ISA.Core.Sha.finalize, ``ISA.Core.Sha.finish),
      (``ISA.Core.Sha.finalize, ``BtcLean.Sha256.stateBytes),
      (``ISA.Core.Sha.finalize, ``ISA.Core.Sha.install),
      (``ISA.Core.Sha.finalize, ``ISA.Core.Sha.save),
      (``ISA.Core.Sha.finalizeFramed, ``ISA.Core.Sha.installFramed),
      (``ISA.Core.Sha.finalizeFramed, ``ISA.Core.Sha.saveFramed),
      (``ISA.Core.Sha.Buffered.digest, ``ISA.Core.Sha.finalizeFramed),
      (``ISA.Core.Sha.Buffered.digest, ``ISA.Core.Sha.Buffered.finish),
      (``ISA.Core.Sha.Buffered.digest, ``ISA.Core.Sha.installed),
      (``ISA.Core.Sha.Buffered.digest, ``BtcLean.Sha256.sha256_length),
      (``ISA.Core.Sha.finalizeRead, ``ISA.Core.Sha.finalizeFramed),
      (``ISA.Core.Sha.finalizeRead, ``ISA.Core.Sha.installFramed),
      (``ISA.ShaReply.digest, ``ISA.ShaReply.reads),
      (``ISA.ShaReply.digest, ``ISA.ShaReply.write),
      (``ISA.ShaReply.write, ``ISA.ShaReply.argument),
      (``ISA.ShaReply.write, ``BtcLean.Sha256.sha256),
      (``ISA.DigestInfo.rv64, ``Text.readText),
      (``ISA.DigestInfo.amd64, ``Text.readText),
      (``ISA.VerifyMessage.write, ``ISA.Tokenizer.message),
      (``ISA.VerifyMessage.write, ``ISA.Tokenizer.messageSize),
      (``ISA.VerifyMessage.framed, ``ISA.VerifyMessage.write),
      (``ISA.VerifyMessage.made, ``ISA.VerifyMessage.write),
      (``ISA.VerifyMessage.made, ``ISA.VerifyMessage.length),
      (``ISA.VerifyMessage.rv64, ``ISA.SpendImages.btcdRV64EqualVerifyName),
      (``ISA.VerifyMessage.rv64, ``ISA.SpendImages.btcdRV64VerifyFailed),
      (``ISA.VerifyMessage.amd64, ``ISA.SpendImages.btcdAMD64EqualVerifyName),
      (``ISA.VerifyMessage.amd64, ``ISA.SpendImages.btcdAMD64VerifyFailed),
      (``ISA.TrueInfo.rv64, ``Text.readText),
      (``ISA.TrueInfo.amd64, ``Text.readText),
      (``ISA.X86.Eval.chargeNop, ``ISA.X86.Eval.chargeCounted),
      (``ISA.X86.Eval.countNop, ``ISA.X86.Eval.countActive),
      (``ISA.X86.Eval.countActive, ``ISA.X86.Eval.chargeCounted),
      (``ISA.X86.Eval.jumpNop, ``ISA.X86.Eval.jumpIndexed),
      (``ISA.X86.Eval.dispatchNop, ``ISA.X86.Eval.countNop),
      (``ISA.X86.Eval.dispatchNop, ``ISA.X86.Eval.jumpNop),
      (``ISA.X86.Eval.Dup.route, ``ISA.X86.Eval.Dup.routeBy),
      (``ISA.X86.Eval.Dup.routeBy, ``ISA.X86.Eval.Dup.routeWithReader),
      (``ISA.X86.Eval.Dup.routeWithReader, ``ISA.X86.Eval.countActive),
      (``ISA.X86.Eval.Dup.routeWithReader, ``ISA.X86.Eval.jumpWithOpcode),
      (``ISA.X86.Eval.Dup.routeWithReader, ``ISA.X86.Eval.preserve),
      (``ISA.X86.Eval.Dup.Done.readNext, ``ISA.X86.Eval.advance),
      (``ISA.X86.Eval.Dup.Done.readNext, ``ISA.X86.Eval.readOne),
      (``ISA.X86.Eval.Dup.Done.readNext, ``ISA.Core.EndAt.after),
      (``ISA.X86.Eval.Hash.enter, ``ISA.X86.Eval.Dup.routeBy),
      (``ISA.X86.Eval.Hash.enter, ``ISA.X86.Eval.Copy.NopWrites.exit),
      (``ISA.X86.Eval.Hash.enter, ``ISA.X86.Eval.Copy.NopWrites.trans),
      (``ISA.X86.Eval.Hash.enter, ``ISA.X86.Eval.Copy.NopWrites.byte),
      (``ISA.X86.Verify.LockStack.readsAfterDup, ``ISA.X86.Eval.pending_read),
      (``ISA.X86.Verify.LockStack.readsAfterDup, ``ISA.X86.Verify.outside_outputs),
      (``ISA.X86.Verify.LockStack.hashInputs, ``ISA.X86.Eval.preserve),
      (``ISA.X86.Verify.LockStack.hashInputs, ``ISA.X86.Eval.Dup.Effects.byte),
      (``ISA.X86.Verify.CopiedKey.hashEntry, ``ISA.X86.Verify.LockStack.readsAfterDup),
      (``ISA.X86.Verify.CopiedKey.hashEntry, ``ISA.X86.Verify.LockStack.hashInputs),
      (``ISA.X86.Verify.CopiedKey.hashEntry, ``ISA.X86.Eval.Dup.Done.readNext),
      (``ISA.X86.Verify.CopiedKey.hashEntry, ``ISA.X86.Eval.Hash.enter),
      (``ISA.X86.Verify.CopiedKey.hashEntry, ``ISA.X86.Verify.DupTable.atCall),
      (``ISA.X86.Verify.CopiedKey.hashEntry, ``ISA.Core.ScriptRange.drop),
      (``ISA.X86.Verify.SequencePool.KeyHash.enterHash,
        ``ISA.X86.Verify.SequencePool.KeyHash.duplicate),
      (``ISA.X86.Verify.SequencePool.KeyHash.enterHash, ``ISA.X86.Verify.SequencePool.Dup.tableFor),
      (``ISA.X86.Eval.Hash.request, ``ISA.X86.Eval.mapStore),
      (``ISA.X86.Eval.Hash.request, ``ISA.X86.checked_arrives_block),
      (``ISA.X86.Eval.Hash.Entered.call, ``ISA.X86.Eval.Hash.request),
      (``ISA.X86.Eval.Hash.Entered.call, ``ISA.X86.Eval.Hash.code_eq),
      (``ISA.X86.Eval.Hash.Entered.call, ``ISA.X86.Eval.Copy.copyLocation),
      (``ISA.X86.Eval.Hash.Entered.call, ``ISA.X86.Eval.preserve),
      (``ISA.X86.Eval.Hash.Entered.call, ``ISA.X86.Eval.Payload.linkAt),
      (``ISA.X86.Eval.Hash.Requested.empty, ``ISA.X86.Eval.Payload.spareLink),
      (``ISA.X86.Eval.Hash.Requested.empty, ``ISA.Core.Output.Header.after),
      (``ISA.X86.Verify.CopiedKey.allocator, ``ISA.X86.Eval.preserve),
      (``ISA.X86.Verify.CopiedKey.allocator, ``ISA.X86.Eval.Dup.Effects.byte),
      (``ISA.X86.Verify.CopiedKey.allocator, ``ISA.X86.Eval.Copy.copyLocation),
      (``ISA.X86.pushFrame_decode, ``ISA.X86.decodeAt),
      (``ISA.X86.pushFrame_decode, ``ISA.EvalImages.coreAMD64EvalScript),
      (``ISA.X86.pushFrame_forms, ``ISA.X86.decodeExact),
      (``ISA.X86.pushFrame_allowed, ``ISA.X86.Allowed),
      (``ISA.X86.pushFrame_execute, ``ISA.X86.execute),
      (``ISA.X86.pushFrame_execute, ``BtcLean.Impl.Btcd.RiscV.readLE_store64),
      (``ISA.X86.cmove_decode, ``ISA.X86.decodeAt),
      (``ISA.X86.cmove_decode, ``ISA.EvalImages.coreAMD64EvalScript),
      (``ISA.X86.cmove_forms, ``ISA.X86.decodeExact),
      (``ISA.X86.cmove_step, ``ISA.X86.execute),
      (``ISA.X86.cmove_step, ``ISA.X86.Allowed),
      (``ISA.X86.cmove_step, ``ISA.X86.Flags.zero),
      (``ISA.X86.btReg_decode, ``ISA.X86.decodeAt),
      (``ISA.X86.btReg_decode, ``ISA.EvalImages.coreAMD64EvalScript),
      (``ISA.X86.btReg_forms, ``ISA.X86.decodeExact),
      (``ISA.X86.btReg_step, ``ISA.X86.execute),
      (``ISA.X86.btReg_step, ``ISA.X86.Allowed),
      (``ISA.X86.btReg_step, ``ISA.X86.Flags.zero),
      (``ISA.X86.btReg_flags, ``ISA.X86.Flags.test),
      (``ISA.X86.btReg_flags, ``ISA.X86.Flags.tested),
      (``ISA.X86.btReg_wrap, ``ISA.X86.execute),
      (``ISA.X86.btReg_wrap, ``ISA.X86.Flags.test),
      (``ISA.X86.movdqa_decode, ``ISA.X86.decodeAt),
      (``ISA.X86.movdqa_decode, ``ISA.EvalImages.coreAMD64Sha256Ctor),
      (``ISA.X86.movdqa_decode, ``ISA.EvalImages.coreAMD64Ripemd160Ctor),
      (``ISA.X86.movdqa_decode, ``ISA.EvalImages.coreAMD64Sha256IVBase),
      (``ISA.X86.movdqa_decode, ``ISA.EvalImages.coreAMD64Ripemd160IVBase),
      (``ISA.X86.movdqa_forms, ``ISA.X86.decodeExact),
      (``ISA.X86.movdqa_access, ``ISA.X86.Allowed),
      (``ISA.X86.movdqa_access, ``ISA.X86.UserSpan),
      (``ISA.X86.movdqa_unaligned, ``ISA.X86.execute),
      (``ISA.X86.movdqa_load, ``ISA.X86.movdqa_access),
      (``ISA.X86.movdqa_load, ``ISA.X86.Allowed),
      (``ISA.X86.movdqa_load, ``ISA.X86.execute),
      (``ISA.X86.movdqa_load, ``ISA.X86.State.directionFlag),
      (``ISA.X86.repStosq_decode, ``ISA.X86.decodeAt),
      (``ISA.X86.repStosq_decode, ``ISA.X86.decodeExact),
      (``ISA.X86.dfSlot_separate, ``ISA.X86.dfSlot),
      (``ISA.X86.repStosq_forward, ``ISA.X86.execute),
      (``ISA.X86.repStosq_forward, ``ISA.X86.Allowed),
      (``ISA.X86.repStosq_forward, ``ISA.X86.State.directionFlag),
      (``ISA.X86.repStosq_forward, ``ISA.X86.repeatWord),
      (``ISA.X86.repStosq_reverse, ``ISA.X86.execute),
      (``ISA.X86.repStosq_reverse, ``ISA.X86.State.directionFlag),
      (``ISA.X86.repStosq_overflow, ``ISA.X86.execute),
      (``ISA.X86.repeatWord_read, ``ISA.X86.repeatWord),
      (``ISA.X86.repeatWord_zero, ``ISA.X86.repeatWord_outside),
      (``ISA.X86.VerifyWitness.resume_direction, ``ISA.X86.VerifyWitness.resume),
      (``ISA.X86.VerifyWitness.resume_direction, ``ISA.X86.State.directionFlag),
      (``ISA.X86.VerifyWitness.resume_direction, ``ISA.X86.dfSlot),
      (``ISA.X86.VerifyPairExample.resumed, ``ISA.X86.VerifyWitness.resume_abi),
      (``ISA.X86.Verify.HashEntry.request, ``ISA.X86.Verify.CopiedKey.allocator),
      (``ISA.X86.Verify.HashEntry.request, ``ISA.X86.Eval.Hash.Entered.call),
      (``ISA.X86.Verify.HashEntry.request, ``ISA.X86.Eval.Hash.Requested.readAt),
      (``ISA.X86.Verify.HashEntry.request, ``ISA.X86.Eval.Hash.Requested.byte),
      (``ISA.X86.Verify.HashEntry.request, ``ISA.X86.Verify.MainStack.after),
      (``ISA.X86.Verify.HashEntry.request, ``ISA.Core.ScriptRange.after),
      (``ISA.X86.Verify.SequencePool.digestAt, ``ISA.X86.Verify.SequencePool.respond),
      (``ISA.X86.Verify.SequencePool.Supply.grew, ``ISA.X86.Verify.SequencePool.Supply.headers),
      (``ISA.X86.Verify.SequencePool.Supply.grew, ``ISA.X86.Verify.SequencePool.Supply.payload),
      (``ISA.X86.Verify.SequencePool.Supply.grew, ``ISA.X86.Verify.SequencePool.Supply.copied),
      (``ISA.X86.Verify.SequencePool.Supply.grew, ``ISA.X86.Verify.SequencePool.Supply.delete),
      (``ISA.X86.Verify.SequencePool.KeyHash.afterDup, ``ISA.X86.Verify.SequencePool.Dup.prepared),
      (``ISA.X86.Verify.SequencePool.KeyHash.afterDup, ``ISA.X86.Verify.SequencePool.Supply.grew),
      (``ISA.X86.Verify.SequencePool.KeyHash.afterDup, ``ISA.X86.Verify.SequencePool.Supply.delete),
      (``ISA.X86.Verify.SequencePool.KeyHash.digestSpace,
        ``ISA.X86.Verify.SequencePool.KeyHash.inherited),
      (``ISA.X86.Verify.SequencePool.KeyHash.digestSpace,
        ``ISA.X86.Verify.SequencePool.KeyHash.afterDup),
      (``ISA.X86.Verify.SequencePool.KeyHash.digestSpace, ``ISA.Core.SequencePool.Earlier.append),
      (``ISA.X86.Verify.SequencePool.KeyHash.digestSpace,
        ``ISA.Core.SequencePool.Earlier.belowReader),
      (``ISA.X86.Verify.SequencePool.KeyHash.digestSpace, ``ISA.Core.SequencePool.reader_fresh),
      (``ISA.X86.Verify.SequencePool.KeyHash.acquire,
        ``ISA.X86.Verify.SequencePool.KeyHash.enterHash),
      (``ISA.X86.Verify.SequencePool.KeyHash.acquire,
        ``ISA.X86.Verify.SequencePool.KeyHash.digestSpace),
      (``ISA.X86.Eval.Hash.fill, ``ISA.X86.Eval.mapStore),
      (``ISA.X86.Eval.Hash.fill, ``ISA.X86.checked_arrives_block),
      (``ISA.X86.Eval.Hash.publish, ``ISA.X86.Eval.mapStore),
      (``ISA.X86.Eval.Hash.publish, ``ISA.X86.Verify.restoreWord),
      (``ISA.X86.Eval.Hash.publish, ``ISA.X86.checked_arrives_block),
      (``ISA.X86.Eval.Hash.prepare, ``ISA.X86.Eval.Hash.fill),
      (``ISA.X86.Eval.Hash.prepare, ``ISA.X86.Eval.Hash.publish),
      (``ISA.X86.Eval.Hash.prepare, ``ISA.X86.Eval.Hash.fillCode_eq),
      (``ISA.X86.Eval.Hash.prepare, ``ISA.X86.Eval.Hash.publish_eq),
      (``ISA.X86.Eval.Hash.prepare, ``ISA.X86.Eval.Hash.header),
      (``ISA.X86.Eval.Hash.prepare, ``ISA.X86.Eval.Hash.zero),
      (``ISA.X86.Eval.Hash.prepare, ``ISA.X86.Eval.Hash.reload),
      (``ISA.X86.Eval.Hash.prepare, ``ISA.X86.Eval.Hash.savedOp),
      (``ISA.X86.Eval.Hash.prepare, ``ISA.X86.Eval.preserve),
      (``ISA.X86.Verify.MainStack.afterHashFill, ``ISA.X86.Eval.Hash.outside),
      (``ISA.X86.Verify.MainStack.afterHashFill, ``ISA.Core.StackItems.regionSpan),
      (``ISA.X86.Verify.MainStack.afterHashFill, ``ISA.Core.StackItems.Contents.after),
      (``ISA.X86.Verify.MainStack.afterHashFill, ``ISA.Core.StackItems.Owned.protectedReads),
      (``ISA.X86.Verify.MainStack.shaInput, ``ISA.Core.StackItems.Owned.span),
      (``ISA.X86.Verify.MainStack.shaInput, ``ISA.Core.StackItems.Owned.head),
      (``ISA.X86.Verify.MainStack.shaInput, ``ISA.Core.Heap.Fresh.apart),
      (``ISA.X86.Verify.SequencePool.KeyHash.beginSha,
        ``ISA.X86.Verify.SequencePool.KeyHash.acquire),
      (``ISA.X86.Verify.SequencePool.KeyHash.beginSha, ``ISA.X86.Eval.Hash.Requested.readAt),
      (``ISA.X86.Eval.Hash.invoke, ``ISA.X86.Eval.Payload.textAway),
      (``ISA.X86.Eval.Hash.invoke, ``ISA.X86.repeatWord_outside),
      (``ISA.X86.Eval.Hash.invoke, ``ISA.X86.checked_arrives_block),
      (``ISA.X86.Eval.Hash.Ready.constructor, ``ISA.X86.Eval.Hash.invoke),
      (``ISA.X86.Eval.Hash.Ready.constructor, ``ISA.X86.Eval.Hash.callCode_eq),
      (``ISA.X86.Eval.Hash.Ready.constructor, ``ISA.X86.Eval.preserve),
      (``ISA.X86.Eval.Hash.Constructor.zeros, ``ISA.X86.repeatWord_read),
      (``ISA.X86.Eval.Hash.Constructor.zeros, ``ISA.X86.Eval.Payload.spareLink),
      (``ISA.X86.Verify.SequencePool.KeyHash.direction, ``ISA.X86.Verify.SequencePool.digestAt),
      (``ISA.X86.Verify.SequencePool.KeyHash.direction, ``ISA.X86.VerifyWitness.resume_direction),
      (``ISA.X86.Verify.SequencePool.KeyHash.ShaPrefix.invoke,
        ``ISA.X86.Verify.SequencePool.KeyHash.HashText.initial),
      (``ISA.X86.Verify.SequencePool.KeyHash.ShaPrefix.invoke,
        ``ISA.X86.Verify.SequencePool.KeyHash.HashText.after),
      (``ISA.X86.Verify.SequencePool.KeyHash.ShaPrefix.invoke,
        ``ISA.X86.Verify.SequencePool.KeyHash.HashText.path),
      (``ISA.X86.Verify.SequencePool.KeyHash.ShaPrefix.invoke,
        ``ISA.X86.Verify.SequencePool.KeyHash.direction),
      (``ISA.X86.Verify.SequencePool.KeyHash.ShaPrefix.invoke, ``ISA.X86.Eval.preserve),
      (``ISA.X86.Verify.SequencePool.KeyHash.ShaPrefix.invoke,
        ``ISA.X86.Eval.Hash.Ready.constructor),
      (``ISA.X86.Verify.SequencePool.KeyHash.stackAtConstructor, ``ISA.X86.Verify.MainStack.after),
      (``ISA.X86.Verify.SequencePool.KeyHash.stackAtConstructor,
        ``ISA.X86.Eval.Hash.Constructor.readAt),
      (``ISA.X86.Verify.SequencePool.KeyHash.stackAtConstructor, ``ISA.Core.Output.Header.after),
      (``ISA.X86.Verify.SequencePool.KeyHash.digestAtConstructor, ``ISA.Core.Output.Header.after),
      (``ISA.X86.Verify.SequencePool.KeyHash.digestAtConstructor, ``ISA.X86.Verify.bufferAway),
      (``ISA.X86.Verify.SequencePool.KeyHash.digestAtConstructor,
        ``ISA.X86.Eval.Hash.Constructor.readAt),
      (``ISA.X86.Verify.SequencePool.KeyHash.digestAtConstructor,
        ``ISA.X86.Eval.Hash.Constructor.byte),
      (``ISA.X86.Verify.SequencePool.KeyHash.scriptAtConstructor, ``ISA.Core.ScriptRange.after),
      (``ISA.X86.Verify.SequencePool.KeyHash.scriptAtConstructor,
        ``ISA.X86.Eval.Hash.Constructor.byte),
      (``ISA.X86.Eval.Hash.ivPair, ``BtcLean.Sha256.initialHash),
      (``ISA.X86.Eval.Hash.initialWords, ``ISA.X86.Eval.Hash.ivPair),
      (``ISA.X86.Eval.Hash.initialWords, ``BtcLean.Impl.Btcd.RiscV.Text.readText),
      (``ISA.X86.Eval.Hash.initialWords, ``ISA.EvalImages.coreAMD64Sha256IV),
      (``ISA.X86.Eval.Hash.returns_ctor, ``ISA.X86.Eval.Hash.initialWords),
      (``ISA.X86.Eval.Hash.returns_ctor, ``ISA.X86.Eval.Hash.lowerIV),
      (``ISA.X86.Eval.Hash.returns_ctor, ``ISA.X86.Eval.Hash.initFrame),
      (``ISA.X86.Eval.Hash.returns_ctor, ``ISA.X86.Eval.mapStore),
      (``ISA.X86.Eval.Hash.returns_ctor, ``ISA.X86.returns_block),
      (``ISA.X86.Eval.Hash.initialAt, ``ISA.Scan.read_eight),
      (``ISA.X86.Eval.Hash.initialAt, ``ISA.X86.Eval.Hash.InitialAt),
      (``ISA.X86.Eval.Hash.initializedRead, ``ISA.X86.Eval.Hash.initFrame),
      (``ISA.X86.Eval.Hash.invokeWrite, ``ISA.X86.checked_arrives_block),
      (``ISA.X86.Verify.SequencePool.KeyHash.ShaCall.construct,
        ``ISA.X86.Verify.SequencePool.KeyHash.ShaCall.constants),
      (``ISA.X86.Verify.SequencePool.KeyHash.ShaCall.construct, ``ISA.X86.Eval.Hash.returns_ctor),
      (``ISA.X86.Verify.SequencePool.KeyHash.ShaCall.construct, ``ISA.X86.Eval.Hash.initialAt),
      (``ISA.X86.Verify.SequencePool.KeyHash.Constructed.frame,
        ``ISA.X86.Eval.Hash.initializedRead),
      (``ISA.X86.Verify.SequencePool.KeyHash.ShaFrame.stack, ``ISA.X86.Verify.MainStack.after),
      (``ISA.X86.Verify.SequencePool.KeyHash.ShaFrame.stack, ``ISA.Core.Output.Header.after),
      (``ISA.X86.Verify.SequencePool.KeyHash.ShaCall.input,
        ``ISA.X86.Verify.SequencePool.KeyHash.ShaFrame.stack),
      (``ISA.X86.Verify.SequencePool.KeyHash.ShaCall.input, ``ISA.X86.Verify.MainStack.shaInput),
      (``ISA.X86.Verify.SequencePool.KeyHash.ShaCall.writeAt,
        ``ISA.X86.Verify.SequencePool.KeyHash.ShaCall.input),
      (``ISA.X86.Verify.SequencePool.KeyHash.ShaCall.writeAt,
        ``ISA.X86.Verify.SequencePool.KeyHash.Constructed.trace),
      (``ISA.X86.Verify.SequencePool.KeyHash.ShaCall.writeAt,
        ``ISA.X86.Verify.SequencePool.KeyHash.Constructed.frame),
      (``ISA.X86.Verify.SequencePool.KeyHash.ShaCall.writeAt, ``ISA.X86.Eval.preserve),
      (``ISA.X86.Verify.SequencePool.KeyHash.ShaCall.writeAt, ``ISA.X86.Eval.Hash.invokeWrite),
      (``ISA.X86.Verify.SequencePool.KeyHash.ShaCall.writeAt, ``ISA.X86.Eval.Hash.writeCode_eq),
      (``ISA.X86.Verify.SequencePool.KeyHash.ShaCall.writeAt, ``ISA.Scan.read_eight),
      (``ISA.X86.Verify.SequencePool.KeyHash.WriteAt.input, ``ISA.Core.StackItems.prior),
      (``ISA.X86.Verify.SequencePool.KeyHash.WriteAt.input,
        ``ISA.X86.Verify.SequencePool.KeyHash.WriterInput),
      (``ISA.X86.Verify.SequencePool.KeyHash.ShaCall.kept,
        ``ISA.X86.Verify.SequencePool.KeyHash.ShaFrame.byte),
      (``ISA.X86.Verify.SequencePool.KeyHash.ShaCall.kept,
        ``ISA.X86.Verify.SequencePool.KeyHash.ShaCall.constants),
      (``ISA.X86.Verify.SequencePool.KeyHash.ShaCall.kept, ``ISA.Core.ScriptRange.after),
      (``ISA.X86.Verify.SequencePool.KeyHash.ShaCall.kept, ``ISA.Core.Output.Header.after),
      (``ISA.X86.Eval.Hash.InitialAt.shared, ``ISA.Core.Sha.Initial),
      (``ISA.X86.Eval.Hash.InitialAt.shared, ``ISA.X86.Eval.Hash.InitialAt),
      (``ISA.X86.Verify.SequencePool.KeyHash.Writing.initial, ``ISA.X86.Eval.Hash.InitialAt.shared),
      (``ISA.X86.Verify.SequencePool.KeyHash.Writing.initial,
        ``ISA.X86.Verify.SequencePool.KeyHash.WriteAt.receiver),
      (``ISA.X86.Verify.SequencePool.KeyHash.Writing.initial,
        ``ISA.X86.Verify.SequencePool.KeyHash.WriteAt.state),
      (``ISA.X86.Eval.Hash.invokeFinalize, ``ISA.X86.checked_arrives_block),
      (``ISA.X86.Eval.Hash.invokeRipemd, ``ISA.X86.checked_arrives_block),
      (``ISA.X86.Verify.SequencePool.KeyHash.LibraryEntry.resumed,
        ``ISA.X86.Verify.SequencePool.KeyHash.hashReturn),
      (``ISA.X86.Verify.SequencePool.KeyHash.LibraryEntry.resumed,
        ``ISA.X86.VerifyWitness.resume_direction),
      (``ISA.X86.Verify.SequencePool.KeyHash.LibraryEntry.resumed,
        ``ISA.X86.Verify.SequencePool.KeyHash.scratchFrame),
      (``ISA.X86.Verify.SequencePool.KeyHash.hashReturn, ``ISA.X86.VerifyWitness.resume),
      (``ISA.X86.Verify.SequencePool.KeyHash.hashReturn,
        ``ISA.X86.Verify.SequencePool.KeyHash.scratchResult),
      (``ISA.X86.Verify.SequencePool.KeyHash.writeReply,
        ``ISA.X86.Verify.SequencePool.KeyHash.hashReturn),
      (``ISA.X86.Verify.SequencePool.KeyHash.writeReply, ``ISA.Core.Sha.write),
      (``ISA.X86.Verify.SequencePool.KeyHash.writeReply, ``ISA.EvalImages.coreAMD64Sha256WriteBase),
      (``ISA.X86.Verify.SequencePool.KeyHash.Writing.returned,
        ``ISA.X86.Verify.SequencePool.KeyHash.libraryEntry),
      (``ISA.X86.Verify.SequencePool.KeyHash.Writing.returned,
        ``ISA.X86.Verify.SequencePool.KeyHash.LibraryEntry.resumed),
      (``ISA.X86.Verify.SequencePool.KeyHash.Writing.returned,
        ``ISA.X86.Verify.SequencePool.KeyHash.writeReply),
      (``ISA.X86.Verify.SequencePool.KeyHash.Writing.returned,
        ``ISA.X86.Verify.SequencePool.KeyHash.Writing.initial),
      (``ISA.X86.Verify.SequencePool.KeyHash.Writing.returned, ``ISA.Core.Sha.written),
      (``ISA.X86.Verify.SequencePool.KeyHash.Writing.returned, ``ISA.Core.Sha.writeFramed),
      (``ISA.X86.Verify.SequencePool.KeyHash.Writing.returned, ``ISA.Core.Sha.Buffered.after),
      (``ISA.X86.Verify.SequencePool.KeyHash.Writing.finalizing,
        ``ISA.X86.Verify.SequencePool.KeyHash.libraryEntry),
      (``ISA.X86.Verify.SequencePool.KeyHash.Writing.finalizing, ``ISA.X86.Eval.Hash.finishCode_eq),
      (``ISA.X86.Verify.SequencePool.KeyHash.Writing.finalizing,
        ``ISA.X86.Eval.Hash.invokeFinalize),
      (``ISA.X86.Verify.SequencePool.KeyHash.Writing.finalizing,
        ``ISA.X86.Verify.SequencePool.KeyHash.AfterWrite.effects),
      (``ISA.X86.Verify.SequencePool.KeyHash.Writing.finalizing,
        ``ISA.X86.Verify.SequencePool.KeyHash.ShaEffects.result),
      (``ISA.X86.Verify.SequencePool.KeyHash.Writing.finalizing,
        ``ISA.X86.Verify.SequencePool.KeyHash.ShaEffects.push),
      (``ISA.X86.Verify.SequencePool.KeyHash.Writing.finalizing, ``ISA.Core.Sha.Buffered.after),
      (``ISA.X86.Verify.SequencePool.KeyHash.finalizeReply,
        ``ISA.X86.Verify.SequencePool.KeyHash.hashReturn),
      (``ISA.X86.Verify.SequencePool.KeyHash.finalizeReply, ``ISA.Core.Sha.finalize),
      (``ISA.X86.Verify.SequencePool.KeyHash.finalizeReply,
        ``ISA.EvalImages.coreAMD64Sha256FinalizeBase),
      (``ISA.X86.Verify.SequencePool.KeyHash.Finalizing.returned,
        ``ISA.X86.Verify.SequencePool.KeyHash.LibraryEntry.resumed),
      (``ISA.X86.Verify.SequencePool.KeyHash.Finalizing.returned,
        ``ISA.X86.Verify.SequencePool.KeyHash.finalizeReply),
      (``ISA.X86.Verify.SequencePool.KeyHash.Finalizing.returned, ``ISA.Core.Sha.Buffered.digest),
      (``ISA.X86.Verify.SequencePool.KeyHash.Finalizing.returned, ``ISA.Core.Sha.finalizeRead),
      (``ISA.X86.Verify.SequencePool.KeyHash.Finalizing.returned,
        ``ISA.X86.Verify.SequencePool.KeyHash.DigestAt.after),
      (``ISA.X86.Verify.SequencePool.KeyHash.Finalizing.returned,
        ``ISA.X86.Verify.SequencePool.KeyHash.ShaEffects.withScratch),
      (``ISA.X86.Verify.SequencePool.KeyHash.Writing.ripemdAt, ``ISA.X86.Eval.Hash.ripemdCode_eq),
      (``ISA.X86.Verify.SequencePool.KeyHash.Writing.ripemdAt, ``ISA.X86.Eval.Hash.invokeRipemd),
      (``ISA.X86.Verify.SequencePool.KeyHash.Writing.ripemdAt,
        ``ISA.X86.Verify.SequencePool.KeyHash.libraryEntry),
      (``ISA.X86.Verify.SequencePool.KeyHash.Writing.ripemdAt,
        ``ISA.X86.Verify.SequencePool.KeyHash.ShaEffects.images),
      (``ISA.X86.Verify.SequencePool.KeyHash.Writing.ripemdAt,
        ``ISA.X86.Verify.SequencePool.KeyHash.ShaEffects.push),
      (``ISA.X86.Verify.SequencePool.KeyHash.Writing.ripemdAt,
        ``ISA.X86.Verify.SequencePool.KeyHash.DigestAt.after),
      (``ISA.X86.Verify.SequencePool.KeyHash.Writing.liveAt,
        ``ISA.X86.Verify.SequencePool.KeyHash.ShaEffects.images),
      (``ISA.X86.Verify.SequencePool.KeyHash.Writing.liveAt,
        ``ISA.X86.Verify.SequencePool.KeyHash.ShaEffects.stack),
      (``ISA.X86.Verify.SequencePool.KeyHash.Writing.liveAt,
        ``ISA.X86.Verify.SequencePool.KeyHash.ShaEffects.result),
      (``ISA.X86.Verify.SequencePool.KeyHash.Writing.liveAt,
        ``ISA.X86.Verify.SequencePool.KeyHash.ShaEffects.byte),
      (``ISA.X86.Verify.SequencePool.KeyHash.Writing.liveAt, ``ISA.Core.ScriptRange.after),
      (``ISA.X86.Verify.SequencePool.KeyHash.Writing.liveAt,
        ``ISA.X86.Verify.SequencePool.Supply.frame),
      (``ISA.X86.Eval.Hash.ripemdWords, ``BtcLean.Impl.Btcd.RiscV.Text.readText),
      (``ISA.X86.Eval.Hash.ripemdWords, ``ISA.EvalImages.coreAMD64Ripemd160IV),
      (``ISA.X86.Eval.Hash.ripemdInitial, ``ISA.X86.Eval.Hash.readHalves),
      (``ISA.X86.Eval.Hash.ripemdInitial, ``BtcLean.Impl.Btcd.RiscV.readLE_store32),
      (``ISA.X86.Eval.Hash.ripemdInitial, ``ISA.Scan.read_eight),
      (``ISA.X86.Eval.Hash.returns_ripemd, ``ISA.X86.Eval.Hash.ripemdWords),
      (``ISA.X86.Eval.Hash.returns_ripemd, ``ISA.X86.Eval.Hash.ripemdFrame),
      (``ISA.X86.Eval.Hash.returns_ripemd, ``ISA.X86.returns_block),
      (``ISA.X86.Eval.Hash.invokeRipemdWrite, ``ISA.X86.checked_arrives_block),
      (``ISA.X86.Eval.Hash.invokeRipemdFinish, ``ISA.X86.checked_arrives_block),
      (``ISA.X86.Verify.SequencePool.KeyHash.ShaEffects.keeps,
        ``ISA.X86.Verify.SequencePool.KeyHash.writableOutside),
      (``ISA.X86.Verify.SequencePool.KeyHash.RipemdEffects.keeps,
        ``ISA.X86.Verify.SequencePool.KeyHash.writableOutside),
      (``ISA.X86.Verify.SequencePool.KeyHash.RipemdEffects.keeps,
        ``ISA.X86.Verify.SequencePool.KeyHash.digestWritable),
      (``ISA.X86.Verify.SequencePool.KeyHash.RipemdEffects.keeps,
        ``ISA.X86.Verify.SequencePool.KeyHash.RipemdEffects.byte),
      (``ISA.X86.Verify.SequencePool.KeyHash.RipemdEffects.stack,
        ``ISA.Core.StackItems.headersOfReads),
      (``ISA.X86.Verify.SequencePool.KeyHash.RipemdEffects.stack,
        ``ISA.Core.StackItems.Owned.protectedReads),
      (``ISA.X86.Verify.SequencePool.KeyHash.RipemdEffects.stack, ``ISA.Core.Heap.Fresh.apart),
      (``ISA.X86.Verify.SequencePool.KeyHash.RipemdAt.construct,
        ``ISA.X86.Eval.Hash.returns_ripemd),
      (``ISA.X86.Verify.SequencePool.KeyHash.RipemdAt.construct, ``ISA.X86.Eval.Hash.ripemdInitial),
      (``ISA.X86.Verify.SequencePool.KeyHash.RipemdAt.construct, ``ISA.X86.Eval.Hash.ripemdFrame),
      (``ISA.X86.Verify.SequencePool.KeyHash.RipemdAt.construct,
        ``ISA.X86.Verify.SequencePool.KeyHash.DigestAt.after),
      (``ISA.X86.Verify.SequencePool.KeyHash.RipemdReady.write,
        ``ISA.X86.Eval.Hash.ripemdWriteCode_eq),
      (``ISA.X86.Verify.SequencePool.KeyHash.RipemdReady.write,
        ``ISA.X86.Eval.Hash.invokeRipemdWrite),
      (``ISA.X86.Verify.SequencePool.KeyHash.RipemdReady.write,
        ``ISA.X86.Verify.SequencePool.KeyHash.libraryEntry),
      (``ISA.X86.Verify.SequencePool.KeyHash.RipemdReady.write,
        ``ISA.X86.Verify.SequencePool.KeyHash.RipemdReady.effects),
      (``ISA.X86.Verify.SequencePool.KeyHash.RipemdReady.write, ``ISA.Core.Ripemd.Initial.after),
      (``ISA.X86.Verify.SequencePool.KeyHash.RipemdReady.write,
        ``ISA.X86.Verify.SequencePool.KeyHash.DigestAt.after),
      (``ISA.X86.Verify.SequencePool.KeyHash.ripemdWriteReply,
        ``ISA.X86.Verify.SequencePool.KeyHash.hashReturn),
      (``ISA.X86.Verify.SequencePool.KeyHash.ripemdWriteReply, ``ISA.Core.Ripemd.write),
      (``ISA.X86.Verify.SequencePool.KeyHash.ripemdWriteReply,
        ``ISA.EvalImages.coreAMD64Ripemd160WriteBase),
      (``ISA.X86.Verify.SequencePool.KeyHash.RipemdWriting.returned,
        ``ISA.X86.Verify.SequencePool.KeyHash.LibraryEntry.resumed),
      (``ISA.X86.Verify.SequencePool.KeyHash.RipemdWriting.returned,
        ``ISA.X86.Verify.SequencePool.KeyHash.ripemdWriteReply),
      (``ISA.X86.Verify.SequencePool.KeyHash.RipemdWriting.returned, ``ISA.Core.Ripemd.written),
      (``ISA.X86.Verify.SequencePool.KeyHash.RipemdWriting.returned, ``ISA.Core.Ripemd.writeFramed),
      (``ISA.X86.Verify.SequencePool.KeyHash.RipemdWriting.returned,
        ``ISA.Core.Ripemd.Buffered.after),
      (``ISA.X86.Verify.SequencePool.KeyHash.RipemdWritten.finalizing,
        ``ISA.X86.Eval.Hash.ripemdFinishCode_eq),
      (``ISA.X86.Verify.SequencePool.KeyHash.RipemdWritten.finalizing,
        ``ISA.X86.Eval.Hash.invokeRipemdFinish),
      (``ISA.X86.Verify.SequencePool.KeyHash.RipemdWritten.finalizing,
        ``ISA.X86.Verify.SequencePool.KeyHash.RipemdWritten.effects),
      (``ISA.X86.Verify.SequencePool.KeyHash.RipemdWritten.finalizing,
        ``ISA.X86.Verify.SequencePool.KeyHash.digestWritable),
      (``ISA.X86.Verify.SequencePool.KeyHash.RipemdWritten.finalizing,
        ``ISA.X86.Verify.SequencePool.KeyHash.libraryEntry),
      (``ISA.X86.Verify.SequencePool.KeyHash.RipemdWritten.finalizing,
        ``ISA.Core.Ripemd.Buffered.after),
      (``ISA.X86.Verify.SequencePool.KeyHash.ripemdFinishReply,
        ``ISA.X86.Verify.SequencePool.KeyHash.hashReturn),
      (``ISA.X86.Verify.SequencePool.KeyHash.ripemdFinishReply, ``ISA.Core.Ripemd.finalize),
      (``ISA.X86.Verify.SequencePool.KeyHash.ripemdFinishReply,
        ``ISA.EvalImages.coreAMD64Ripemd160FinalizeBase),
      (``ISA.X86.Verify.SequencePool.KeyHash.RipemdFinishing.returned,
        ``ISA.X86.Verify.SequencePool.KeyHash.LibraryEntry.resumed),
      (``ISA.X86.Verify.SequencePool.KeyHash.RipemdFinishing.returned,
        ``ISA.X86.Verify.SequencePool.KeyHash.ripemdFinishReply),
      (``ISA.X86.Verify.SequencePool.KeyHash.RipemdFinishing.returned,
        ``ISA.Core.Ripemd.Buffered.digest),
      (``ISA.X86.Verify.SequencePool.KeyHash.RipemdFinishing.returned,
        ``ISA.Core.Ripemd.finalizeRead),
      (``ISA.X86.Verify.SequencePool.KeyHash.RipemdFinishing.returned,
        ``ISA.X86.Verify.SequencePool.KeyHash.RipemdEffects.withScratch),
      (``ISA.X86.Verify.SequencePool.KeyHash.RipemdFinished.holds,
        ``BtcLean.Hash160.hash160_length),
      (``ISA.X86.Verify.SequencePool.KeyHash.RipemdFinished.holds, ``ISA.Core.Output.Header.after),
      (``ISA.X86.Verify.SequencePool.KeyHash.RipemdFinished.hashed,
        ``ISA.X86.Verify.SequencePool.KeyHash.RipemdFinished.holds),
      (``ISA.X86.Verify.SequencePool.KeyHash.RipemdFinished.hashed,
        ``ISA.X86.Verify.SequencePool.KeyHash.RipemdEffects.stack),
      (``ISA.X86.Verify.SequencePool.KeyHash.RipemdFinished.hashed,
        ``ISA.X86.Verify.SequencePool.KeyHash.RipemdEffects.image),
      (``ISA.X86.Verify.SequencePool.KeyHash.RipemdFinished.hashed,
        ``ISA.X86.Verify.SequencePool.KeyHash.RipemdEffects.keeps),
      (``ISA.X86.Verify.SequencePool.KeyHash.RipemdFinished.hashed,
        ``ISA.X86.Verify.SequencePool.Supply.frame),
      (``ISA.X86.Verify.SequencePool.KeyHash.RipemdFinished.hashed, ``ISA.Core.ScriptRange.after),
      (``ISA.X86.Eval.Hash.rejoin, ``ISA.X86.checked_arrives_block),
      (``ISA.X86.Eval.Hash.pop, ``ISA.X86.checked_arrives_block),
      (``ISA.X86.Eval.Hash.pop, ``ISA.X86.Eval.mapStore),
      (``ISA.X86.Verify.SequencePool.KeyHash.digestFrame, ``ISA.X86.Eval.Hash.Constructor.readAt),
      (``ISA.X86.Verify.SequencePool.KeyHash.digestFrame, ``ISA.X86.Eval.Hash.Requested.readAt),
      (``ISA.X86.Verify.SequencePool.KeyHash.digestFrame, ``ISA.X86.Eval.Hash.outside),
      (``ISA.X86.Verify.SequencePool.KeyHash.DigestFrame.retained,
        ``ISA.X86.Verify.SequencePool.KeyHash.DigestFrame.slot),
      (``ISA.X86.Verify.SequencePool.KeyHash.Retained.exit, ``ISA.X86.Eval.Retained.after),
      (``ISA.X86.Verify.SequencePool.KeyHash.Writing.heapText,
        ``ISA.X86.Verify.SequencePool.deleteAt),
      (``ISA.X86.Verify.SequencePool.KeyHash.Writing.heapText, ``ISA.X86.Eval.preserve),
      (``ISA.X86.Verify.SequencePool.KeyHash.Writing.pool,
        ``ISA.X86.Verify.SequencePool.KeyHash.inherited),
      (``ISA.X86.Verify.SequencePool.KeyHash.Writing.pool,
        ``ISA.X86.Verify.SequencePool.KeyHash.afterDup),
      (``ISA.X86.Verify.SequencePool.KeyHash.Control.after,
        ``ISA.X86.Verify.SequencePool.KeyHash.Retained.exit),
      (``ISA.X86.Verify.SequencePool.KeyHash.Writing.control,
        ``ISA.X86.Verify.SequencePool.KeyHash.Control.after),
      (``ISA.X86.Verify.SequencePool.KeyHash.Writing.control,
        ``ISA.X86.Verify.SequencePool.KeyHash.digestFrame),
      (``ISA.X86.Verify.SequencePool.KeyHash.Writing.control,
        ``ISA.X86.Verify.SequencePool.KeyHash.DigestFrame.extend),
      (``ISA.X86.Verify.SequencePool.KeyHash.Writing.control,
        ``ISA.X86.Verify.SequencePool.KeyHash.DigestFrame.retained),
      (``ISA.X86.Verify.SequencePool.KeyHash.Hashed.pop, ``ISA.X86.Eval.Hash.rejoin),
      (``ISA.X86.Verify.SequencePool.KeyHash.Hashed.pop, ``ISA.X86.Eval.Hash.rejoinCode_eq),
      (``ISA.X86.Verify.SequencePool.KeyHash.Hashed.pop, ``ISA.X86.Eval.Hash.pop),
      (``ISA.X86.Verify.SequencePool.KeyHash.Hashed.pop, ``ISA.X86.Eval.Hash.popCode_eq),
      (``ISA.X86.Verify.SequencePool.KeyHash.Hashed.pop,
        ``ISA.X86.Verify.SequencePool.KeyHash.libraryEntry),
      (``ISA.X86.Verify.SequencePool.KeyHash.Writing.drop,
        ``ISA.X86.Verify.SequencePool.KeyHash.Writing.heapText),
      (``ISA.X86.Verify.SequencePool.KeyHash.Writing.drop,
        ``ISA.X86.Verify.SequencePool.KeyHash.Writing.pool),
      (``ISA.X86.Verify.SequencePool.KeyHash.Writing.drop,
        ``ISA.X86.Verify.SequencePool.KeyHash.Hashed.pop),
      (``ISA.X86.Verify.SequencePool.KeyHash.Writing.drop,
        ``ISA.X86.Verify.SequencePool.KeyHash.Writing.control),
      (``ISA.X86.Verify.SequencePool.KeyHash.Writing.drop, ``ISA.X86.Verify.SequencePool.deleteAt),
      (``ISA.X86.Verify.SequencePool.KeyHash.Writing.drop,
        ``ISA.X86.Verify.SequencePool.Supply.delete),
      (``ISA.X86.Verify.SequencePool.KeyHash.Writing.drop,
        ``ISA.Core.SequencePool.Reserved.payloadFresh),
      (``ISA.X86.Verify.SequencePool.KeyHash.Writing.drop, ``ISA.X86.VerifyWitness.resume_abi),
      (``ISA.X86.Verify.SequencePool.KeyHash.Writing.drop,
        ``ISA.X86.VerifyWitness.resume_direction),
      (``ISA.X86.Verify.SequencePool.KeyHash.dropCopy,
        ``ISA.X86.Verify.SequencePool.KeyHash.hashReturned),
      (``ISA.X86.Verify.SequencePool.KeyHash.dropCopy,
        ``ISA.X86.Verify.SequencePool.KeyHash.HashThrough.extend),
      (``ISA.X86.Verify.SequencePool.KeyHash.dropCopy,
        ``ISA.X86.Verify.SequencePool.KeyHash.Writing.drop),
      (``ISA.X86.Verify.SequencePool.KeyHash.Dropped.stack, ``ISA.Core.Output.Header.setFinish),
      (``ISA.X86.Verify.SequencePool.KeyHash.Dropped.stack, ``ISA.Core.StackItems.Contents.after),
      (``ISA.X86.Verify.SequencePool.KeyHash.Dropped.stack, ``ISA.Core.StackItems.restrictFresh),
      (``ISA.X86.Verify.SequencePool.KeyHash.Dropped.stack,
        ``ISA.X86.Verify.SequencePool.KeyHash.Dropped.readAt),
      (``ISA.X86.Verify.SequencePool.KeyHash.Dropped.remaining, ``ISA.Core.ScriptRange.after),
      (``ISA.X86.Verify.SequencePool.KeyHash.Dropped.remaining,
        ``ISA.X86.Verify.SequencePool.KeyHash.Dropped.readAt),
      (``ISA.X86.Verify.SequencePool.KeyHash.Dropped.retained,
        ``ISA.X86.Verify.SequencePool.KeyHash.Dropped.readAt),
      (``ISA.X86.Verify.SequencePool.replacementAt, ``ISA.X86.Verify.SequencePool.respond),
      (``ISA.X86.Verify.SequencePool.replacementAt, ``ISA.X86.VerifyWitness.resume),
      (``ISA.X86.Verify.SequencePool.replacementAt, ``ISA.Core.SequencePool.payload),
      (``ISA.X86.Eval.Hash.reserve, ``ISA.X86.checked_arrives_block),
      (``ISA.X86.Eval.Hash.reserve, ``ISA.X86.Eval.mapStore),
      (``ISA.X86.Eval.Hash.transfer, ``ISA.X86.checked_arrives_block),
      (``ISA.X86.Eval.Hash.transfer, ``ISA.X86.Eval.mapStore),
      (``ISA.X86.Eval.Hash.transfer, ``ISA.X86.Eval.Payload.sparePrepared_frame),
      (``ISA.X86.Verify.SequencePool.KeyHash.Removed.allocate, ``ISA.X86.Eval.Hash.reserve),
      (``ISA.X86.Verify.SequencePool.KeyHash.Removed.allocate, ``ISA.X86.Eval.Hash.allocateCode_eq),
      (``ISA.X86.Verify.SequencePool.KeyHash.Removed.allocate,
        ``ISA.X86.Verify.SequencePool.KeyHash.libraryEntry),
      (``ISA.X86.Verify.SequencePool.KeyHash.Removed.allocate,
        ``ISA.X86.Verify.SequencePool.replacementAt),
      (``ISA.X86.Verify.SequencePool.KeyHash.Removed.allocate,
        ``ISA.X86.Verify.SequencePool.Supply.path),
      (``ISA.X86.Verify.SequencePool.KeyHash.Removed.allocate,
        ``ISA.Core.SequencePool.Reserved.payloadFresh),
      (``ISA.X86.Verify.SequencePool.KeyHash.Removed.allocate, ``ISA.X86.VerifyWitness.resume_abi),
      (``ISA.X86.Verify.SequencePool.KeyHash.Removed.allocate,
        ``ISA.X86.VerifyWitness.resume_direction),
      (``ISA.X86.Verify.SequencePool.KeyHash.Recycled.transfer, ``ISA.X86.Eval.Hash.transfer),
      (``ISA.X86.Verify.SequencePool.KeyHash.Recycled.transfer,
        ``ISA.X86.Eval.Hash.transferCode_eq),
      (``ISA.X86.Verify.SequencePool.KeyHash.Recycled.transfer,
        ``ISA.X86.Verify.SequencePool.KeyHash.libraryEntry),
      (``ISA.X86.Verify.SequencePool.KeyHash.Recycled.transfer,
        ``ISA.X86.Verify.SequencePool.KeyHash.Recycled.frame),
      (``ISA.X86.Verify.SequencePool.KeyHash.Recycled.transfer,
        ``ISA.X86.Verify.SequencePool.KeyHash.SlotFrame.digest),
      (``ISA.X86.Verify.SequencePool.KeyHash.AtTransfer.frame,
        ``ISA.X86.Eval.Payload.sparePrepared_frame),
      (``ISA.X86.Verify.SequencePool.KeyHash.AtTransfer.moveHash,
        ``ISA.X86.Verify.SequencePool.KeyHash.survivorSpan),
      (``ISA.X86.Verify.SequencePool.KeyHash.AtTransfer.moveHash,
        ``ISA.X86.Verify.SequencePool.KeyHash.Recycled.frame),
      (``ISA.X86.Verify.SequencePool.KeyHash.AtTransfer.moveHash,
        ``ISA.X86.Verify.SequencePool.KeyHash.AtTransfer.frame),
      (``ISA.X86.Verify.SequencePool.KeyHash.AtTransfer.moveHash,
        ``ISA.X86.Verify.SequencePool.KeyHash.SlotFrame.digest),
      (``ISA.X86.Verify.SequencePool.KeyHash.AtTransfer.moveHash,
        ``ISA.X86.Eval.Payload.spareInitial),
      (``ISA.X86.Verify.SequencePool.KeyHash.AtTransfer.moveHash, ``ISA.X86.Memmove.invoke),
      (``ISA.X86.Verify.SequencePool.KeyHash.AtTransfer.moveHash,
        ``ISA.X86.Verify.SequencePool.library),
      (``ISA.X86.Verify.SequencePool.KeyHash.AtTransfer.moveHash,
        ``ISA.X86.Verify.SequencePool.Supply.moved),
      (``ISA.X86.Eval.Hash.install, ``ISA.X86.checked_arrives_block),
      (``ISA.X86.Eval.Hash.install, ``ISA.X86.Eval.mapStore),
      (``ISA.X86.Eval.Hash.resume, ``ISA.X86.checked_arrives_block),
      (``ISA.X86.Verify.SequencePool.KeyHash.Transferred.kept,
        ``ISA.X86.Verify.SequencePool.KeyHash.AtTransfer.frame),
      (``ISA.X86.Verify.SequencePool.KeyHash.Transferred.kept,
        ``ISA.X86.Verify.SequencePool.KeyHash.Recycled.frame),
      (``ISA.X86.Verify.SequencePool.KeyHash.DuringCopy.retained,
        ``ISA.X86.Verify.SequencePool.KeyHash.DuringCopy.low),
      (``ISA.X86.Verify.SequencePool.KeyHash.DuringCopy.stack,
        ``ISA.X86.Verify.SequencePool.KeyHash.DuringCopy.low),
      (``ISA.X86.Verify.SequencePool.KeyHash.DuringCopy.stack,
        ``ISA.Core.StackItems.Contents.after),
      (``ISA.X86.Verify.SequencePool.KeyHash.Transferred.prepared,
        ``ISA.X86.Verify.SequencePool.KeyHash.Transferred.kept),
      (``ISA.X86.Verify.SequencePool.KeyHash.Transferred.prepared,
        ``ISA.X86.Verify.SequencePool.KeyHash.DuringCopy.retained),
      (``ISA.X86.Verify.SequencePool.KeyHash.Transferred.prepared,
        ``ISA.X86.Verify.SequencePool.KeyHash.DuringCopy.low),
      (``ISA.X86.Verify.SequencePool.KeyHash.Transferred.prepared,
        ``ISA.X86.Verify.SequencePool.KeyHash.DuringCopy.stack),
      (``ISA.X86.Verify.SequencePool.KeyHash.Transferred.prepared,
        ``ISA.X86.Verify.SequencePool.KeyHash.Control.after),
      (``ISA.X86.Verify.SequencePool.KeyHash.Transferred.prepared, ``ISA.Core.ScriptRange.after),
      (``ISA.X86.Verify.SequencePool.KeyHash.Transferred.release, ``ISA.X86.Eval.Hash.install),
      (``ISA.X86.Verify.SequencePool.KeyHash.Transferred.release, ``ISA.X86.Eval.Hash.stackCode_eq),
      (``ISA.X86.Verify.SequencePool.KeyHash.Transferred.release,
        ``ISA.X86.Verify.SequencePool.KeyHash.libraryEntry),
      (``ISA.X86.Verify.SequencePool.KeyHash.Transferred.release,
        ``ISA.X86.Verify.SequencePool.deleteAt),
      (``ISA.X86.Verify.SequencePool.KeyHash.Transferred.release,
        ``ISA.Core.SequencePool.Earlier.append),
      (``ISA.X86.Verify.SequencePool.KeyHash.Transferred.release,
        ``ISA.Core.SequencePool.reader_fresh),
      (``ISA.X86.Verify.SequencePool.KeyHash.Transferred.release,
        ``ISA.X86.VerifyWitness.resume_abi),
      (``ISA.X86.Verify.SequencePool.KeyHash.Transferred.release,
        ``ISA.X86.Verify.SequencePool.Supply.delete),
      (``ISA.X86.Verify.SequencePool.KeyHash.Released.header, ``ISA.Core.Output.Header.setFinish),
      (``ISA.X86.Verify.SequencePool.KeyHash.Released.item, ``ISA.Core.Output.Header.setFinish),
      (``ISA.X86.Verify.SequencePool.KeyHash.Released.item,
        ``ISA.X86.Verify.SequencePool.KeyHash.Released.readAt),
      (``ISA.X86.Verify.SequencePool.KeyHash.Released.stack,
        ``ISA.X86.Verify.SequencePool.KeyHash.Released.item),
      (``ISA.X86.Verify.SequencePool.KeyHash.Released.stack,
        ``ISA.X86.Verify.SequencePool.KeyHash.Released.header),
      (``ISA.X86.Verify.SequencePool.KeyHash.Released.stack,
        ``ISA.X86.Verify.SequencePool.KeyHash.Released.readAt),
      (``ISA.X86.Verify.SequencePool.KeyHash.Released.stack,
        ``ISA.Core.StackItems.Owned.appendWithArray),
      (``ISA.X86.Verify.SequencePool.KeyHash.Released.stack, ``ISA.Core.StackItems.Contents.append),
      (``ISA.X86.Verify.SequencePool.KeyHash.Released.retained,
        ``ISA.X86.Verify.SequencePool.KeyHash.Released.readAt),
      (``ISA.X86.Verify.SequencePool.KeyHash.Released.remaining,
        ``ISA.X86.Verify.SequencePool.KeyHash.Released.readAt),
      (``ISA.X86.Verify.SequencePool.KeyHash.Released.remaining, ``ISA.Core.ScriptRange.after),
      (``ISA.X86.Verify.SequencePool.KeyHash.Released.depth,
        ``ISA.X86.Verify.SequencePool.KeyHash.Released.header),
      (``ISA.X86.Verify.SequencePool.KeyHash.Released.depth,
        ``ISA.X86.Verify.SequencePool.KeyHash.Released.retained),
      (``ISA.X86.Verify.SequencePool.KeyHash.Released.depth,
        ``ISA.X86.Verify.SequencePool.KeyHash.Control.after),
      (``ISA.X86.Verify.SequencePool.KeyHash.Released.depth, ``ISA.X86.Eval.Hash.resume),
      (``ISA.X86.Verify.SequencePool.KeyHash.Released.depth, ``ISA.X86.Eval.Hash.stackCode_eq),
      (``ISA.X86.Verify.SequencePool.KeyHash.Released.depth, ``ISA.X86.Eval.limit),
      (``ISA.X86.Verify.SequencePool.KeyHash.CopyPath.complete,
        ``ISA.X86.Verify.SequencePool.KeyHash.Transferred.prepared),
      (``ISA.X86.Verify.SequencePool.KeyHash.CopyPath.complete,
        ``ISA.X86.Verify.SequencePool.KeyHash.Transferred.release),
      (``ISA.X86.Verify.SequencePool.KeyHash.CopyPath.complete,
        ``ISA.X86.Verify.SequencePool.KeyHash.Released.stack),
      (``ISA.X86.Verify.SequencePool.KeyHash.CopyPath.complete,
        ``ISA.X86.Verify.SequencePool.KeyHash.Released.remaining),
      (``ISA.X86.Verify.SequencePool.KeyHash.CopyPath.complete,
        ``ISA.X86.Verify.SequencePool.KeyHash.Released.retained),
      (``ISA.X86.Verify.SequencePool.KeyHash.CopyPath.complete,
        ``ISA.X86.Verify.SequencePool.KeyHash.Released.depth),
      (``ISA.X86.Verify.SequencePool.KeyHash.CopyPath.complete,
        ``ISA.X86.Verify.SequencePool.KeyHash.Control.after),
      (``ISA.X86.Verify.SequencePool.KeyHash.HashComplete.external,
        ``ISA.X86.Verify.SequencePool.KeyHash.Released.readAt),
      (``ISA.X86.Verify.SequencePool.KeyHash.HashComplete.external,
        ``ISA.X86.Verify.SequencePool.KeyHash.Transferred.kept),
      (``ISA.X86.Verify.SequencePool.KeyHash.HashComplete.external,
        ``ISA.X86.Verify.SequencePool.KeyHash.DuringCopy.low),
      (``ISA.X86.Verify.SequencePool.KeyHash.HashComplete.external,
        ``ISA.X86.Verify.SequencePool.KeyHash.Dropped.readAt),
      (``ISA.X86.Verify.SequencePool.KeyHash.External.text, ``ISA.X86.Eval.Payload.textAway),
      (``ISA.X86.Verify.SequencePool.KeyHash.Writing.external,
        ``ISA.X86.Verify.SequencePool.KeyHash.HashComplete.external),
      (``ISA.X86.Verify.SequencePool.KeyHash.Writing.external,
        ``ISA.X86.Verify.SequencePool.KeyHash.digestFrame),
      (``ISA.X86.Verify.SequencePool.KeyHash.Writing.external,
        ``ISA.X86.Verify.SequencePool.KeyHash.DigestFrame.extend),
      (``ISA.X86.Verify.SequencePool.KeyHash.Writing.external,
        ``ISA.X86.Verify.LockStack.readsAfterDup),
      (``ISA.X86.Verify.SequencePool.KeyHash.Writing.external,
        ``ISA.X86.Eval.Copy.NopWrites.externalRead),
      (``ISA.X86.Verify.SequencePool.KeyHash.externalCode,
        ``ISA.X86.Verify.SequencePool.KeyHash.External.text),
      (``ISA.X86.Verify.SequencePool.KeyHash.Source.inputs,
        ``ISA.X86.Verify.SequencePool.KeyHash.externalGuard),
      (``ISA.X86.Verify.SequencePool.KeyHash.Source.inputs,
        ``ISA.X86.Verify.SequencePool.KeyHash.externalCode),
      (``ISA.X86.Verify.SequencePool.KeyHash.Source.inputs, ``ISA.X86.Eval.Payload.Inputs.forNext),
      (``ISA.X86.Verify.SequencePool.KeyHash.literalRead, ``BtcLean.Script.Token.read_pushEncoding),
      (``ISA.X86.Verify.SequencePool.KeyHash.LiteralFrame.after,
        ``ISA.X86.Verify.SequencePool.KeyHash.Source.after),
      (``ISA.X86.Verify.SequencePool.KeyHash.LiteralFrame.after,
        ``ISA.X86.Verify.SequencePool.KeyHash.externalCode),
      (``ISA.X86.Verify.SequencePool.KeyHash.LiteralFrame.after, ``ISA.X86.Eval.Retained.after),
      (``ISA.X86.Verify.SequencePool.KeyHash.Writing.literalFrame,
        ``ISA.X86.Verify.SequencePool.KeyHash.Writing.external),
      (``ISA.X86.Verify.SequencePool.KeyHash.LiteralFrame.advance, ``ISA.X86.Eval.advance),
      (``ISA.X86.Verify.SequencePool.KeyHash.LiteralFrame.advance,
        ``ISA.X86.Verify.SequencePool.KeyHash.LiteralFrame.after),
      (``ISA.X86.Verify.SequencePool.KeyHash.Looped.stack, ``ISA.X86.Verify.MainStack.after),
      (``ISA.X86.Verify.SequencePool.KeyHash.Looped.stack, ``ISA.Core.Output.Header.after),
      (``ISA.X86.Verify.SequencePool.KeyHash.HashComplete.advance,
        ``ISA.X86.Verify.SequencePool.KeyHash.Writing.literalFrame),
      (``ISA.X86.Verify.SequencePool.KeyHash.HashComplete.advance,
        ``ISA.X86.Verify.SequencePool.KeyHash.LiteralFrame.advance),
      (``ISA.X86.Verify.SequencePool.KeyHash.HashComplete.advance,
        ``ISA.X86.Verify.SequencePool.KeyHash.Looped.stack),
      (``ISA.X86.Verify.SequencePool.KeyHash.HashComplete.advance,
        ``ISA.X86.Verify.SequencePool.Supply.path),
      (``ISA.X86.Verify.SequencePool.KeyHash.HashComplete.advance, ``ISA.Core.ScriptRange.after),
      (``ISA.X86.Verify.SequencePool.KeyHash.reachCommitment,
        ``ISA.X86.Verify.SequencePool.KeyHash.stackHash),
      (``ISA.X86.Verify.SequencePool.KeyHash.reachCommitment,
        ``ISA.X86.Verify.SequencePool.KeyHash.HashThrough.extend),
      (``ISA.X86.Verify.SequencePool.KeyHash.reachCommitment,
        ``ISA.X86.Verify.SequencePool.KeyHash.HashComplete.advance),
      (``ISA.X86.Verify.SequencePool.KeyHash.Writing.earlier,
        ``ISA.X86.Verify.SequencePool.KeyHash.Writing.pool),
      (``ISA.X86.Verify.SequencePool.KeyHash.Writing.earlier,
        ``ISA.Core.SequencePool.Earlier.append),
      (``ISA.X86.Verify.SequencePool.KeyHash.literalRuntime, ``ISA.X86.Verify.SequencePool.readAt),
      (``ISA.X86.Verify.SequencePool.KeyHash.literalRuntime, ``ISA.X86.VerifyPairExample.resumed),
      (``ISA.X86.Verify.SequencePool.KeyHash.literalRuntime, ``ISA.Core.SequencePool.reader_fresh),
      (``ISA.X86.Verify.SequencePool.KeyHash.literalRuntime,
        ``ISA.Core.SequencePool.Earlier.belowReader),
      (``ISA.X86.Verify.SequencePool.KeyHash.AtCommitment.read,
        ``ISA.X86.Verify.SequencePool.KeyHash.Source.inputs),
      (``ISA.X86.Verify.SequencePool.KeyHash.AtCommitment.read,
        ``ISA.X86.Verify.SequencePool.KeyHash.literalRead),
      (``ISA.X86.Verify.SequencePool.KeyHash.AtCommitment.read,
        ``ISA.X86.Verify.SequencePool.KeyHash.literalRuntime),
      (``ISA.X86.Verify.SequencePool.KeyHash.AtCommitment.read, ``ISA.X86.Eval.Payload.read),
      (``ISA.X86.Verify.SequencePool.KeyHash.AtCommitment.read,
        ``ISA.X86.Verify.SequencePool.Supply.reader),
      (``ISA.X86.Verify.SequencePool.KeyHash.LiteralRead.state,
        ``ISA.X86.Verify.SequencePool.KeyHash.Source.inputs),
      (``ISA.X86.Verify.SequencePool.KeyHash.LiteralRead.state, ``ISA.X86.Eval.Payload.Kept.slot),
      (``ISA.X86.Verify.SequencePool.KeyHash.LiteralRead.state,
        ``ISA.X86.Eval.Payload.Sequence.Stack.after),
      (``ISA.X86.Verify.SequencePool.KeyHash.LiteralRead.state,
        ``ISA.X86.Verify.SequencePool.KeyHash.LiteralFrame.after),
      (``ISA.X86.Verify.SequencePool.KeyHash.LiteralRead.state, ``ISA.Core.ScriptRange.drop),
      (``ISA.X86.Verify.SequencePool.KeyHash.LiteralRead.state, ``ISA.Core.ScriptRange.after),
      (``ISA.X86.Verify.SequencePool.inplace, ``ISA.X86.Verify.SequencePool.Supply.payloadCall),
      (``ISA.X86.Verify.SequencePool.inplace, ``ISA.X86.Verify.SequencePool.Supply.payload),
      (``ISA.X86.Verify.SequencePool.Layout.insert, ``ISA.X86.Verify.SequencePool.inplace),
      (``ISA.X86.Verify.SequencePool.KeyHash.LiteralReady.room,
        ``ISA.X86.Verify.SequencePool.KeyHash.Source.inputs),
      (``ISA.X86.Verify.SequencePool.KeyHash.LiteralReady.room,
        ``ISA.X86.Verify.SequencePool.KeyHash.LiteralReady.space),
      (``ISA.X86.Verify.SequencePool.KeyHash.LiteralReady.room, ``ISA.Core.StackItems.prior),
      (``ISA.X86.Verify.SequencePool.KeyHash.LiteralReady.push,
        ``ISA.X86.Verify.SequencePool.KeyHash.LiteralReady.room),
      (``ISA.X86.Verify.SequencePool.KeyHash.LiteralReady.push,
        ``ISA.X86.Verify.SequencePool.inplace),
      (``ISA.X86.Verify.SequencePool.KeyHash.LiteralReady.push, ``ISA.X86.Eval.Payload.sparePush),
      (``ISA.X86.Verify.SequencePool.KeyHash.LiteralReady.push,
        ``ISA.X86.Eval.Payload.Sequence.SpillRuntime.fresh),
      (``ISA.X86.Verify.SequencePool.KeyHash.LiteralReady.push,
        ``ISA.X86.Verify.SequencePool.Supply.payload),
      (``ISA.X86.Verify.SequencePool.KeyHash.LiteralReady.push,
        ``ISA.X86.Verify.SequencePool.Supply.moved),
      (``ISA.X86.Verify.SequencePool.KeyHash.LiteralReady.push,
        ``ISA.X86.Verify.SequencePool.Supply.path),
      (``ISA.X86.Verify.SequencePool.KeyHash.LiteralPush.kept,
        ``ISA.X86.Eval.Payload.Sequence.keepSpan),
      (``ISA.X86.Verify.SequencePool.KeyHash.LiteralPush.stored,
        ``ISA.X86.Verify.SequencePool.KeyHash.LiteralPush.kept),
      (``ISA.X86.Verify.SequencePool.KeyHash.LiteralPush.stored,
        ``ISA.X86.Verify.SequencePool.KeyHash.LiteralReady.space),
      (``ISA.X86.Verify.SequencePool.KeyHash.LiteralPush.stored,
        ``ISA.Core.StackItems.Owned.withReader),
      (``ISA.X86.Verify.SequencePool.KeyHash.LiteralPush.stored,
        ``ISA.Core.StackItems.Owned.appendWithArray),
      (``ISA.X86.Verify.SequencePool.KeyHash.LiteralPush.stored,
        ``ISA.Core.StackItems.Contents.append),
      (``ISA.X86.Verify.SequencePool.KeyHash.LiteralPush.stored,
        ``ISA.X86.Eval.Payload.Sequence.Stack.inserted),
      (``ISA.X86.Verify.SequencePool.KeyHash.LiteralPush.main,
        ``ISA.X86.Verify.SequencePool.KeyHash.LiteralPush.stored),
      (``ISA.X86.Verify.SequencePool.KeyHash.LiteralPush.updated,
        ``ISA.X86.Verify.SequencePool.KeyHash.LiteralFrame.after),
      (``ISA.X86.Verify.SequencePool.KeyHash.LiteralPush.updated,
        ``ISA.X86.Verify.SequencePool.KeyHash.LiteralReady.space),
      (``ISA.X86.Verify.SequencePool.KeyHash.LiteralPush.updated, ``ISA.Core.ScriptRange.after),
      (``ISA.X86.Verify.SequencePool.KeyHash.LiteralPush.check,
        ``ISA.X86.Verify.SequencePool.KeyHash.LiteralPush.updated),
      (``ISA.X86.Verify.SequencePool.KeyHash.LiteralPush.check,
        ``ISA.X86.Verify.SequencePool.KeyHash.LiteralPush.main),
      (``ISA.X86.Verify.SequencePool.KeyHash.LiteralPush.check,
        ``ISA.X86.Eval.Payload.SpareReady.check),
      (``ISA.X86.Verify.SequencePool.KeyHash.PushedCommitment.pair,
        ``ISA.Core.StackItems.Owned.span),
      (``ISA.X86.Verify.SequencePool.KeyHash.PushedCommitment.pair,
        ``BtcLean.Hash160.hash160_length),
      (``ISA.X86.Verify.SequencePool.KeyHash.LiteralPlaced.advance,
        ``ISA.X86.Verify.SequencePool.KeyHash.LiteralFrame.advance),
      (``ISA.X86.Verify.SequencePool.KeyHash.LiteralPlaced.advance,
        ``ISA.X86.Verify.SequencePool.KeyHash.Looped.stack),
      (``ISA.X86.Verify.SequencePool.KeyHash.LiteralPlaced.advance,
        ``ISA.X86.Verify.SequencePool.Supply.path),
      (``ISA.X86.Verify.SequencePool.KeyHash.LiteralPlaced.advance, ``ISA.Core.Output.Header.after),
      (``ISA.X86.Verify.SequencePool.KeyHash.LiteralPlaced.advance, ``ISA.Core.ScriptRange.after),
      (``ISA.X86.Verify.SequencePool.KeyHash.EqualLoop.invoke,
        ``ISA.X86.Verify.SequencePool.KeyHash.Source.inputs),
      (``ISA.X86.Verify.SequencePool.KeyHash.EqualLoop.invoke, ``ISA.X86.Eval.Reader.enterWith),
      (``ISA.X86.Verify.SequencePool.KeyHash.EqualLoop.read,
        ``ISA.X86.Verify.SequencePool.KeyHash.EqualLoop.invoke),
      (``ISA.X86.Verify.SequencePool.KeyHash.EqualLoop.read,
        ``ISA.X86.Verify.SequencePool.KeyHash.Source.inputs),
      (``ISA.X86.Verify.SequencePool.KeyHash.EqualLoop.read,
        ``ISA.X86.Eval.Payload.Sequence.readToken),
      (``ISA.X86.Verify.SequencePool.KeyHash.EqualLoop.read, ``ISA.X86.Eval.Payload.Inputs.extend),
      (``ISA.X86.Verify.SequencePool.KeyHash.EqualRead.preserved,
        ``ISA.X86.Verify.SequencePool.KeyHash.Source.inputs),
      (``ISA.X86.Verify.SequencePool.KeyHash.EqualRead.preserved,
        ``ISA.X86.Verify.SequencePool.KeyHash.LiteralFrame.after),
      (``ISA.X86.Verify.SequencePool.KeyHash.EqualRead.preserved, ``ISA.X86.Eval.Payload.Kept.slot),
      (``ISA.X86.Verify.SequencePool.KeyHash.EqualRead.preserved,
        ``ISA.X86.Eval.Payload.Sequence.Stack.after),
      (``ISA.X86.Verify.SequencePool.KeyHash.EqualRead.preserved,
        ``ISA.X86.Verify.SequencePool.Supply.path),
      (``ISA.X86.Verify.SequencePool.KeyHash.EqualRead.preserved, ``ISA.Core.ScriptRange.after),
      (``ISA.X86.Eval.Equal.mask, ``ISA.X86.checked_arrives_block),
      (``ISA.X86.Eval.Equal.mask, ``ISA.X86.Instruction.btReg),
      (``ISA.X86.Eval.Equal.route, ``ISA.X86.Eval.chargeCounted),
      (``ISA.X86.Eval.Equal.route, ``ISA.X86.Eval.Equal.mask),
      (``ISA.X86.Eval.Equal.route, ``ISA.X86.Eval.jumpWithOpcode),
      (``ISA.X86.Eval.Equal.route, ``ISA.X86.Eval.jumpOffset),
      (``ISA.X86.Verify.SequencePool.KeyHash.Source.equalTable,
        ``ISA.X86.Verify.SequencePool.Dup.tableFor),
      (``ISA.X86.Verify.SequencePool.KeyHash.Source.equalTable, ``ISA.X86.Verify.DupTable.atCall),
      (``ISA.X86.Verify.SequencePool.KeyHash.EqualReady.dispatch,
        ``ISA.X86.Verify.SequencePool.KeyHash.Source.equalTable),
      (``ISA.X86.Verify.SequencePool.KeyHash.EqualReady.dispatch, ``ISA.X86.Eval.Equal.route),
      (``ISA.X86.Verify.SequencePool.KeyHash.EqualReady.dispatch, ``ISA.X86.Verify.MainStack.after),
      (``ISA.X86.Verify.SequencePool.KeyHash.EqualReady.dispatch,
        ``ISA.X86.Verify.SequencePool.Supply.path),
      (``ISA.X86.Verify.SequencePool.KeyHash.EqualReady.dispatch, ``ISA.Core.Output.Header.after),
      (``ISA.X86.Verify.SequencePool.KeyHash.EqualReady.dispatch, ``ISA.Core.ScriptRange.after),
      (``ISA.X86.Verify.SequencePool.comparison, ``ISA.X86.Verify.SequencePool.ordered),
      (``ISA.X86.Verify.SequencePool.comparison, ``ISA.RV64.EngineWitness.Segment.mapped),
      (``ISA.X86.Verify.SequencePool.comparison, ``ISA.RV64.EngineWitness.Segment.readField),
      (``ISA.X86.Eval.Equal.locate, ``ISA.X86.checked_arrives_block),
      (``ISA.X86.Eval.Equal.operands, ``ISA.X86.checked_arrives_block),
      (``ISA.X86.Eval.Equal.call, ``ISA.X86.checked_arrives_block),
      (``ISA.X86.Eval.Equal.throughStub, ``ISA.X86.checked_arrives_block),
      (``ISA.X86.Eval.Equal.request, ``ISA.X86.Eval.Equal.locate),
      (``ISA.X86.Eval.Equal.request, ``ISA.X86.Eval.Equal.operands),
      (``ISA.X86.Eval.Equal.request, ``ISA.X86.Eval.Equal.call),
      (``ISA.X86.Eval.Equal.request, ``ISA.X86.Eval.Equal.bounds_eq),
      (``ISA.X86.Eval.Equal.request, ``ISA.X86.Eval.Equal.loads_eq),
      (``ISA.X86.Eval.Equal.request, ``ISA.X86.Eval.Equal.invoke_eq),
      (``ISA.X86.Verify.SequencePool.KeyHash.Source.comparison,
        ``ISA.X86.Verify.SequencePool.comparison),
      (``ISA.X86.Verify.SequencePool.KeyHash.Source.comparison, ``ISA.Core.SplitScript.frame),
      (``ISA.X86.Verify.SequencePool.KeyHash.Source.comparison,
        ``ISA.X86.Verify.SequencePool.KeyHash.externalCode),
      (``ISA.X86.Verify.SequencePool.KeyHash.EqualAt.comparison,
        ``ISA.X86.Verify.SequencePool.KeyHash.Source.comparison),
      (``ISA.X86.Verify.SequencePool.KeyHash.EqualAt.comparison, ``ISA.X86.Eval.preserve),
      (``ISA.X86.Verify.SequencePool.KeyHash.AtEqualVerify.request,
        ``ISA.X86.Verify.SequencePool.KeyHash.EqualAt.comparison),
      (``ISA.X86.Verify.SequencePool.KeyHash.AtEqualVerify.request, ``ISA.X86.Eval.Equal.request),
      (``ISA.X86.Verify.SequencePool.KeyHash.AtEqualVerify.request,
        ``ISA.X86.Eval.Equal.throughStub),
      (``ISA.X86.Verify.SequencePool.KeyHash.AtEqualVerify.request, ``ISA.X86.Eval.preserve),
      (``ISA.X86.Verify.SequencePool.KeyHash.AtEqualVerify.operands,
        ``BtcLean.Hash160.hash160_length),
      (``ISA.X86.Verify.SequencePool.KeyHash.CompareReply.zero, ``ISA.Core.Memcmp.Response.zero),
      (``ISA.X86.firstDecode_bounded, ``ISA.X86.decodeExact_bounded),
      (``ISA.X86.firstDecode_bounded, ``ISA.X86.firstDecode),
      (``ISA.X86.CheckedTrace.direction, ``ISA.X86.execute_slot),
      (``ISA.X86.CheckedTrace.direction, ``ISA.X86.firstDecode_bounded),
      (``ISA.X86.Eval.Equal.test, ``ISA.X86.checked_arrives_block),
      (``ISA.X86.Verify.SequencePool.KeyHash.PushedCommitment.direction,
        ``ISA.X86.VerifyWitness.resume_direction),
      (``ISA.X86.Verify.SequencePool.KeyHash.PushedCommitment.direction,
        ``ISA.X86.CheckedTrace.direction),
      (``ISA.X86.Verify.SequencePool.KeyHash.PushedCommitment.direction,
        ``ISA.X86.Verify.SequencePool.respond),
      (``ISA.X86.Verify.SequencePool.KeyHash.AtCompare.library,
        ``ISA.X86.Verify.SequencePool.KeyHash.libraryEntry),
      (``ISA.X86.Verify.SequencePool.KeyHash.AtCompare.library,
        ``ISA.X86.Verify.SequencePool.KeyHash.PushedCommitment.direction),
      (``ISA.X86.Verify.SequencePool.KeyHash.AtCompare.library, ``ISA.X86.CheckedTrace.direction),
      (``ISA.X86.Verify.SequencePool.KeyHash.AtCompare.returned,
        ``ISA.X86.Verify.SequencePool.KeyHash.AtCompare.library),
      (``ISA.X86.Verify.SequencePool.KeyHash.AtCompare.returned,
        ``ISA.X86.Verify.SequencePool.KeyHash.LibraryEntry.resumed),
      (``ISA.X86.Verify.SequencePool.KeyHash.AtCompare.test,
        ``ISA.X86.Verify.SequencePool.KeyHash.externalCode),
      (``ISA.X86.Verify.SequencePool.KeyHash.AtCompare.test, ``ISA.X86.Eval.preserve),
      (``ISA.X86.Verify.SequencePool.KeyHash.AtCompare.test, ``ISA.X86.Eval.Equal.test),
      (``ISA.X86.Verify.SequencePool.KeyHash.AtCompare.test, ``ISA.X86.Eval.Equal.choose_eq),
      (``ISA.X86.Verify.SequencePool.KeyHash.AtCompare.test, ``ISA.X86.Verify.MainStack.after),
      (``ISA.X86.Verify.SequencePool.KeyHash.AtCompare.test, ``ISA.Core.ScriptRange.after),
      (``ISA.X86.Verify.SequencePool.KeyHash.AtCompare.test, ``ISA.X86.CheckedTrace.direction),
      (``ISA.X86.Verify.SequencePool.KeyHash.existsBoundSigCall,
        ``ISA.X86.Verify.SequencePool.KeyHash.reachBoundSigCall),
      (``ISA.X86.Verify.SequencePool.KeyHash.existsBoundSigCall,
        ``ISA.X86.Verify.SequencePool.KeyHash.ComparedThrough.witness),
      (``ISA.X86.Verify.SequencePool.KeyHash.reachBoundSigCall,
        ``ISA.X86.Verify.SequencePool.KeyHash.reachSigCall),
      (``ISA.X86.Verify.SequencePool.KeyHash.reachBoundSigCall,
        ``ISA.X86.Verify.SequencePool.KeyHash.HashThrough.extend),
      (``ISA.X86.Verify.SequencePool.KeyHash.reachBoundSigCall,
        ``ISA.X86.Verify.SequencePool.KeyHash.AtEqualVerify.inputs),
      (``ISA.X86.Verify.SequencePool.KeyHash.reachBoundSigCall,
        ``ISA.X86.Verify.SequencePool.KeyHash.Writing.inputs),
      (``ISA.X86.Verify.SequencePool.KeyHash.reachBoundSigCall,
        ``ISA.X86.Verify.SequencePool.KeyHash.AtSigCall.bind),
      (``ISA.X86.Verify.SequencePool.KeyHash.ComparedThrough.witness,
        ``ISA.X86.Verify.SequencePool.KeyHash.AtCompare.possible),
      (``ISA.X86.Verify.SequencePool.KeyHash.AtSigCall.bind,
        ``ISA.X86.Verify.SequencePool.KeyHash.AtCheckSig.inputs),
      (``ISA.X86.Verify.SequencePool.KeyHash.AtSigCall.bind,
        ``ISA.X86.Verify.SequencePool.KeyHash.Source.program),
      (``ISA.X86.Verify.SequencePool.KeyHash.AtSigCall.bind,
        ``ISA.X86.Verify.SequencePool.KeyHash.AtSigCall.flags),
      (``ISA.X86.Verify.SequencePool.KeyHash.AtSigCall.bind,
        ``ISA.X86.Verify.SequencePool.KeyHash.AtSigCall.context),
      (``ISA.X86.Verify.SequencePool.KeyHash.AtSigCall.bind,
        ``ISA.X86.Verify.SequencePool.KeyHash.AtSigCall.checker),
      (``ISA.X86.Verify.SequencePool.KeyHash.AtSigCall.bind,
        ``ISA.X86.Verify.SequencePool.KeyHash.AtSigCall.script),
      (``ISA.X86.Verify.SequencePool.KeyHash.Source.program, ``ISA.Spend.keyHashEncoding),
      (``ISA.X86.Verify.SequencePool.KeyHash.Source.program, ``ISA.Core.ScriptRange.after),
      (``ISA.X86.Verify.SequencePool.KeyHash.AtCheckSig.inputs,
        ``ISA.X86.Verify.SequencePool.KeyHash.PassedEqual.reads),
      (``ISA.X86.Verify.SequencePool.KeyHash.AtCheckSig.inputs,
        ``ISA.X86.Verify.SequencePool.KeyHash.SigAt.carry),
      (``ISA.X86.Verify.SequencePool.KeyHash.AtCheckSig.inputs,
        ``ISA.X86.Verify.SequencePool.KeyHash.CheckerInputs.after),
      (``ISA.X86.Verify.SequencePool.KeyHash.AtEqualVerify.inputs,
        ``ISA.X86.Verify.SequencePool.KeyHash.HashComplete.inputs),
      (``ISA.X86.Verify.SequencePool.KeyHash.AtEqualVerify.inputs,
        ``ISA.X86.Verify.SequencePool.KeyHash.LiteralPush.kept),
      (``ISA.X86.Verify.SequencePool.KeyHash.AtEqualVerify.inputs,
        ``ISA.X86.Verify.SequencePool.KeyHash.LiteralReady.space),
      (``ISA.X86.Verify.SequencePool.KeyHash.HashComplete.inputs,
        ``ISA.X86.Verify.SequencePool.KeyHash.Released.retained),
      (``ISA.X86.Verify.SequencePool.KeyHash.HashComplete.inputs,
        ``ISA.X86.Verify.SequencePool.KeyHash.Dropped.retained),
      (``ISA.X86.Verify.SequencePool.KeyHash.HashComplete.inputs,
        ``ISA.X86.Verify.SequencePool.KeyHash.CheckerInputs.after),
      (``ISA.X86.Verify.SequencePool.KeyHash.Writing.inputs,
        ``ISA.X86.Verify.SequencePool.KeyHash.CheckerInputs.after),
      (``ISA.X86.Verify.SequencePool.KeyHash.Writing.inputs,
        ``ISA.X86.Verify.SequencePool.KeyHash.digestFrame),
      (``ISA.X86.Verify.SequencePool.KeyHash.Writing.inputs,
        ``ISA.X86.Verify.SequencePool.KeyHash.DigestFrame.extend),
      (``ISA.X86.Verify.SequencePool.KeyHash.Writing.inputs,
        ``ISA.X86.Verify.SequencePool.KeyHash.DigestFrame.slot),
      (``ISA.X86.Verify.SequencePool.KeyHash.Writing.inputs, ``ISA.X86.Eval.InputSlots),
      (``ISA.X86.Verify.DupPrefix.copyKey, ``ISA.X86.Eval.InputSlots),
      (``ISA.X86.Eval.Dup.enterPrefix, ``ISA.WithInputs.intro),
      (``ISA.X86.Eval.Dup.enterPrefix, ``ISA.X86.Eval.firstTokenCount),
      (``ISA.X86.Eval.firstTokenCount, ``ISA.WithInputs.intro),
      (``ISA.X86.Eval.firstTokenCount, ``ISA.X86.Eval.firstIterationCount),
      (``ISA.X86.Eval.firstIterationCounters, ``ISA.WithInputs.intro),
      (``ISA.X86.Eval.beginLoop, ``ISA.WithInputs.intro),
      (``ISA.X86.Eval.versionSlots, ``ISA.WithInputs.intro),
      (``ISA.X86.Verify.SequencePool.KeyHash.reachSigCall,
        ``ISA.X86.Verify.SequencePool.KeyHash.reachCheckSig),
      (``ISA.X86.Verify.SequencePool.KeyHash.reachSigCall,
        ``ISA.X86.Verify.SequencePool.KeyHash.ComparedThrough.extend),
      (``ISA.X86.Verify.SequencePool.KeyHash.reachSigCall,
        ``ISA.X86.Verify.SequencePool.KeyHash.AtCheckSig.invoke),
      (``ISA.X86.Verify.SequencePool.KeyHash.AtCheckSig.invoke, ``ISA.X86.Eval.CheckSig.request),
      (``ISA.X86.Verify.SequencePool.KeyHash.AtCheckSig.invoke, ``ISA.X86.Eval.CheckSig.arguments),
      (``ISA.X86.Verify.SequencePool.KeyHash.AtCheckSig.invoke,
        ``ISA.X86.Verify.SequencePool.KeyHash.sigCallReads),
      (``ISA.X86.Verify.SequencePool.KeyHash.AtCheckSig.invoke,
        ``ISA.X86.Verify.SequencePool.KeyHash.Caller.after),
      (``ISA.X86.Verify.SequencePool.KeyHash.AtCheckSig.invoke,
        ``ISA.X86.Verify.SequencePool.KeyHash.Source.sigCall),
      (``ISA.X86.Verify.SequencePool.KeyHash.AtCheckSig.invoke,
        ``ISA.X86.Verify.SequencePool.KeyHash.Source.checkSigCode),
      (``ISA.X86.Verify.SequencePool.KeyHash.AtCheckSig.invoke,
        ``ISA.X86.Verify.SequencePool.KeyHash.sigCallStack),
      (``ISA.X86.Verify.SequencePool.KeyHash.AtCheckSig.invoke, ``ISA.X86.CheckedTrace.direction),
      (``ISA.X86.Verify.SequencePool.KeyHash.Source.checkSigCode,
        ``ISA.X86.Verify.SequencePool.KeyHash.Source.loaded),
      (``ISA.X86.Verify.SequencePool.KeyHash.Source.checkSigCode,
        ``ISA.X86.Verify.SequencePool.imageIndex),
      (``ISA.X86.Verify.SequencePool.KeyHash.Source.checkSigCode,
        ``ISA.RV64.EngineWitness.Segment.mapped),
      (``ISA.X86.Verify.SequencePool.KeyHash.Source.checkSigCode,
        ``ISA.EvalImages.coreAMD64EvalCheckSig),
      (``ISA.X86.Verify.SequencePool.KeyHash.Source.checkSigCode,
        ``ISA.EvalImages.coreAMD64EvalCheckSigBase),
      (``ISA.X86.Verify.SequencePool.KeyHash.Source.sigCall,
        ``ISA.X86.Verify.SequencePool.KeyHash.Source.after),
      (``ISA.X86.Verify.SequencePool.KeyHash.Source.sigCall, ``ISA.X86.Eval.CheckSig.atCallRead),
      (``ISA.X86.Verify.SequencePool.KeyHash.sigCallStack, ``ISA.X86.Verify.MainStack.after),
      (``ISA.X86.Verify.SequencePool.KeyHash.sigCallStack, ``ISA.X86.Eval.CheckSig.atCallRead),
      (``ISA.X86.Verify.SequencePool.KeyHash.sigCallReads, ``ISA.X86.Eval.CheckSig.atCallRead),
      (``ISA.X86.Verify.SequencePool.KeyHash.AtSigCall.operands,
        ``ISA.X86.Verify.MainStack.storage),
      (``ISA.X86.Verify.SequencePool.KeyHash.AtSigCall.operands, ``ISA.Core.StackItems.Owned.head),
      (``ISA.X86.Verify.SequencePool.KeyHash.AtSigCall.operands, ``ISA.Core.StackItems.Owned.tail),
      (``ISA.X86.Eval.CheckSig.request, ``ISA.X86.Eval.CheckSig.bounds_eq),
      (``ISA.X86.Eval.CheckSig.request, ``ISA.X86.Eval.CheckSig.call_eq),
      (``ISA.X86.Eval.CheckSig.request, ``ISA.X86.Eval.CheckSig.locate),
      (``ISA.X86.Eval.CheckSig.request, ``ISA.X86.Eval.CheckSig.prepare),
      (``ISA.X86.Eval.CheckSig.request, ``ISA.X86.Eval.CheckSig.invoke),
      (``ISA.X86.Eval.CheckSig.request, ``ISA.X86.Eval.CheckSig.savedRead),
      (``ISA.X86.Eval.CheckSig.request, ``ISA.X86.Eval.CheckSig.preparedRead),
      (``ISA.X86.Eval.CheckSig.request, ``ISA.X86.Eval.preserve),
      (``ISA.X86.Eval.CheckSig.arguments, ``ISA.X86.Eval.CheckSig.preparedRead),
      (``ISA.X86.Eval.CheckSig.arguments, ``BtcLean.Impl.ISA.Scan.read_eight),
      (``ISA.X86.Eval.CheckSig.locate, ``ISA.X86.checked_arrives_block),
      (``ISA.X86.Eval.CheckSig.prepare, ``ISA.X86.checked_arrives_block),
      (``ISA.X86.Eval.CheckSig.invoke, ``ISA.X86.checked_arrives_block),
      (``ISA.X86.Eval.CheckSig.invoke, ``ISA.EvalImages.coreAMD64EvalCheckSigBase),
      (``ISA.X86.Verify.SequencePool.KeyHash.reachCheckSig,
        ``ISA.X86.Verify.SequencePool.KeyHash.passComparison),
      (``ISA.X86.Verify.SequencePool.KeyHash.reachCheckSig,
        ``ISA.X86.Verify.SequencePool.KeyHash.ComparedThrough.extend),
      (``ISA.X86.Verify.SequencePool.KeyHash.reachCheckSig,
        ``ISA.X86.Verify.SequencePool.KeyHash.PassedEqual.advance),
      (``ISA.X86.Verify.SequencePool.KeyHash.reachCheckSig,
        ``ISA.X86.Verify.SequencePool.KeyHash.SigLoop.read),
      (``ISA.X86.Verify.SequencePool.KeyHash.reachCheckSig,
        ``ISA.X86.Verify.SequencePool.KeyHash.SigRead.preserved),
      (``ISA.X86.Verify.SequencePool.KeyHash.reachCheckSig,
        ``ISA.X86.Verify.SequencePool.KeyHash.SigReady.dispatch),
      (``ISA.X86.Verify.SequencePool.KeyHash.reachCheckSig,
        ``ISA.X86.Verify.SequencePool.KeyHash.SigAt.carry),
      (``ISA.X86.Verify.SequencePool.KeyHash.reachCheckSig,
        ``ISA.X86.Verify.SequencePool.KeyHash.SigReads.caller),
      (``ISA.X86.Verify.SequencePool.KeyHash.reachCheckSig,
        ``ISA.X86.Verify.SequencePool.KeyHash.SigReads.source),
      (``ISA.X86.Verify.SequencePool.KeyHash.reachCheckSig,
        ``ISA.X86.Verify.SequencePool.KeyHash.SigFields.after),
      (``ISA.X86.Verify.SequencePool.KeyHash.reachCheckSig, ``ISA.X86.CheckedTrace.direction),
      (``ISA.X86.Verify.SequencePool.KeyHash.reachCheckSig, ``ISA.X86.Eval.preserve),
      (``ISA.X86.Verify.SequencePool.KeyHash.SigAt.carry,
        ``ISA.X86.Verify.SequencePool.KeyHash.SigReads.trans),
      (``ISA.X86.Verify.SequencePool.KeyHash.SigAt.carry,
        ``ISA.X86.Verify.SequencePool.KeyHash.SigReads.increment),
      (``ISA.X86.Verify.SequencePool.KeyHash.SigAt.carry,
        ``ISA.X86.Verify.SequencePool.KeyHash.SigReads.reader),
      (``ISA.X86.Verify.SequencePool.KeyHash.SigAt.carry,
        ``ISA.X86.Verify.SequencePool.KeyHash.SigReads.charged),
      (``ISA.X86.Verify.SequencePool.KeyHash.SigReady.dispatch,
        ``ISA.X86.Verify.SequencePool.KeyHash.Source.equalTable),
      (``ISA.X86.Verify.SequencePool.KeyHash.SigReady.dispatch, ``ISA.X86.Eval.Dup.routeWithReader),
      (``ISA.X86.Verify.SequencePool.KeyHash.SigReady.dispatch, ``ISA.X86.Verify.MainStack.after),
      (``ISA.X86.Verify.SequencePool.KeyHash.SigRead.preserved,
        ``ISA.X86.Verify.SequencePool.KeyHash.SigReads.reader),
      (``ISA.X86.Verify.SequencePool.KeyHash.SigRead.preserved,
        ``ISA.X86.Verify.SequencePool.KeyHash.SigReads.source),
      (``ISA.X86.Verify.SequencePool.KeyHash.SigRead.preserved,
        ``ISA.X86.Verify.SequencePool.KeyHash.SigFields.after),
      (``ISA.X86.Verify.SequencePool.KeyHash.SigRead.preserved,
        ``ISA.X86.Eval.Payload.Sequence.Stack.after),
      (``ISA.X86.Verify.SequencePool.KeyHash.SigRead.preserved, ``ISA.X86.Eval.preserve),
      (``ISA.X86.Verify.SequencePool.KeyHash.SigLoop.read,
        ``ISA.X86.Verify.SequencePool.KeyHash.SigLoop.invoke),
      (``ISA.X86.Verify.SequencePool.KeyHash.SigLoop.read,
        ``ISA.X86.Verify.SequencePool.KeyHash.Source.inputs),
      (``ISA.X86.Verify.SequencePool.KeyHash.SigLoop.read,
        ``ISA.X86.Eval.Payload.Sequence.readToken),
      (``ISA.X86.Verify.SequencePool.KeyHash.SigLoop.invoke,
        ``ISA.X86.Verify.SequencePool.KeyHash.Source.inputs),
      (``ISA.X86.Verify.SequencePool.KeyHash.SigLoop.invoke, ``ISA.X86.Eval.Reader.enterWith),
      (``ISA.X86.Verify.SequencePool.KeyHash.PassedEqual.advance,
        ``ISA.X86.Verify.SequencePool.KeyHash.PassedEqual.fields),
      (``ISA.X86.Verify.SequencePool.KeyHash.PassedEqual.advance,
        ``ISA.X86.Verify.SequencePool.KeyHash.EqualAt.loaded),
      (``ISA.X86.Verify.SequencePool.KeyHash.PassedEqual.advance,
        ``ISA.X86.Verify.SequencePool.KeyHash.SigReads.source),
      (``ISA.X86.Verify.SequencePool.KeyHash.PassedEqual.advance,
        ``ISA.X86.Verify.SequencePool.KeyHash.SigFields.after),
      (``ISA.X86.Verify.SequencePool.KeyHash.PassedEqual.advance, ``ISA.X86.Eval.advance),
      (``ISA.X86.Verify.SequencePool.KeyHash.PassedEqual.advance, ``ISA.X86.Verify.MainStack.after),
      (``ISA.X86.Verify.SequencePool.KeyHash.SigFields.after,
        ``ISA.X86.Verify.SequencePool.KeyHash.SigReads.slot),
      (``ISA.X86.Verify.SequencePool.KeyHash.SigReads.caller,
        ``ISA.X86.Verify.SequencePool.KeyHash.Caller.after),
      (``ISA.X86.Verify.SequencePool.KeyHash.SigReads.source,
        ``ISA.X86.Verify.SequencePool.KeyHash.Source.after),
      (``ISA.X86.Verify.SequencePool.KeyHash.passComparison,
        ``ISA.X86.Verify.SequencePool.KeyHash.placeBoolean),
      (``ISA.X86.Verify.SequencePool.KeyHash.passComparison,
        ``ISA.X86.Verify.SequencePool.KeyHash.ComparedThrough.extend),
      (``ISA.X86.Verify.SequencePool.KeyHash.passComparison,
        ``ISA.X86.Verify.SequencePool.KeyHash.BooleanResult.pop),
      (``ISA.X86.Verify.SequencePool.KeyHash.passComparison,
        ``ISA.X86.Verify.SequencePool.KeyHash.BooleanRelease.reads),
      (``ISA.X86.Verify.SequencePool.KeyHash.passComparison,
        ``ISA.X86.Verify.SequencePool.KeyHash.BooleanRelease.caller),
      (``ISA.X86.Verify.SequencePool.KeyHash.passComparison,
        ``ISA.X86.Verify.SequencePool.KeyHash.BooleanRelease.main),
      (``ISA.X86.Verify.SequencePool.KeyHash.passComparison,
        ``ISA.X86.Verify.SequencePool.KeyHash.BooleanRelease.depth),
      (``ISA.X86.Verify.SequencePool.KeyHash.BooleanRelease.depth,
        ``ISA.X86.Verify.SequencePool.KeyHash.EqualAt.loaded),
      (``ISA.X86.Verify.SequencePool.KeyHash.BooleanRelease.depth, ``ISA.X86.Eval.Equal.popResume),
      (``ISA.X86.Verify.SequencePool.KeyHash.BooleanRelease.depth, ``ISA.X86.Eval.Equal.popLimit),
      (``ISA.X86.Verify.SequencePool.KeyHash.BooleanRelease.depth, ``ISA.X86.Eval.preserve),
      (``ISA.X86.Verify.SequencePool.KeyHash.BooleanRelease.main,
        ``ISA.X86.Verify.SequencePool.KeyHash.BooleanRelease.read),
      (``ISA.X86.Verify.SequencePool.KeyHash.BooleanRelease.main,
        ``ISA.Core.StackItems.Contents.after),
      (``ISA.X86.Verify.SequencePool.KeyHash.BooleanRelease.main,
        ``ISA.Core.StackItems.Owned.protectedReads),
      (``ISA.X86.Verify.SequencePool.KeyHash.BooleanRelease.caller,
        ``ISA.X86.Verify.SequencePool.KeyHash.Caller.after),
      (``ISA.X86.Verify.SequencePool.KeyHash.BooleanRelease.caller,
        ``ISA.X86.Verify.SequencePool.KeyHash.BooleanRelease.read),
      (``ISA.X86.Verify.SequencePool.KeyHash.BooleanRelease.reads,
        ``ISA.X86.Verify.SequencePool.KeyHash.BooleanRelease.read),
      (``ISA.X86.Verify.SequencePool.KeyHash.BooleanRelease.read,
        ``ISA.X86.Eval.Equal.afterPopRead),
      (``ISA.X86.Verify.SequencePool.KeyHash.BooleanResult.pop,
        ``ISA.X86.Verify.SequencePool.KeyHash.BooleanResult.invokePop),
      (``ISA.X86.Verify.SequencePool.KeyHash.BooleanResult.pop,
        ``ISA.X86.Verify.SequencePool.KeyHash.BooleanPop.tailCall),
      (``ISA.X86.Verify.SequencePool.KeyHash.BooleanResult.pop,
        ``ISA.X86.Verify.SequencePool.KeyHash.EqualAt.loaded),
      (``ISA.X86.Verify.SequencePool.KeyHash.BooleanResult.pop,
        ``ISA.X86.Verify.SequencePool.deleteAt),
      (``ISA.X86.Verify.SequencePool.KeyHash.BooleanResult.pop, ``ISA.X86.VerifyWitness.resume_abi),
      (``ISA.X86.Verify.SequencePool.KeyHash.BooleanPop.tailCall, ``ISA.X86.Eval.Equal.popStack),
      (``ISA.X86.Verify.SequencePool.KeyHash.BooleanPop.tailCall,
        ``ISA.X86.Eval.Equal.afterPopRead),
      (``ISA.X86.Verify.SequencePool.KeyHash.BooleanPop.tailCall, ``ISA.X86.CheckedTrace.direction),
      (``ISA.X86.Verify.SequencePool.KeyHash.BooleanPop.tailCall,
        ``ISA.X86.Verify.SequencePool.KeyHash.libraryEntry),
      (``ISA.X86.Verify.SequencePool.KeyHash.BooleanResult.invokePop,
        ``ISA.X86.Verify.SequencePool.KeyHash.BooleanResult.choose),
      (``ISA.X86.Verify.SequencePool.KeyHash.BooleanResult.invokePop,
        ``ISA.X86.Verify.SequencePool.KeyHash.EqualAt.loaded),
      (``ISA.X86.Verify.SequencePool.KeyHash.BooleanResult.invokePop,
        ``ISA.X86.Verify.SequencePool.KeyHash.Source.globals),
      (``ISA.X86.Verify.SequencePool.KeyHash.BooleanResult.invokePop,
        ``ISA.X86.Verify.SequencePool.KeyHash.libraryEntry),
      (``ISA.X86.Verify.SequencePool.KeyHash.BooleanResult.invokePop,
        ``ISA.X86.CheckedTrace.direction),
      (``ISA.X86.Verify.SequencePool.KeyHash.BooleanResult.invokePop, ``ISA.X86.Eval.Equal.popCall),
      (``ISA.X86.Verify.SequencePool.KeyHash.BooleanResult.invokePop,
        ``ISA.X86.Eval.Equal.match_eq),
      (``ISA.X86.Eval.Equal.popStack, ``ISA.X86.Eval.Equal.popSave),
      (``ISA.X86.Eval.Equal.popStack, ``ISA.X86.Eval.Equal.popEnd),
      (``ISA.X86.Eval.Equal.popStack, ``ISA.X86.Eval.Equal.popDelete),
      (``ISA.X86.Eval.Equal.popStack, ``ISA.X86.Eval.Equal.popSavesRead),
      (``ISA.X86.Eval.Equal.popStack, ``ISA.X86.Eval.Equal.afterPopSaved),
      (``ISA.X86.Eval.Equal.popStack, ``ISA.X86.Eval.Equal.afterPopRead),
      (``ISA.X86.Eval.Equal.popStack, ``ISA.X86.Eval.preserve),
      (``ISA.X86.Eval.Equal.popSave, ``ISA.X86.checked_arrives_block),
      (``ISA.X86.Eval.Equal.popEnd, ``ISA.X86.checked_arrives_block),
      (``ISA.X86.Eval.Equal.popDelete, ``ISA.X86.checked_arrives_block),
      (``ISA.X86.Eval.Equal.popLimit, ``ISA.X86.checked_arrives_block),
      (``ISA.X86.Eval.Equal.popCall, ``ISA.X86.checked_arrives_block),
      (``ISA.X86.Eval.Equal.popResume, ``ISA.X86.checked_arrives_block),
      (``ISA.X86.Verify.SequencePool.KeyHash.reject, ``ISA.Spend.scriptCheck_keyHashReject),
      (``ISA.X86.Verify.SequencePool.KeyHash.reject,
        ``ISA.X86.Verify.SequencePool.KeyHash.failComparison),
      (``ISA.X86.Verify.SequencePool.KeyHash.reject,
        ``ISA.X86.Verify.SequencePool.KeyHash.ComparedThrough.extend),
      (``ISA.X86.Verify.SequencePool.KeyHash.reject,
        ``ISA.X86.Verify.SequencePool.KeyHash.EqualFailure.finish),
      (``ISA.X86.Verify.SequencePool.KeyHash.EqualFailure.finish,
        ``ISA.X86.Verify.SequencePool.KeyHash.Source.cleanup),
      (``ISA.X86.Verify.SequencePool.KeyHash.EqualFailure.finish,
        ``ISA.X86.Verify.SequencePool.KeyHash.BooleanResult.emptyTop),
      (``ISA.X86.Verify.SequencePool.KeyHash.EqualFailure.finish,
        ``ISA.X86.Verify.SequencePool.KeyHash.Caller.failed),
      (``ISA.X86.Verify.SequencePool.KeyHash.EqualFailure.finish,
        ``ISA.X86.Verify.SequencePool.KeyHash.Source.failed),
      (``ISA.X86.Verify.SequencePool.KeyHash.EqualFailure.finish,
        ``ISA.X86.Verify.SequencePool.KeyHash.failedStack),
      (``ISA.X86.Verify.SequencePool.KeyHash.EqualFailure.finish,
        ``ISA.X86.Verify.SequencePool.KeyHash.EqualAt.loaded),
      (``ISA.X86.Verify.SequencePool.KeyHash.EqualFailure.finish, ``ISA.X86.Verify.routeFailure),
      (``ISA.X86.Verify.SequencePool.KeyHash.EqualFailure.finish, ``ISA.X86.Verify.returnPairNull),
      (``ISA.X86.Verify.SequencePool.KeyHash.EqualFailure.finish,
        ``ISA.X86.Verify.SequencePool.stackReleases),
      (``ISA.X86.Verify.returnPairNull, ``ISA.X86.Verify.finishPairNull),
      (``ISA.X86.Verify.returnPairNull, ``ISA.X86.Verify.Routed.beforeNull),
      (``ISA.X86.Verify.returnPairNull, ``ISA.X86.Verify.Cleanup.routed),
      (``ISA.X86.Verify.returnPairNull, ``ISA.X86.Verify.Routed.status),
      (``ISA.X86.Verify.finishPairNull, ``ISA.X86.Verify.Pending.releaseBefore),
      (``ISA.X86.Verify.finishPairNull, ``ISA.X86.Verify.Pending.firstBefore),
      (``ISA.X86.Verify.finishPairNull, ``ISA.X86.Verify.Pending.nextBefore),
      (``ISA.X86.Verify.finishPairNull, ``ISA.X86.Verify.Cleanup.finishNull),
      (``ISA.X86.Verify.Pending.releaseBefore, ``ISA.X86.Verify.releaseAt),
      (``ISA.X86.Verify.Pending.releaseBefore, ``ISA.X86.Verify.Pending.after),
      (``ISA.X86.Verify.Cleanup.finishNull, ``ISA.X86.Verify.Cleanup.advanceSlot),
      (``ISA.X86.Verify.Cleanup.finishNull, ``ISA.X86.Verify.finishStackArray),
      (``ISA.X86.Verify.Cleanup.advanceSlot, ``ISA.X86.checked_arrives_block),
      (``ISA.X86.Verify.Routed.beforeNull, ``ISA.Core.StackItems.Contents.after),
      (``ISA.X86.Verify.Routed.beforeNull, ``ISA.Core.StackItems.Owned.protectedReads),
      (``ISA.X86.Verify.SequencePool.KeyHash.failComparison,
        ``ISA.X86.Verify.SequencePool.KeyHash.placeBoolean),
      (``ISA.X86.Verify.SequencePool.KeyHash.failComparison,
        ``ISA.X86.Verify.SequencePool.KeyHash.ComparedThrough.extend),
      (``ISA.X86.Verify.SequencePool.KeyHash.failComparison,
        ``ISA.X86.Verify.SequencePool.KeyHash.BooleanResult.fail),
      (``ISA.X86.Verify.SequencePool.KeyHash.BooleanResult.fail,
        ``ISA.X86.Verify.SequencePool.KeyHash.BooleanResult.release),
      (``ISA.X86.Verify.SequencePool.KeyHash.BooleanResult.fail,
        ``ISA.X86.Verify.SequencePool.KeyHash.EqualAt.loaded),
      (``ISA.X86.Verify.SequencePool.KeyHash.BooleanResult.fail,
        ``ISA.X86.Verify.SequencePool.KeyHash.Caller.failed),
      (``ISA.X86.Verify.SequencePool.KeyHash.BooleanResult.fail,
        ``ISA.X86.Verify.SequencePool.KeyHash.failedRead),
      (``ISA.X86.Verify.SequencePool.KeyHash.BooleanResult.fail, ``ISA.X86.Eval.retireAfter),
      (``ISA.X86.Verify.SequencePool.KeyHash.BooleanResult.release,
        ``ISA.X86.Verify.SequencePool.KeyHash.BooleanResult.mismatch),
      (``ISA.X86.Verify.SequencePool.KeyHash.BooleanResult.release,
        ``ISA.X86.Verify.SequencePool.KeyHash.EqualAt.loaded),
      (``ISA.X86.Verify.SequencePool.KeyHash.BooleanResult.release,
        ``ISA.X86.Eval.Payload.Excess.call),
      (``ISA.X86.Verify.SequencePool.KeyHash.BooleanResult.release,
        ``ISA.X86.Verify.SequencePool.deleteAt),
      (``ISA.X86.Verify.SequencePool.KeyHash.BooleanResult.release,
        ``ISA.X86.VerifyWitness.resume_abi),
      (``ISA.X86.Verify.SequencePool.KeyHash.BooleanResult.mismatch,
        ``ISA.X86.Verify.SequencePool.KeyHash.BooleanResult.choose),
      (``ISA.X86.Verify.SequencePool.KeyHash.BooleanResult.mismatch, ``ISA.X86.Eval.Equal.mismatch),
      (``ISA.X86.Verify.SequencePool.KeyHash.BooleanResult.choose, ``ISA.X86.Eval.Equal.branch),
      (``ISA.X86.Verify.SequencePool.KeyHash.BooleanResult.choose, ``ISA.X86.Eval.preserve),
      (``ISA.X86.Verify.SequencePool.KeyHash.Caller.failed,
        ``ISA.X86.Verify.SequencePool.KeyHash.Caller.after),
      (``ISA.X86.Verify.SequencePool.KeyHash.Caller.failed,
        ``ISA.X86.Verify.SequencePool.KeyHash.failedRead),
      (``ISA.X86.Verify.SequencePool.KeyHash.Source.failed,
        ``ISA.X86.Verify.SequencePool.KeyHash.Source.after),
      (``ISA.X86.Verify.SequencePool.KeyHash.Source.failed,
        ``ISA.X86.Verify.SequencePool.KeyHash.failedRead),
      (``ISA.X86.Verify.SequencePool.KeyHash.failedStack, ``ISA.Core.StackItems.Contents.after),
      (``ISA.X86.Verify.SequencePool.KeyHash.failedStack,
        ``ISA.Core.StackItems.Owned.protectedReads),
      (``ISA.X86.Eval.Equal.branch, ``ISA.X86.checked_arrives_block),
      (``ISA.X86.Eval.Equal.mismatch, ``ISA.X86.checked_arrives_block),
      (``ISA.X86.Eval.Equal.mismatch, ``ISA.X86.Eval.mapStore),
      (``ISA.X86.Eval.Payload.Excess.call, ``ISA.X86.checked_arrives_block),
      (``ISA.X86.Verify.SequencePool.KeyHash.placeBoolean,
        ``ISA.X86.Verify.SequencePool.KeyHash.prepareBoolean),
      (``ISA.X86.Verify.SequencePool.KeyHash.placeBoolean,
        ``ISA.X86.Verify.SequencePool.KeyHash.ComparedThrough.extend),
      (``ISA.X86.Verify.SequencePool.KeyHash.placeBoolean,
        ``ISA.X86.Verify.SequencePool.KeyHash.AtBoolean.place),
      (``ISA.X86.Verify.SequencePool.KeyHash.placeBoolean,
        ``ISA.X86.Verify.SequencePool.KeyHash.BooleanPlaced.reads),
      (``ISA.X86.Verify.SequencePool.KeyHash.placeBoolean,
        ``ISA.X86.Verify.SequencePool.KeyHash.BooleanPlaced.caller),
      (``ISA.X86.Verify.SequencePool.KeyHash.placeBoolean,
        ``ISA.X86.Verify.SequencePool.KeyHash.BooleanPlaced.header),
      (``ISA.X86.Verify.SequencePool.KeyHash.placeBoolean,
        ``ISA.X86.Verify.SequencePool.KeyHash.BooleanPlaced.pair),
      (``ISA.X86.Verify.SequencePool.KeyHash.placeBoolean,
        ``ISA.X86.Verify.SequencePool.KeyHash.placedItem),
      (``ISA.X86.Verify.SequencePool.KeyHash.AtBoolean.place,
        ``ISA.X86.Verify.SequencePool.KeyHash.EqualAt.loaded),
      (``ISA.X86.Verify.SequencePool.KeyHash.AtBoolean.place,
        ``ISA.X86.Verify.SequencePool.KeyHash.BooleanReady.publish),
      (``ISA.X86.Verify.SequencePool.KeyHash.BooleanReady.publish,
        ``ISA.X86.Verify.SequencePool.KeyHash.BooleanReady.copy),
      (``ISA.X86.Verify.SequencePool.KeyHash.BooleanReady.publish,
        ``ISA.X86.Verify.SequencePool.KeyHash.copiedReads),
      (``ISA.X86.Verify.SequencePool.KeyHash.BooleanReady.publish, ``ISA.X86.Eval.Equal.publish),
      (``ISA.X86.Verify.SequencePool.KeyHash.BooleanReady.copy, ``ISA.X86.Eval.Equal.prepareSlot),
      (``ISA.X86.Verify.SequencePool.KeyHash.BooleanReady.copy, ``ISA.X86.Eval.Equal.inlineCopy),
      (``ISA.X86.Verify.SequencePool.KeyHash.BooleanReady.copy, ``ISA.X86.Eval.preserve),
      (``ISA.X86.Verify.SequencePool.KeyHash.BooleanPlaced.keep,
        ``ISA.X86.Verify.SequencePool.KeyHash.placedReads),
      (``ISA.X86.Verify.SequencePool.KeyHash.BooleanPlaced.caller,
        ``ISA.X86.Verify.SequencePool.KeyHash.Caller.after),
      (``ISA.X86.Verify.SequencePool.KeyHash.BooleanPlaced.caller,
        ``ISA.X86.Verify.SequencePool.KeyHash.placedReads),
      (``ISA.X86.Verify.SequencePool.KeyHash.BooleanPlaced.pair,
        ``ISA.X86.Verify.SequencePool.KeyHash.BooleanPlaced.keep),
      (``ISA.X86.Verify.SequencePool.KeyHash.BooleanPlaced.pair,
        ``ISA.Core.StackItems.Contents.after),
      (``ISA.X86.Verify.SequencePool.KeyHash.BooleanPlaced.pair,
        ``ISA.Core.StackItems.Owned.protectedReads),
      (``ISA.X86.Verify.SequencePool.KeyHash.placedItem, ``ISA.Core.Output.Header.setFinish),
      (``ISA.X86.Eval.Equal.prepareSlot, ``ISA.X86.checked_arrives_block),
      (``ISA.X86.Eval.Equal.prepareSlot, ``ISA.X86.Eval.mapStore),
      (``ISA.X86.Eval.Equal.inlineCopy, ``ISA.X86.checked_arrives_block),
      (``ISA.X86.Eval.Equal.inlineCopy, ``ISA.X86.Eval.mapStore),
      (``ISA.X86.Eval.Equal.publish, ``ISA.X86.checked_arrives_block),
      (``ISA.X86.Eval.Equal.publish, ``ISA.X86.Eval.mapStore),
      (``ISA.X86.Verify.SequencePool.KeyHash.prepareBoolean,
        ``ISA.X86.Verify.SequencePool.KeyHash.selectWithCaller),
      (``ISA.X86.Verify.SequencePool.KeyHash.prepareBoolean,
        ``ISA.X86.Verify.SequencePool.KeyHash.ComparedThrough.extend),
      (``ISA.X86.Verify.SequencePool.KeyHash.prepareBoolean,
        ``ISA.X86.Verify.SequencePool.KeyHash.Selected.request),
      (``ISA.X86.Verify.SequencePool.KeyHash.prepareBoolean,
        ``ISA.X86.Verify.SequencePool.KeyHash.BooleanRequest.prepare),
      (``ISA.X86.Verify.SequencePool.KeyHash.prepareBoolean,
        ``ISA.X86.Verify.SequencePool.KeyHash.Caller.after),
      (``ISA.X86.Verify.SequencePool.KeyHash.prepareBoolean,
        ``ISA.X86.Verify.SequencePool.KeyHash.Source.globals),
      (``ISA.X86.Verify.SequencePool.KeyHash.Selected.request,
        ``ISA.X86.Verify.SequencePool.KeyHash.Selected.length),
      (``ISA.X86.Verify.SequencePool.KeyHash.Selected.request,
        ``ISA.X86.Verify.SequencePool.KeyHash.EqualAt.loaded),
      (``ISA.X86.Verify.SequencePool.KeyHash.Selected.request,
        ``ISA.X86.Verify.SequencePool.KeyHash.Source.loaded),
      (``ISA.X86.Verify.SequencePool.KeyHash.Selected.request,
        ``ISA.X86.Verify.SequencePool.KeyHash.libraryEntry),
      (``ISA.X86.Verify.SequencePool.KeyHash.Selected.request, ``ISA.X86.Eval.Equal.requestSlot),
      (``ISA.X86.Verify.SequencePool.KeyHash.BooleanRequest.prepare,
        ``ISA.X86.Verify.SequencePool.booleanAt),
      (``ISA.X86.Verify.SequencePool.KeyHash.BooleanRequest.prepare,
        ``ISA.X86.VerifyWitness.resume_abi),
      (``ISA.X86.Verify.SequencePool.KeyHash.BooleanRequest.prepare, ``ISA.X86.Eval.Equal.pickup),
      (``ISA.X86.Verify.SequencePool.KeyHash.BooleanRequest.prepare,
        ``ISA.X86.CheckedTrace.direction),
      (``ISA.X86.Eval.Equal.requestSlot, ``ISA.X86.Eval.Equal.sizeSlot),
      (``ISA.X86.Eval.Equal.sizeSlot, ``ISA.X86.checked_arrives_block),
      (``ISA.X86.Eval.Equal.sizeSlot, ``ISA.X86.Eval.mapStore),
      (``ISA.X86.Eval.Equal.pickup, ``ISA.X86.checked_arrives_block),
      (``ISA.X86.Verify.SequencePool.KeyHash.selectWithCaller,
        ``ISA.X86.Verify.SequencePool.KeyHash.selectBoolean),
      (``ISA.X86.Verify.SequencePool.KeyHash.selectWithCaller,
        ``ISA.X86.Verify.SequencePool.KeyHash.ComparedThrough.caller),
      (``ISA.X86.Verify.SequencePool.KeyHash.selectWithCaller,
        ``ISA.X86.Verify.SequencePool.KeyHash.ComparedThrough.extend),
      (``ISA.X86.Verify.SequencePool.KeyHash.ComparedThrough.caller,
        ``ISA.X86.Verify.SequencePool.KeyHash.Writing.caller),
      (``ISA.X86.Verify.SequencePool.KeyHash.ComparedThrough.caller,
        ``ISA.X86.Verify.SequencePool.KeyHash.AtEqualVerify.caller),
      (``ISA.X86.Verify.SequencePool.KeyHash.ComparedThrough.caller,
        ``ISA.X86.Verify.SequencePool.KeyHash.ReleasedOperands.caller),
      (``ISA.X86.Verify.SequencePool.KeyHash.ComparedThrough.caller,
        ``ISA.X86.Verify.SequencePool.KeyHash.HashThrough.extend),
      (``ISA.X86.Verify.SequencePool.KeyHash.ReleasedOperands.caller,
        ``ISA.X86.Verify.SequencePool.KeyHash.Caller.after),
      (``ISA.X86.Verify.SequencePool.KeyHash.ReleasedOperands.caller,
        ``ISA.X86.Verify.SequencePool.KeyHash.OperandRelease.readAt),
      (``ISA.X86.Verify.SequencePool.KeyHash.AtEqualVerify.caller,
        ``ISA.X86.Verify.SequencePool.KeyHash.Caller.after),
      (``ISA.X86.Verify.SequencePool.KeyHash.AtEqualVerify.caller,
        ``ISA.X86.Verify.SequencePool.KeyHash.HashComplete.callerReads),
      (``ISA.X86.Verify.SequencePool.KeyHash.AtEqualVerify.caller,
        ``ISA.X86.Verify.SequencePool.KeyHash.LiteralPush.kept),
      (``ISA.X86.Verify.SequencePool.KeyHash.AtEqualVerify.caller,
        ``ISA.X86.Verify.SequencePool.KeyHash.LiteralReady.space),
      (``ISA.X86.Verify.SequencePool.KeyHash.HashComplete.callerReads,
        ``ISA.X86.Verify.SequencePool.KeyHash.Released.readAt),
      (``ISA.X86.Verify.SequencePool.KeyHash.HashComplete.callerReads,
        ``ISA.X86.Verify.SequencePool.KeyHash.Transferred.kept),
      (``ISA.X86.Verify.SequencePool.KeyHash.HashComplete.callerReads,
        ``ISA.X86.Verify.SequencePool.KeyHash.DuringCopy.low),
      (``ISA.X86.Verify.SequencePool.KeyHash.HashComplete.callerReads,
        ``ISA.X86.Verify.SequencePool.KeyHash.Dropped.readAt),
      (``ISA.X86.Verify.SequencePool.KeyHash.Writing.caller,
        ``ISA.X86.Verify.SequencePool.KeyHash.Caller.after),
      (``ISA.X86.Verify.SequencePool.KeyHash.Writing.caller,
        ``ISA.X86.Verify.SequencePool.KeyHash.digestFrame),
      (``ISA.X86.Verify.SequencePool.KeyHash.Writing.caller,
        ``ISA.X86.Verify.SequencePool.KeyHash.DigestFrame.extend),
      (``ISA.X86.Verify.SequencePool.KeyHash.Writing.caller,
        ``ISA.X86.Eval.Copy.NopWrites.externalRead),
      (``ISA.X86.Verify.SequencePool.KeyHash.Writing.caller, ``ISA.X86.Eval.pending_read),
      (``ISA.X86.Verify.SequencePool.KeyHash.selectBoolean,
        ``ISA.X86.Verify.SequencePool.KeyHash.afterOperands),
      (``ISA.X86.Verify.SequencePool.KeyHash.selectBoolean,
        ``ISA.X86.Verify.SequencePool.KeyHash.ComparedThrough.extend),
      (``ISA.X86.Verify.SequencePool.KeyHash.selectBoolean,
        ``ISA.X86.Verify.SequencePool.KeyHash.ReleasedOperands.select),
      (``ISA.X86.Verify.SequencePool.KeyHash.ReleasedOperands.select,
        ``ISA.X86.Verify.SequencePool.KeyHash.Source.globals),
      (``ISA.X86.Verify.SequencePool.KeyHash.ReleasedOperands.select,
        ``ISA.X86.Verify.SequencePool.KeyHash.EqualAt.loaded),
      (``ISA.X86.Verify.SequencePool.KeyHash.ReleasedOperands.select,
        ``ISA.X86.Eval.Equal.selectVector),
      (``ISA.X86.Verify.SequencePool.KeyHash.ReleasedOperands.select,
        ``ISA.X86.CheckedTrace.direction),
      (``ISA.X86.Verify.SequencePool.KeyHash.Source.globals,
        ``ISA.X86.Verify.SequencePool.KeyHash.booleanData),
      (``ISA.X86.Verify.SequencePool.KeyHash.Source.globals,
        ``ISA.X86.Verify.SequencePool.KeyHash.Source.loaded),
      (``ISA.X86.Verify.SequencePool.KeyHash.booleanData, ``ISA.X86.Verify.SequencePool.ordered),
      (``ISA.X86.Verify.SequencePool.KeyHash.booleanData, ``ISA.RV64.EngineWitness.Segment.mapped),
      (``ISA.X86.Verify.SequencePool.KeyHash.booleanData,
        ``ISA.RV64.EngineWitness.Segment.readField),
      (``ISA.X86.Eval.Equal.selectVector, ``ISA.X86.checked_arrives_block),
      (``ISA.X86.Verify.SequencePool.KeyHash.afterOperands,
        ``ISA.X86.Verify.SequencePool.KeyHash.compareCommitment),
      (``ISA.X86.Verify.SequencePool.KeyHash.afterOperands,
        ``ISA.X86.Verify.SequencePool.KeyHash.HashThrough.extend),
      (``ISA.X86.Verify.SequencePool.KeyHash.afterOperands,
        ``ISA.X86.Verify.SequencePool.KeyHash.Writing.pool),
      (``ISA.X86.Verify.SequencePool.KeyHash.afterOperands,
        ``ISA.X86.Verify.SequencePool.KeyHash.Compared.released),
      (``ISA.X86.Verify.SequencePool.KeyHash.Compared.released,
        ``ISA.X86.Verify.SequencePool.KeyHash.Compared.popLiteral),
      (``ISA.X86.Verify.SequencePool.KeyHash.Compared.released,
        ``ISA.X86.Verify.SequencePool.KeyHash.Compared.popDigest),
      (``ISA.X86.Verify.SequencePool.KeyHash.Compared.released,
        ``ISA.X86.Verify.SequencePool.KeyHash.popStack),
      (``ISA.X86.Verify.SequencePool.KeyHash.Compared.released,
        ``ISA.X86.Verify.SequencePool.KeyHash.popReader),
      (``ISA.X86.Verify.SequencePool.KeyHash.Compared.released,
        ``ISA.X86.Verify.SequencePool.KeyHash.ComparedReads.after),
      (``ISA.X86.Verify.SequencePool.KeyHash.Compared.popLiteral, ``ISA.X86.Eval.Equal.popLiteral),
      (``ISA.X86.Verify.SequencePool.KeyHash.Compared.popLiteral,
        ``ISA.X86.Verify.SequencePool.KeyHash.EqualAt.loaded),
      (``ISA.X86.Verify.SequencePool.KeyHash.Compared.popLiteral,
        ``ISA.X86.Verify.SequencePool.KeyHash.releaseOperand),
      (``ISA.X86.Verify.SequencePool.KeyHash.Compared.popDigest, ``ISA.X86.Eval.Equal.popDigest),
      (``ISA.X86.Verify.SequencePool.KeyHash.Compared.popDigest,
        ``ISA.X86.Verify.SequencePool.KeyHash.EqualAt.loaded),
      (``ISA.X86.Verify.SequencePool.KeyHash.Compared.popDigest,
        ``ISA.X86.Verify.SequencePool.KeyHash.releaseOperand),
      (``ISA.X86.Verify.SequencePool.KeyHash.releaseOperand,
        ``ISA.X86.Verify.SequencePool.KeyHash.libraryEntry),
      (``ISA.X86.Verify.SequencePool.KeyHash.releaseOperand,
        ``ISA.X86.Verify.SequencePool.deleteAt),
      (``ISA.X86.Verify.SequencePool.KeyHash.releaseOperand, ``ISA.X86.VerifyWitness.resume_abi),
      (``ISA.X86.Verify.SequencePool.KeyHash.releaseOperand, ``ISA.X86.CheckedTrace.direction),
      (``ISA.X86.Eval.Equal.popLiteral, ``ISA.X86.checked_arrives_block),
      (``ISA.X86.Eval.Equal.popDigest, ``ISA.X86.checked_arrives_block),
      (``ISA.X86.Verify.SequencePool.KeyHash.compareCommitment,
        ``ISA.X86.Verify.SequencePool.KeyHash.reachCompare),
      (``ISA.X86.Verify.SequencePool.KeyHash.compareCommitment,
        ``ISA.X86.Verify.SequencePool.KeyHash.HashThrough.extend),
      (``ISA.X86.Verify.SequencePool.KeyHash.compareCommitment,
        ``ISA.X86.Verify.SequencePool.KeyHash.AtCompare.library),
      (``ISA.X86.Verify.SequencePool.KeyHash.compareCommitment,
        ``ISA.X86.Verify.SequencePool.KeyHash.AtCompare.returned),
      (``ISA.X86.Verify.SequencePool.KeyHash.compareCommitment,
        ``ISA.X86.Verify.SequencePool.KeyHash.AtCompare.test),
      (``ISA.X86.Verify.SequencePool.KeyHash.reachCompare,
        ``ISA.X86.Verify.SequencePool.KeyHash.reachEqualVerify),
      (``ISA.X86.Verify.SequencePool.KeyHash.reachCompare,
        ``ISA.X86.Verify.SequencePool.KeyHash.HashThrough.extend),
      (``ISA.X86.Verify.SequencePool.KeyHash.reachCompare,
        ``ISA.X86.Verify.SequencePool.KeyHash.AtEqualVerify.request),
      (``ISA.X86.Verify.SequencePool.KeyHash.reachCompare,
        ``ISA.X86.Verify.SequencePool.KeyHash.AtEqualVerify.operands),
      (``ISA.X86.Verify.SequencePool.KeyHash.reachCompare,
        ``ISA.X86.Verify.SequencePool.KeyHash.CompareReply.zero),
      (``ISA.X86.Verify.SequencePool.KeyHash.reachCompare, ``ISA.Core.Memcmp.Response.possible),
      (``ISA.X86.Verify.SequencePool.KeyHash.reachEqualVerify,
        ``ISA.X86.Verify.SequencePool.KeyHash.pushCommitment),
      (``ISA.X86.Verify.SequencePool.KeyHash.reachEqualVerify,
        ``ISA.X86.Verify.SequencePool.KeyHash.HashThrough.extend),
      (``ISA.X86.Verify.SequencePool.KeyHash.reachEqualVerify,
        ``ISA.X86.Verify.SequencePool.KeyHash.LiteralPlaced.advance),
      (``ISA.X86.Verify.SequencePool.KeyHash.reachEqualVerify,
        ``ISA.X86.Verify.SequencePool.KeyHash.EqualLoop.read),
      (``ISA.X86.Verify.SequencePool.KeyHash.reachEqualVerify,
        ``ISA.X86.Verify.SequencePool.KeyHash.EqualRead.preserved),
      (``ISA.X86.Verify.SequencePool.KeyHash.reachEqualVerify,
        ``ISA.X86.Verify.SequencePool.KeyHash.EqualReady.dispatch),
      (``ISA.X86.Verify.SequencePool.KeyHash.reachEqualVerify,
        ``ISA.X86.Verify.SequencePool.KeyHash.PushedCommitment.pair),
      (``ISA.X86.Verify.SequencePool.KeyHash.reachEqualVerify, ``BtcLean.Hash160.hash160_length),
      (``ISA.X86.Verify.SequencePool.KeyHash.pushCommitment,
        ``ISA.X86.Verify.SequencePool.KeyHash.readCommitment),
      (``ISA.X86.Verify.SequencePool.KeyHash.pushCommitment,
        ``ISA.X86.Verify.SequencePool.KeyHash.HashThrough.extend),
      (``ISA.X86.Verify.SequencePool.KeyHash.pushCommitment,
        ``ISA.X86.Verify.SequencePool.KeyHash.LiteralReady.push),
      (``ISA.X86.Verify.SequencePool.KeyHash.pushCommitment,
        ``ISA.X86.Verify.SequencePool.KeyHash.LiteralPush.check),
      (``ISA.X86.Verify.SequencePool.KeyHash.readCommitment,
        ``ISA.X86.Verify.SequencePool.KeyHash.reachCommitment),
      (``ISA.X86.Verify.SequencePool.KeyHash.readCommitment,
        ``ISA.X86.Verify.SequencePool.KeyHash.HashThrough.extend),
      (``ISA.X86.Verify.SequencePool.KeyHash.readCommitment,
        ``ISA.X86.Verify.SequencePool.KeyHash.Writing.earlier),
      (``ISA.X86.Verify.SequencePool.KeyHash.readCommitment,
        ``ISA.X86.Verify.SequencePool.KeyHash.AtCommitment.read),
      (``ISA.X86.Verify.SequencePool.KeyHash.readCommitment,
        ``ISA.X86.Verify.SequencePool.KeyHash.LiteralRead.state),
      (``ISA.X86.Verify.SequencePool.KeyHash.stackHash,
        ``ISA.X86.Verify.SequencePool.KeyHash.copyResult),
      (``ISA.X86.Verify.SequencePool.KeyHash.stackHash,
        ``ISA.X86.Verify.SequencePool.KeyHash.HashThrough.extend),
      (``ISA.X86.Verify.SequencePool.KeyHash.stackHash,
        ``ISA.X86.Verify.SequencePool.KeyHash.CopyPath.complete),
      (``ISA.X86.Verify.SequencePool.KeyHash.copyResult,
        ``ISA.X86.Verify.SequencePool.KeyHash.afterDrop),
      (``ISA.X86.Verify.SequencePool.KeyHash.copyResult,
        ``ISA.X86.Verify.SequencePool.KeyHash.HashThrough.extend),
      (``ISA.X86.Verify.SequencePool.KeyHash.copyResult,
        ``ISA.X86.Verify.SequencePool.KeyHash.Removed.allocate),
      (``ISA.X86.Verify.SequencePool.KeyHash.copyResult,
        ``ISA.X86.Verify.SequencePool.KeyHash.Recycled.transfer),
      (``ISA.X86.Verify.SequencePool.KeyHash.copyResult,
        ``ISA.X86.Verify.SequencePool.KeyHash.AtTransfer.moveHash),
      (``ISA.X86.Verify.SequencePool.KeyHash.afterDrop,
        ``ISA.X86.Verify.SequencePool.KeyHash.dropCopy),
      (``ISA.X86.Verify.SequencePool.KeyHash.afterDrop,
        ``ISA.X86.Verify.SequencePool.KeyHash.HashThrough.extend),
      (``ISA.X86.Verify.SequencePool.KeyHash.afterDrop,
        ``ISA.X86.Verify.SequencePool.KeyHash.Writing.control),
      (``ISA.X86.Verify.SequencePool.KeyHash.afterDrop,
        ``ISA.X86.Verify.SequencePool.KeyHash.Dropped.stack),
      (``ISA.X86.Verify.SequencePool.KeyHash.afterDrop,
        ``ISA.X86.Verify.SequencePool.KeyHash.Dropped.remaining),
      (``ISA.X86.Verify.SequencePool.KeyHash.afterDrop,
        ``ISA.X86.Verify.SequencePool.KeyHash.Dropped.retained),
      (``ISA.X86.Verify.SequencePool.KeyHash.afterDrop,
        ``ISA.X86.Verify.SequencePool.KeyHash.Control.after),
      (``ISA.X86.Verify.SequencePool.KeyHash.hashReturned,
        ``ISA.X86.Verify.SequencePool.KeyHash.callRipemd),
      (``ISA.X86.Verify.SequencePool.KeyHash.hashReturned,
        ``ISA.X86.Verify.SequencePool.KeyHash.ShaThrough.continueWith),
      (``ISA.X86.Verify.SequencePool.KeyHash.hashReturned,
        ``ISA.X86.Verify.SequencePool.KeyHash.RipemdAt.construct),
      (``ISA.X86.Verify.SequencePool.KeyHash.hashReturned,
        ``ISA.X86.Verify.SequencePool.KeyHash.RipemdReady.write),
      (``ISA.X86.Verify.SequencePool.KeyHash.hashReturned,
        ``ISA.X86.Verify.SequencePool.KeyHash.RipemdWriting.returned),
      (``ISA.X86.Verify.SequencePool.KeyHash.hashReturned,
        ``ISA.X86.Verify.SequencePool.KeyHash.RipemdWritten.finalizing),
      (``ISA.X86.Verify.SequencePool.KeyHash.hashReturned,
        ``ISA.X86.Verify.SequencePool.KeyHash.RipemdFinishing.returned),
      (``ISA.X86.Verify.SequencePool.KeyHash.hashReturned,
        ``ISA.X86.Verify.SequencePool.KeyHash.RipemdFinished.hashed),
      (``ISA.X86.Verify.SequencePool.KeyHash.callRipemd,
        ``ISA.X86.Verify.SequencePool.KeyHash.writeSha),
      (``ISA.X86.Verify.SequencePool.KeyHash.callRipemd,
        ``ISA.X86.Verify.SequencePool.KeyHash.Writing.returned),
      (``ISA.X86.Verify.SequencePool.KeyHash.callRipemd,
        ``ISA.X86.Verify.SequencePool.KeyHash.Writing.finalizing),
      (``ISA.X86.Verify.SequencePool.KeyHash.callRipemd,
        ``ISA.X86.Verify.SequencePool.KeyHash.Finalizing.returned),
      (``ISA.X86.Verify.SequencePool.KeyHash.callRipemd,
        ``ISA.X86.Verify.SequencePool.KeyHash.Writing.ripemdAt),
      (``ISA.X86.Verify.SequencePool.KeyHash.callRipemd,
        ``ISA.X86.Verify.SequencePool.KeyHash.Writing.liveAt),
      (``ISA.X86.Verify.SequencePool.KeyHash.writeSha,
        ``ISA.X86.Verify.SequencePool.KeyHash.callSha),
      (``ISA.X86.Verify.SequencePool.KeyHash.writeSha,
        ``ISA.X86.Verify.SequencePool.KeyHash.ShaCall.construct),
      (``ISA.X86.Verify.SequencePool.KeyHash.writeSha,
        ``ISA.X86.Verify.SequencePool.KeyHash.ShaCall.writeAt),
      (``ISA.X86.Verify.SequencePool.KeyHash.writeSha,
        ``ISA.X86.Verify.SequencePool.KeyHash.ShaCall.input),
      (``ISA.X86.Verify.SequencePool.KeyHash.writeSha,
        ``ISA.X86.Verify.SequencePool.KeyHash.WriteAt.input),
      (``ISA.X86.Verify.SequencePool.KeyHash.writeSha,
        ``ISA.X86.Verify.SequencePool.KeyHash.Constructed.trace),
      (``ISA.X86.Verify.SequencePool.KeyHash.writeSha,
        ``ISA.X86.Verify.SequencePool.KeyHash.Constructed.frame),
      (``ISA.X86.Verify.SequencePool.KeyHash.writeSha,
        ``ISA.X86.Verify.SequencePool.KeyHash.ShaFrame.push),
      (``ISA.X86.Verify.SequencePool.KeyHash.writeSha,
        ``ISA.X86.Verify.SequencePool.KeyHash.ShaFrame.stack),
      (``ISA.X86.Verify.SequencePool.KeyHash.writeSha,
        ``ISA.X86.Verify.SequencePool.KeyHash.ShaCall.kept),
      (``ISA.X86.Verify.SequencePool.KeyHash.writeSha,
        ``ISA.X86.Verify.SequencePool.KeyHash.HashText.path),
      (``ISA.X86.Verify.SequencePool.KeyHash.writeSha, ``ISA.X86.Eval.preserve),
      (``ISA.X86.Verify.SequencePool.KeyHash.writeSha, ``ISA.X86.Verify.SequencePool.Supply.path),
      (``ISA.X86.Verify.SequencePool.KeyHash.callSha,
        ``ISA.X86.Verify.SequencePool.KeyHash.beginSha),
      (``ISA.X86.Verify.SequencePool.KeyHash.callSha,
        ``ISA.X86.Verify.SequencePool.KeyHash.ShaPrefix.invoke),
      (``ISA.X86.Verify.SequencePool.KeyHash.callSha,
        ``ISA.X86.Verify.SequencePool.KeyHash.stackAtConstructor),
      (``ISA.X86.Verify.SequencePool.KeyHash.callSha,
        ``ISA.X86.Verify.SequencePool.KeyHash.digestAtConstructor),
      (``ISA.X86.Verify.SequencePool.KeyHash.callSha,
        ``ISA.X86.Verify.SequencePool.KeyHash.scriptAtConstructor),
      (``ISA.X86.Verify.SequencePool.KeyHash.callSha, ``ISA.X86.Eval.Hash.Constructor.zeros),
      (``ISA.X86.Verify.SequencePool.KeyHash.callSha, ``ISA.X86.Verify.MainStack.shaInput),
      (``ISA.X86.Verify.SequencePool.KeyHash.callSha, ``ISA.X86.Verify.SequencePool.Supply.path),
      (``ISA.X86.Verify.SequencePool.KeyHash.beginSha, ``ISA.X86.Eval.Hash.prepare),
      (``ISA.X86.Verify.SequencePool.KeyHash.beginSha, ``ISA.X86.Verify.MainStack.afterHashFill),
      (``ISA.X86.Verify.SequencePool.KeyHash.beginSha, ``ISA.X86.Verify.MainStack.shaInput),
      (``ISA.X86.Verify.SequencePool.KeyHash.beginSha, ``ISA.X86.Verify.SequencePool.Supply.path),
      (``ISA.X86.Verify.SequencePool.KeyHash.beginSha, ``ISA.X86.Eval.preserve),
      (``ISA.X86.Verify.SequencePool.KeyHash.acquire, ``ISA.X86.Verify.HashEntry.request),
      (``ISA.X86.Verify.SequencePool.KeyHash.acquire, ``ISA.X86.Verify.SequencePool.digestAt),
      (``ISA.X86.Verify.SequencePool.KeyHash.acquire, ``ISA.X86.VerifyPairExample.resumed),
      (``ISA.X86.Verify.SequencePool.KeyHash.acquire, ``ISA.X86.Eval.Hash.Requested.empty),
      (``ISA.X86.Verify.SequencePool.KeyHash.acquire, ``ISA.X86.Verify.SequencePool.Supply.path),
      (``ISA.X86.Verify.SequencePool.KeyHash.enterHash, ``ISA.X86.Verify.CopiedKey.hashEntry),
      (``ISA.X86.Verify.SequencePool.KeyHash.enterHash, ``ISA.Core.StackItems.Contents.tail),
      (``ISA.X86.Eval.jumpIndexed, ``ISA.X86.Eval.jumpWithOpcode),
      (``ISA.X86.Eval.jumpWithOpcode, ``ISA.dispatch_offset),
      (``ISA.X86.Eval.Dup.acquire, ``ISA.X86.Eval.Dup.request),
      (``ISA.X86.Eval.Dup.acquire, ``ISA.Core.StackItems.extendFresh),
      (``ISA.X86.Eval.Dup.temporary, ``ISA.X86.Eval.Dup.acquire),
      (``ISA.X86.Eval.Dup.temporary, ``ISA.X86.Eval.Dup.prepare),
      (``ISA.X86.Eval.Dup.bulk, ``ISA.X86.Eval.Dup.call),
      (``ISA.X86.Eval.Dup.bulk, ``ISA.X86.Memmove.invoke),
      (``ISA.X86.Eval.Dup.bulk, ``ISA.X86.Eval.Dup.reload),
      (``ISA.X86.Eval.Dup.move, ``ISA.X86.Eval.Dup.bulk),
      (``ISA.X86.Eval.Dup.move, ``ISA.X86.Eval.Dup.inlineCopy),
      (``ISA.X86.Eval.Dup.fill, ``ISA.X86.Eval.Dup.temporary),
      (``ISA.X86.Eval.Dup.fill, ``ISA.X86.Eval.Dup.move),
      (``ISA.X86.Eval.Dup.invoke, ``ISA.X86.Eval.Dup.fill),
      (``ISA.X86.Eval.Dup.invoke, ``ISA.X86.Eval.Dup.growCall),
      (``ISA.X86.Eval.Dup.invoke, ``ISA.X86.Eval.Dup.published),
      (``ISA.X86.Eval.Dup.grow, ``ISA.X86.Eval.Dup.Source.growth),
      (``ISA.X86.Eval.Dup.grow, ``ISA.X86.StackCopy.returns_growth),
      (``ISA.X86.Eval.Dup.retire, ``ISA.X86.Eval.Dup.release),
      (``ISA.X86.Eval.Dup.retire, ``ISA.X86.Eval.Dup.resume),
      (``ISA.X86.Eval.Dup.slotEnd, ``ISA.X86.Eval.Dup.lastSlot_eq),
      (``ISA.X86.Eval.Dup.Source.read, ``ISA.X86.Eval.Dup.lastSlot_eq),
      (``ISA.X86.Eval.Dup.Source.occupied, ``ISA.X86.Eval.Dup.slotEnd),
      (``ISA.X86.Eval.Dup.acquire, ``ISA.X86.Eval.Dup.Source.occupied),
      (``ISA.X86.Eval.Dup.acquire, ``ISA.X86.Eval.Dup.Source.read),
      (``ISA.X86.Eval.Dup.Source.growth, ``ISA.X86.Eval.Dup.slotEnd),
      (``ISA.X86.Eval.Dup.Source.prior, ``ISA.Core.StackItems.headersOfReads),
      (``ISA.X86.Eval.Dup.Source.prior, ``ISA.X86.Eval.Dup.linkGap),
      (``ISA.X86.Eval.Dup.grown, ``ISA.X86.Eval.Dup.relocated),
      (``ISA.X86.Eval.Dup.relocated, ``ISA.X86.Eval.Dup.Source.prior),
      (``ISA.X86.Eval.Dup.relocated, ``ISA.X86.Eval.Dup.Source.stable),
      (``ISA.X86.Eval.Dup.depthAt, ``ISA.X86.Eval.limit),
      (``ISA.X86.Eval.Dup.depthAt, ``ISA.X86.Eval.Dup.Source.slot),
      (``ISA.X86.Eval.Dup.depth, ``ISA.X86.Eval.Dup.depthAt),
      (``ISA.X86.Eval.Dup.Placed.after, ``ISA.Core.StackItems.headersOfReads),
      (``ISA.X86.Eval.Dup.Placed.after, ``ISA.X86.Eval.Dup.Room.stored),
      (``ISA.X86.Eval.Dup.Placed.append, ``ISA.Core.StackItems.Contents.append),
      (``ISA.X86.Eval.Dup.Placed.append, ``ISA.Core.StackItems.Owned.appendWithArray),
      (``ISA.X86.Eval.Dup.Placed.append, ``ISA.Core.StackItems.Owned.protectedReads),
      (``ISA.X86.Eval.Dup.handlerFull, ``ISA.X86.Eval.Dup.invoke),
      (``ISA.X86.Eval.Dup.handlerFull, ``ISA.X86.Eval.Dup.grow),
      (``ISA.X86.Eval.Dup.handlerFull, ``ISA.X86.Eval.Dup.relocated),
      (``ISA.X86.Eval.Dup.handlerFull, ``ISA.X86.Eval.Dup.replacement),
      (``ISA.X86.Eval.Dup.handlerFull, ``ISA.X86.Eval.Dup.free),
      (``ISA.X86.Eval.Dup.handlerFull, ``ISA.X86.Eval.Dup.retire),
      (``ISA.X86.Eval.Dup.handlerFull, ``ISA.X86.Eval.Dup.Effects.after),
      (``ISA.X86.Eval.Dup.handlerFull, ``ISA.X86.Eval.Dup.Placed.after),
      (``ISA.X86.Eval.Dup.handlerFull, ``ISA.X86.Eval.Dup.depthAt),
      (``ISA.X86.Eval.Dup.handlerItems, ``ISA.X86.Eval.Dup.handlerFull),
      (``ISA.X86.Eval.Dup.handlerItems, ``ISA.X86.Eval.Dup.Placed.append),
      (``ISA.X86.Eval.Dup.Source.done, ``ISA.X86.Eval.Dup.Source.exit),
      (``ISA.X86.Eval.Dup.Source.done, ``ISA.X86.Eval.Dup.Source.slot),
      (``ISA.X86.Verify.LockStack.twoSource, ``ISA.X86.Eval.Payload.Inputs.after),
      (``ISA.X86.Verify.LockStack.twoSource, ``ISA.X86.Eval.Payload.Inputs.extend),
      (``ISA.X86.Verify.LockStack.twoSource, ``ISA.Core.StackItems.Contents.tail),
      (``ISA.X86.Verify.LockStack.twoSource, ``ISA.X86.Eval.Dup.slotEnd),
      (``ISA.X86.Verify.DupPrefix.copyKey, ``ISA.X86.Verify.DupPrefix.capacity),
      (``ISA.X86.Verify.DupPrefix.copyKey, ``ISA.X86.Verify.LockStack.twoSource),
      (``ISA.X86.Verify.DupPrefix.copyKey, ``ISA.X86.Eval.Dup.handlerItems),
      (``ISA.X86.Verify.DupPrefix.copyKey, ``ISA.X86.Eval.Dup.Source.done),
      (``ISA.X86.Verify.DupPrefix.copyKey, ``ISA.X86.Eval.Dup.Effects.byte),
      (``ISA.X86.Eval.Dup.handlerToDepth, ``ISA.X86.Eval.Dup.invoke),
      (``ISA.X86.Eval.Dup.handlerToDepth, ``ISA.X86.Eval.Dup.grow),
      (``ISA.X86.Eval.Dup.handlerToDepth, ``ISA.X86.Eval.Dup.grown),
      (``ISA.X86.Eval.Dup.handlerToDepth, ``ISA.X86.Eval.Dup.replacement),
      (``ISA.X86.Eval.Dup.handlerToDepth, ``ISA.X86.Eval.Dup.free),
      (``ISA.X86.Eval.Dup.handlerToDepth, ``ISA.X86.Eval.Dup.retire),
      (``ISA.X86.Eval.Dup.handlerToDepth, ``ISA.X86.Eval.Dup.Effects.after),
      (``ISA.X86.Eval.Dup.handlerToDepth, ``ISA.X86.Eval.Dup.Pair.after),
      (``ISA.X86.Eval.Dup.handlerToDepth, ``ISA.X86.Eval.Dup.depth),
      (``ISA.X86.Eval.Dup.source, ``ISA.X86.Eval.Payload.Inputs.after),
      (``ISA.X86.Eval.Dup.source, ``ISA.X86.Eval.Payload.Inputs.extend),
      (``ISA.X86.Eval.Dup.source, ``ISA.X86.Eval.Numeric.fieldAfterRead),
      (``ISA.X86.Eval.Dup.Pair.stored, ``ISA.Core.StackItems.Owned.appendWithArray),
      (``ISA.X86.Eval.Dup.Pair.stored, ``ISA.X86.Eval.final_read),
      (``ISA.X86.Eval.Dup.returns_dup, ``ISA.X86.Eval.Dup.enter),
      (``ISA.X86.Eval.Dup.returns_dup, ``ISA.X86.Eval.Dup.source),
      (``ISA.X86.Eval.Dup.returns_dup, ``ISA.X86.Eval.Dup.handlerToDepth),
      (``ISA.X86.Eval.Dup.returns_dup, ``ISA.X86.Eval.Dup.Source.exit),
      (``ISA.X86.Eval.Dup.returns_dup, ``ISA.X86.Eval.Dup.Pair.stored),
      (``ISA.X86.Eval.Dup.returns_dup, ``ISA.X86.Eval.Dup.Effects.returned),
      (``ISA.X86.Eval.Dup.returns_dup, ``ISA.X86.Eval.returns_balanced),
      (``ISA.X86.Verify.LockPair.test, ``ISA.X86.Verify.LockPair.main),
      (``ISA.X86.Verify.LockPair.test, ``ISA.X86.Verify.MainStack.test),
      (``ISA.X86.Verify.SplitPushed.main, ``ISA.X86.Verify.LockPair.main),
      (``ISA.X86.Verify.SplitPushed.test, ``ISA.X86.Verify.LockPair.test),
      (``ISA.X86.Verify.SplitReady.finish, ``ISA.X86.Verify.SplitReady.finishPair),
      (``ISA.X86.Verify.SplitReady.finish, ``ISA.X86.Verify.SplitPushed.main),
      (``ISA.X86.Verify.SplitReady.finish, ``ISA.X86.Verify.SplitPushed.test),
      (``ISA.X86.Verify.SplitReady.duplicate, ``ISA.X86.Verify.SplitReady.prior),
      (``ISA.X86.Verify.SplitReady.duplicate, ``ISA.X86.Eval.Dup.returns_dup),
      (``ISA.X86.Verify.DupRuntime.returned, ``ISA.X86.Verify.SplitReady.duplicate),
      (``ISA.X86.Verify.DupRuntime.returned, ``ISA.X86.Verify.SplitReady.finishPair),
      (``ISA.X86.Verify.DupRuntime.returned, ``ISA.X86.Verify.LockPair.main),
      (``ISA.X86.Verify.DupRuntime.returned, ``ISA.X86.Verify.LockPair.test),
      (``ISA.X86.Verify.returns_dup, ``ISA.X86.Verify.reachSplitPush),
      (``ISA.X86.Verify.returns_dup, ``ISA.X86.Verify.DupRuntime.returned),
      (``ISA.X86.Verify.returns_dup, ``ISA.Spend.scriptCheck_dup),
      (``ISA.X86.Verify.SequencePool.Dup.allocator, ``ISA.X86.Verify.SequencePool.Dup.allocatorAt),
      (``ISA.X86.Verify.SequencePool.Dup.allocatorAt, ``ISA.Core.SequencePool.reader_fresh),
      (``ISA.X86.Verify.SequencePool.Dup.allocatorAt, ``ISA.Core.SequencePool.Earlier.belowReader),
      (``ISA.X86.Verify.SequencePool.Dup.allocatorAt, ``ISA.X86.Verify.SequencePool.duplicateAt),
      (``ISA.X86.Verify.SequencePool.Dup.growth, ``ISA.X86.Verify.SequencePool.Dup.growthAt),
      (``ISA.X86.Verify.SequencePool.Dup.growthAt, ``ISA.X86.Verify.SequencePool.Dup.prepared),
      (``ISA.X86.Verify.SequencePool.Dup.growthAt, ``ISA.X86.Verify.SequencePool.fullAt),
      (``ISA.X86.Verify.SequencePool.KeyHash.inherited, ``ISA.X86.Verify.SequencePool.Supply.frame),
      (``ISA.X86.Verify.SequencePool.KeyHash.inherited, ``ISA.X86.Verify.SequencePool.history),
      (``ISA.X86.Verify.SequencePool.KeyHash.inherited, ``ISA.X86.Verify.SequencePool.Supply.path),
      (``ISA.X86.Verify.SequencePool.KeyHash.inherited,
        ``ISA.X86.Verify.SequencePool.Supply.delete),
      (``ISA.X86.Verify.SequencePool.KeyHash.runtime,
        ``ISA.X86.Verify.SequencePool.KeyHash.inherited),
      (``ISA.X86.Verify.SequencePool.KeyHash.runtime, ``ISA.X86.Verify.DupPrefix.capacity),
      (``ISA.X86.Verify.SequencePool.KeyHash.runtime,
        ``ISA.X86.Verify.SequencePool.Dup.allocatorAt),
      (``ISA.X86.Verify.SequencePool.KeyHash.runtime, ``ISA.X86.Verify.SequencePool.Dup.growthAt),
      (``ISA.X86.Verify.SequencePool.KeyHash.runtime, ``ISA.X86.Verify.SequencePool.library),
      (``ISA.X86.Verify.SequencePool.KeyHash.runtime, ``ISA.X86.Verify.SequencePool.deleteAt),
      (``ISA.X86.Verify.SequencePool.KeyHash.duplicate,
        ``ISA.X86.Verify.SequencePool.KeyHash.reach),
      (``ISA.X86.Verify.SequencePool.KeyHash.duplicate, ``ISA.X86.Verify.DupPrefix.capacity),
      (``ISA.X86.Verify.SequencePool.KeyHash.duplicate, ``ISA.X86.Verify.SequencePool.Split.supply),
      (``ISA.X86.Verify.SequencePool.KeyHash.duplicate,
        ``ISA.X86.Verify.SequencePool.KeyHash.runtime),
      (``ISA.X86.Verify.SequencePool.KeyHash.duplicate, ``ISA.X86.Verify.DupPrefix.copyKey),
      (``ISA.X86.Verify.SequencePool.KeyHash.duplicate, ``ISA.Core.StackItems.Owned.span),
      (``ISA.X86.Verify.SequencePool.KeyHash.duplicate, ``ISA.Core.StackItems.Contents.tail),
      (``ISA.X86.Verify.SequencePool.Dup.runtime, ``ISA.X86.Verify.SequencePool.Split.inherited),
      (``ISA.X86.Verify.SequencePool.Dup.runtime, ``ISA.X86.Verify.SequencePool.Dup.allocator),
      (``ISA.X86.Verify.SequencePool.Dup.runtime, ``ISA.X86.Verify.SequencePool.Dup.growth),
      (``ISA.X86.Verify.SequencePool.Dup.runtime, ``ISA.X86.Verify.SequencePool.stackReleases),
      (``ISA.X86.Verify.SequencePool.Dup.agrees, ``ISA.X86.Verify.SequencePool.Dup.runtime),
      (``ISA.X86.Verify.SequencePool.Dup.agrees, ``ISA.X86.Verify.SequencePool.Dup.table),
      (``ISA.X86.Verify.SequencePool.Dup.agrees, ``ISA.X86.Verify.SequencePool.Split.supply),
      (``ISA.X86.Verify.SequencePool.Dup.agrees, ``ISA.X86.Verify.SequencePool.Split.unlocking),
      (``ISA.X86.Verify.SequencePool.Dup.agrees, ``ISA.X86.Verify.SequencePool.Split.locking),
      (``ISA.X86.Verify.SequencePool.Dup.agrees, ``ISA.X86.Verify.SequencePool.Split.unlockHeap),
      (``ISA.X86.Verify.SequencePool.Dup.agrees, ``ISA.Core.SplitScript.single),
      (``ISA.X86.Verify.SequencePool.Dup.agrees, ``ISA.X86.Verify.returns_dup),
      (``ISA.X86.Verify.SequencePool.Supply.firstLibrary,
        ``ISA.X86.Verify.SequencePool.Supply.firstLibraryAt),
      (``ISA.X86.Verify.SequencePool.Supply.firstLibraryAt, ``ISA.X86.Verify.SequencePool.library),
      (``ISA.X86.Verify.SequencePool.interpreter, ``ISA.X86.Verify.SequencePool.interpreterAt),
      (``ISA.X86.Verify.SequencePool.interpreterAt,
        ``ISA.X86.Verify.SequencePool.Supply.allocations),
      (``ISA.X86.Verify.SequencePool.interpreterAt,
        ``ISA.X86.Verify.SequencePool.Supply.firstLibraryAt),
      (``ISA.X86.Verify.SequencePool.interpreterAt, ``ISA.X86.Verify.SequencePool.history),
      (``ISA.X86.Verify.SequencePool.interpreterAt, ``ISA.X86.Verify.SequencePool.Layout.insert),
      (``ISA.X86.Verify.SequencePool.interpreterAt, ``ISA.X86.Verify.SequencePool.readerRelease),
      (``ISA.X86.Verify.SequencePool.Split.unlocking, ``ISA.Core.SplitScript.scripts),
      (``ISA.X86.Verify.SequencePool.Split.unlockingInPage, ``ISA.Core.SplitScript.scriptsInPage),
      (``ISA.X86.Verify.SequencePool.Dup.table, ``ISA.X86.Verify.SequencePool.Dup.tableFor),
      (``ISA.X86.Verify.SequencePool.Dup.tableFor, ``ISA.Core.SplitScript.frame),
      (``ISA.X86.Verify.SequencePool.Dup.tableFor, ``ISA.Core.SplitScript.apart),
      (``ISA.X86.Verify.SequencePool.KeyHash.entry, ``ISA.X86.Verify.SequencePool.Split.supply),
      (``ISA.X86.Verify.SequencePool.KeyHash.entry, ``ISA.X86.Verify.SequencePool.Split.context),
      (``ISA.X86.Verify.SequencePool.KeyHash.entry, ``ISA.X86.Verify.SequencePool.Split.original),
      (``ISA.X86.Verify.SequencePool.KeyHash.entry,
        ``ISA.X86.Verify.SequencePool.Split.unlockingInPage),
      (``ISA.X86.Verify.SequencePool.KeyHash.entry, ``ISA.X86.Verify.SequencePool.Split.locking),
      (``ISA.X86.Verify.SequencePool.KeyHash.entry, ``ISA.X86.Verify.SequencePool.Split.caller),
      (``ISA.X86.Verify.SequencePool.KeyHash.entry, ``ISA.X86.Verify.SequencePool.Split.guards),
      (``ISA.X86.Verify.SequencePool.KeyHash.entry, ``ISA.X86.Verify.SequencePool.interpreterAt),
      (``ISA.X86.Verify.SequencePool.KeyHash.reach, ``ISA.Spend.PushSequence.pairLength),
      (``ISA.X86.Verify.SequencePool.KeyHash.reach, ``ISA.Spend.keyHashLength),
      (``ISA.X86.Verify.SequencePool.KeyHash.reach, ``ISA.X86.Verify.SequencePool.KeyHash.entry),
      (``ISA.X86.Verify.SequencePool.KeyHash.reach, ``ISA.X86.Verify.SequencePool.Dup.tableFor),
      (``ISA.X86.Verify.SequencePool.KeyHash.reach, ``ISA.X86.Verify.reachKeyHashDup),
      (``ISA.X86.Eval.Dup.enter, ``ISA.X86.Eval.Dup.enterPrefix),
      (``ISA.X86.Eval.Dup.enterPrefix, ``ISA.X86.Eval.firstTokenCount),
      (``ISA.X86.Eval.Dup.enterPrefix, ``ISA.X86.Eval.Dup.route),
      (``ISA.X86.Eval.Dup.enterPrefix, ``ISA.X86.Eval.Numeric.mappedAfterRead),
      (``ISA.X86.Eval.Dup.enterPrefix, ``ISA.X86.Eval.Copy.NopWrites.exit),
      (``ISA.X86.Verify.UnlockPushed.restored, ``ISA.X86.Verify.UnlockingCall.afterEffects),
      (``ISA.X86.Verify.UnlockPushed.pass, ``ISA.X86.Verify.Unlocked.passHeaders),
      (``ISA.X86.Verify.UnlockPushed.pass, ``ISA.X86.Verify.UnlockPushed.restored),
      (``ISA.X86.Verify.Unlocked.passHeaders, ``ISA.X86.Verify.skipBackup),
      (``ISA.X86.Verify.Unlocked.passHeaders, ``ISA.X86.Verify.secondWithHeaders),
      (``ISA.X86.Verify.SplitPath.locking, ``ISA.X86.Verify.SplitPath.frame),
      (``ISA.X86.Verify.SplitPath.locking, ``ISA.X86.Verify.LockFrame.locking),
      (``ISA.X86.Verify.SplitPath.context, ``ISA.X86.Verify.SplitPath.frame),
      (``ISA.X86.Verify.SplitPath.context, ``ISA.X86.Verify.LockFrame.context),
      (``ISA.X86.Verify.SplitPath.inputs, ``ISA.X86.Verify.SplitPath.frame),
      (``ISA.X86.Verify.SplitPath.inputs, ``ISA.X86.Verify.LockFrame.inputs),
      (``ISA.X86.Verify.SplitReady.duplicate, ``ISA.X86.Verify.DupTable.atCall),
      (``ISA.X86.Verify.unlock_sequence, ``ISA.X86.Verify.reachUnlocking),
      (``ISA.X86.Verify.unlock_sequence, ``ISA.X86.Verify.Zero.unlockInputs),
      (``ISA.X86.Verify.unlock_sequence, ``ISA.X86.Eval.Payload.returns_sequence),
      (``ISA.X86.Verify.UnlockedSequence.pass, ``ISA.X86.Verify.UnlockingCall.afterEffects),
      (``ISA.X86.Verify.UnlockedSequence.pass, ``ISA.X86.Verify.Unlocked.passHeaders),
      (``ISA.X86.Verify.UnlockedSequence.pass, ``ISA.X86.Verify.MainStack.after),
      (``ISA.X86.Verify.MainStack.after, ``ISA.Core.StackItems.Contents.after),
      (``ISA.X86.Verify.MainStack.after, ``ISA.Core.StackItems.Owned.protectedReads),
      (``ISA.X86.Verify.reachUnlockSequence, ``ISA.X86.Verify.unlock_sequence),
      (``ISA.X86.Verify.reachUnlockSequence, ``ISA.X86.Verify.UnlockedSequence.pass),
      (``ISA.X86.Verify.reachUnlockSequence, ``ISA.Spend.eval_pushSequence),
      (``ISA.X86.Verify.reachUnlockSequence, ``ISA.X86.Verify.LockFrame.inputs),
      (``ISA.X86.Verify.reachUnlockSequence, ``ISA.X86.Verify.LockFrame.context),
      (``ISA.X86.Verify.reachUnlockSequence, ``ISA.X86.Verify.LockFrame.locking),
      (``ISA.X86.Verify.reachUnlockSequence, ``ISA.X86.Verify.Locking.forCall),
      (``ISA.X86.Verify.LockStack.afterRead, ``ISA.X86.Verify.MainStack.after),
      (``ISA.X86.Verify.LockStack.afterRead, ``ISA.X86.Eval.Numeric.fieldAfterRead),
      (``ISA.X86.Verify.LockStack.afterRead, ``ISA.Core.ScriptRange.after),
      (``ISA.X86.Verify.LockStack.dup, ``ISA.X86.Verify.DupTable.atCall),
      (``ISA.X86.Verify.LockStack.dup, ``ISA.X86.Eval.Dup.enterPrefix),
      (``ISA.X86.Verify.LockStack.dup, ``ISA.X86.Verify.LockStack.afterRead),
      (``ISA.X86.Verify.LockStack.dup, ``ISA.Core.ScriptRange.drop),
      (``ISA.X86.Verify.reachDupPrefix, ``ISA.X86.Verify.reachUnlockSequence),
      (``ISA.X86.Verify.reachDupPrefix, ``ISA.X86.Verify.LockStack.dup),
      (``ISA.X86.Verify.reachKeyHashDup, ``ISA.X86.Verify.reachDupPrefix),
      (``ISA.X86.Verify.reachKeyHashDup, ``ISA.Core.StackItems.Contents.head),
      (``ISA.X86.Verify.reachKeyHashDup, ``ISA.Core.StackItems.Contents.tail),
      (``ISA.X86.Verify.reachKeyHashDup, ``ISA.Spend.keyHashEncoding),
      (``ISA.X86.Verify.reachKeyHashDup, ``ISA.Spend.PushSequence.pairLength),
      (``ISA.X86.Eval.Dup.prepare, ``ISA.X86.Eval.Payload.sparePrepared_frame),
      (``ISA.X86.Eval.Dup.prepare, ``ISA.X86.Eval.Dup.alignedTemp),
      (``ISA.X86.Eval.Dup.inlineCopy, ``ISA.Core.Copy.Prefix.advance),
      (``ISA.X86.Eval.Dup.inlineCopy, ``ISA.Core.Copy.start),
      (``ISA.Core.StackItems.Contents.append, ``ISA.Core.StackItems.Contents.after),
      (``ISA.Core.StackItems.Owned.framed, ``ISA.Core.StackItems.Owned.protectedReads),
      (``ISA.Core.StackItems.Owned.release, ``ISA.Core.StackItems.Owned.extended),
      (``ISA.Core.StackItems.Contents.released, ``ISA.Core.StackItems.Contents.kept)] do
    unless (env.find? proof).get!.getUsedConstantsAsSet.contains part do
      throwError "{proof} missing direct edge to {part}"

private def constructors : List Name := [``ISA.RV64.NewEngine.returns_empty, ``ISA.X86.NewEngine.returns_empty]

-- Classify each path once and pass its exact dependency set to the
-- per-client checks. Splitting the command keeps each part within
-- the same compiler heartbeat limit.
set_option maxHeartbeats 800000 in
set_option maxRecDepth 2048 in
private def forEachCheckedPath
    (check : Environment → Name → Std.HashSet Name → Lean.Elab.Command.CommandElabM Unit) :
    Lean.Elab.Command.CommandElabM Unit := do
  let env ← getEnv
  let deps := fun n => ((visit env n).run ({}, {})).2.1
  let original := [(``returns_isLockTimeSatisfied, ``decodedStep),
    (``Tokenizer.returns_one_of_barrier_disabled, ``Text.decodedStep),
    (``Tokenizer.returns_one_of_barrier_room, ``Text.decodedStep)]
  for (n, rule) in original do
    unless (deps n).contains rule do throwError "control {n} did not reach {rule}"
  -- Layout proofs establish the bytes consumed by the execution proofs.
  -- They must be independent of stepping and of either block executor.
  let layouts : List Name := [
    ``ISA.Spend.SplitFixture.entryWith,
    ``ISA.Spend.SplitFixture.entryIn,
    ``ISA.Spend.TxFixture.bodyAt,
    ``ISA.RV64.EngineWitness.Segment.Installed.subset,
    ``ISA.Spend.TxLimits.of_weight,
    ``ISA.Spend.TxRecord.inputsAt,
    ``ISA.Spend.TxRecord.outputsAt]
  for n in layouts do
    let used := deps n
    for (proof, rule) in original do
      if used.contains proof || used.contains rule then
        throwError "{n} depends on a manual proof or step rule"
    for rule in [``ISA.RV64.checked_of_decodeAt, ``ISA.X86.checked_of_decodeAt,
        ``ISA.RV64.finishes_block, ``ISA.RV64.finishesC_block, ``ISA.X86.finishes_block,
        ``ISA.RV64.arrives_block, ``ISA.X86.arrives_block,
        ``ISA.RV64.checked_arrives_block, ``ISA.X86.checked_arrives_block,
        ``ISA.RV64.returns_block, ``ISA.RV64.returnsC_block, ``ISA.X86.returns_block] do
      if used.contains rule then throwError "{n} depends on execution via {rule}"
    if n == ``ISA.Spend.SplitFixture.entryWith then
      for (caller, parts) in [
          (n, [``ISA.Spend.SplitFixture.entry, ``ISA.RV64.EngineWitness.Segment.loadWith]),
          (``ISA.Spend.SplitFixture.lockingWith,
            [``ISA.Spend.SplitFixture.locking, ``ISA.RV64.EngineWitness.Segment.overlay]),
          (``ISA.Spend.SplitFixture.unlockingWith,
            [``ISA.Spend.SplitFixture.unlocking, ``ISA.RV64.EngineWitness.Segment.overlay]),
          (``ISA.RV64.EngineWitness.Segment.readFieldWith,
            [``ISA.RV64.EngineWitness.Segment.readField, ``ISA.RV64.EngineWitness.Segment.overlay]),
          (``ISA.RV64.EngineWitness.Segment.installedWith,
            [``ISA.RV64.EngineWitness.Segment.installed, ``ISA.RV64.EngineWitness.Segment.overlay]),
          (``ISA.RV64.EngineWitness.Segment.outsideReadWith,
            [``ISA.RV64.EngineWitness.Segment.outsideWith])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      unless used.contains ``ISA.RV64.EngineWitness.Segment.readFieldWith do
        throwError "{n} omits the represented transaction read"
    if n == ``ISA.Spend.SplitFixture.entryIn then
      for (caller, part) in [
          (n, ``ISA.Spend.SplitFixture.entryWith),
          (``ISA.Spend.SplitFixture.lockingIn, ``ISA.Spend.SplitFixture.lockingWith),
          (``ISA.Spend.SplitFixture.unlockingIn, ``ISA.Spend.SplitFixture.unlockingWith),
          (``ISA.RV64.EngineWitness.Segment.Installed.stock,
            ``ISA.RV64.EngineWitness.Segment.loadWith_zero),
          (``ISA.RV64.EngineWitness.Segment.Installed.installed,
            ``ISA.RV64.EngineWitness.Segment.installedWith),
          (``ISA.RV64.EngineWitness.Segment.Installed.mapped,
            ``ISA.RV64.EngineWitness.Segment.mappedWith),
          (``ISA.RV64.EngineWitness.Segment.Installed.readField,
            ``ISA.RV64.EngineWitness.Segment.readFieldWith),
          (``ISA.RV64.EngineWitness.Segment.Installed.records,
            ``ISA.RV64.EngineWitness.Segment.recordsWith)] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      unless used.contains ``ISA.RV64.EngineWitness.Segment.readFieldWith do
        throwError "{n} omits the selected input fields"
    if n == ``ISA.Spend.TxFixture.bodyAt then
      for (caller, parts) in [
          (n, [``ISA.Spend.TxFixture.Loader.complete]),
          (``ISA.Spend.TxFixture.Loader.complete,
            [``ISA.Spend.TxFixture.Loader.inputHeader, ``ISA.Spend.TxFixture.Loader.inputAt,
             ``ISA.Spend.TxFixture.Loader.outputAt]),
          (``ISA.Spend.TxFixture.Loader.inputAt,
            [``ISA.Spend.TxFixture.Loader.slot, ``ISA.Spend.TxFixture.Loader.selectedData,
             ``ISA.Spend.TxRecord.inputsAt, ``ISA.Spend.TxFixture.poolAt]),
          (``ISA.Spend.TxFixture.Loader.outputAt,
            [``ISA.Spend.TxFixture.slotAt, ``ISA.Spend.TxRecord.outputsAt,
             ``ISA.Spend.TxFixture.poolAt]),
          (``ISA.Spend.TxFixture.Loader.selectedData,
            [``ISA.Spend.TxRecord.selectedFrom, ``ISA.Spend.SplitFixture.unlockingWith,
             ``ISA.Spend.TxFixture.Loader.selectedHeader]),
          (``ISA.Spend.TxFixture.Loader.slot,
            [``ISA.Spend.TxFixture.slotAt, ``ISA.RV64.EngineWitness.Segment.readFieldWith]),
          (``ISA.Spend.TxFixture.Loader.stored,
            [``ISA.Spend.TxFixture.ordered, ``ISA.Spend.TxFixture.gap,
             ``ISA.RV64.EngineWitness.Segment.installed])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.RV64.EngineWitness.Segment.outsideWith,
          ``ISA.Spend.TxFixture.Kept.read, ``ISA.Spend.TxRecord.inputFrom,
          ``ISA.Spend.TxRecord.outputAt] do
        unless used.contains part do throwError "{n} omits the recorded transaction edge {part}"
    if n == ``ISA.RV64.EngineWitness.Segment.Installed.subset then
      for part in [``ISA.RV64.EngineWitness.Segment.installed,
          ``ISA.RV64.EngineWitness.Segment.Installed.installed] do
        unless (env.find? n).get!.getUsedConstantsAsSet.contains part do
          throwError "{n} omits the common listed bytes of {part}"
      unless used.contains ``ISA.RV64.EngineWitness.Segment.installedWith do
        throwError "{n} omits the overlaid memory readback"
    if n == ``ISA.Spend.TxLimits.of_weight then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.Spend.TxLimits.of_strippedSize,
          ``BtcLean.Block.strippedSize_bound_of_weight_le,
          ``BtcLean.Block.strippedSize_eq] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``BtcLean.Serialize.Bytes.encode_length, ``BtcLean.Packed.encodeElems_uint8,
          ``BtcLean.Serialize.encodeBitVecLE_length] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.Spend.TxRecord.inputsAt then
      for (caller, part) in [
          (n, ``ISA.Spend.TxRecord.inputAt),
          (``ISA.Spend.TxRecord.selectedAt, ``ISA.Spend.TxRecord.inputAt),
          (``ISA.Spend.TxRecord.inputAt, ``ISA.Spend.TxRecord.inputFrom),
          (``ISA.Spend.TxRecord.selectedFrom, ``ISA.Spend.TxRecord.inputFrom),
          (``ISA.Spend.TxRecord.outputsAt, ``ISA.Spend.TxRecord.outputAt)] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      unless used.contains ``BtcLean.Impl.Btcd.RiscV.readLE_store32 do
        throwError "{n} omits the 32-bit record fields"
    if n == ``ISA.Spend.TxRecord.inputsAt || n == ``ISA.Spend.TxRecord.outputsAt then
      unless used.contains ``BtcLean.Impl.Btcd.RiscV.readLE_store64 do
        throwError "{n} omits the 64-bit record fields"
    logInfo m!"{n} checks the transaction layout independently of execution"
  let rv := [``ISA.RV64.both_layouts, ``ISA.RV64.checked_both_layouts,
    ``ISA.RV64.Tokenizer.returns_one_of_barrier_disabled,
    ``ISA.RV64.Barrier.reserve,
    ``ISA.RV64.Barrier.finish, ``ISA.RV64.Barrier.retry,
    ``ISA.RV64.Barrier.afterFlush,
    ``ISA.RV64.Barrier.returns,
    ``ISA.RV64.Next.finishError, ``ISA.RV64.Next.returns_error_enabled,
    ``ISA.RV64.Next.returns_of_failed_read_enabled,
    ``ISA.RV64.Next.Pair.log, ``ISA.RV64.Next.Pair.first,
    ``ISA.RV64.Next.Pair.finish, ``ISA.RV64.Next.Pair.second, ``ISA.RV64.Next.Pair.publish,
    ``ISA.RV64.Next.returns_one_capacity, ``ISA.RV64.Next.returns_direct_enabled,
    ``ISA.RV64.Next.returns_prefixed_enabled, ``ISA.RV64.Next.returns_of_read_enabled,
    ``ISA.RV64.Next.returns_next_enabled,
    ``ISA.RV64.Next.Pair.second_cursor, ``ISA.RV64.Next.Pair.publish_cursor,
    ``ISA.RV64.Next.enabledDirect_cursor, ``ISA.RV64.Next.enabledPrefix_cursor,
    ``ISA.RV64.Next.returns_direct_enabled_cursor,
    ``ISA.RV64.Next.returns_prefixed_enabled_cursor,
    ``ISA.RV64.Next.returns_of_read_enabled_cursor,
    ``ISA.RV64.Next.returns_next_enabled_cursor,
    ``ISA.RV64.Next.enabledDirect, ``ISA.RV64.Next.enabledPrefix,
    ``ISA.RV64.Next.logThree, ``ISA.RV64.Next.returns_one_of_barrier_enabled,
    ``ISA.RV64.Next.finishOne,
    ``ISA.RV64.Tokenizer.returns_one_of_barrier_room, ``ISA.RV64.Scan.returns_of_next,
    ``ISA.RV64.Next.returns_false_of_stopped, ``ISA.RV64.Next.returns_one_of_barrier_disabled,
    ``ISA.RV64.Next.returns_direct, ``ISA.RV64.Next.returns_prefixed, ``ISA.RV64.Next.returns_of_read,
    ``ISA.RV64.Next.returns_error, ``ISA.RV64.Next.returns_of_failed_read,
    ``ISA.RV64.Next.returns_next, ``ISA.RV64.Scan.run_of_next, ``ISA.RV64.Scan.returns_scan,
    ``ISA.RV64.Scan.next_enabled, ``ISA.RV64.Scan.returns_scan_enabled]
  let compact := [``ISA.RV64.CoreFinality.returns_isFinalTx, ``ISA.RV64.CoreFinality.checked_isFinalTx,
    ``ISA.RV64.GetOp.returns_getScriptOp,
    ``ISA.RV64.GetOp.returns_withRoom, ``ISA.RV64.GetOp.returns_vector,
    ``ISA.RV64.SigOps.returns_word, ``ISA.RV64.SigOps.returns_getSigOpCount]
  let x86 := [``ISA.X86.returns_isLockTimeSatisfied, ``ISA.X86.checked_isLockTimeSatisfied,
    ``ISA.X86.CoreFinality.returns_isFinalTx, ``ISA.X86.CoreFinality.checked_isFinalTx,
    ``ISA.X86.Barrier.reserve,
    ``ISA.X86.Barrier.finish, ``ISA.X86.Barrier.retry,
    ``ISA.X86.Barrier.afterFlush,
    ``ISA.X86.Barrier.returns,
    ``ISA.X86.Next.finishError, ``ISA.X86.Next.returns_error_enabled,
    ``ISA.X86.Next.returns_of_failed_read_enabled,
    ``ISA.X86.Next.Pair.log, ``ISA.X86.Next.Pair.first,
    ``ISA.X86.Next.Pair.finish, ``ISA.X86.Next.Pair.second, ``ISA.X86.Next.Pair.publish,
    ``ISA.X86.Next.returns_one_capacity, ``ISA.X86.Next.returns_direct_enabled,
    ``ISA.X86.Next.returns_prefixed_enabled, ``ISA.X86.Next.returns_of_read_enabled,
    ``ISA.X86.Next.returns_next_enabled,
    ``ISA.X86.Next.Pair.second_cursor, ``ISA.X86.Next.Pair.publish_cursor,
    ``ISA.X86.Next.enabledDirect_cursor, ``ISA.X86.Next.enabledPrefix_cursor,
    ``ISA.X86.Next.returns_direct_enabled_cursor,
    ``ISA.X86.Next.returns_prefixed_enabled_cursor,
    ``ISA.X86.Next.returns_of_read_enabled_cursor,
    ``ISA.X86.Next.returns_next_enabled_cursor,
    ``ISA.X86.Next.enabledDirect, ``ISA.X86.Next.enabledPrefix,
    ``ISA.X86.Next.logThree, ``ISA.X86.Next.returns_one_of_barrier_enabled,
    ``ISA.X86.Next.finishOne,
    ``ISA.X86.GetOp.returns_getScriptOp,
    ``ISA.X86.GetOp.returns_withRoom, ``ISA.X86.GetOp.returns_vector,
    ``ISA.X86.SigOps.returns_word, ``ISA.X86.SigOps.returns_getSigOpCount,
    ``ISA.X86.Scan.returns_of_next, ``ISA.X86.Next.returns_false_of_stopped,
    ``ISA.X86.Next.returns_one_of_barrier_disabled, ``ISA.X86.Next.returns_direct,
    ``ISA.X86.Next.returns_prefixed, ``ISA.X86.Next.returns_of_read,
    ``ISA.X86.Next.returns_error, ``ISA.X86.Next.returns_of_failed_read,
    ``ISA.X86.Next.returns_next, ``ISA.X86.Scan.run_of_next, ``ISA.X86.Scan.returns_scan,
    ``ISA.X86.Scan.next_enabled, ``ISA.X86.Scan.returns_scan_enabled]
  let rvCalls := [``ISA.RV64.Next.concat_of_failed_read, ``ISA.RV64.Next.enter_box,
    ``ISA.RV64.Barrier.enterTwo, ``ISA.RV64.Barrier.enterThree, ``ISA.RV64.Barrier.capacity,
    ``ISA.RV64.Barrier.spill, ``ISA.RV64.Barrier.flush,
    ``ISA.RV64.Barrier.reload,
    ``ISA.RV64.Barrier.recheck,
    ``ISA.RV64.Next.testOne, ``ISA.RV64.Next.callThree, ``ISA.RV64.Next.fillThree,
    ``ISA.RV64.Next.run_of_width,
    ``ISA.RV64.Next.testDirect, ``ISA.RV64.Next.sizeDirect,
    ``ISA.RV64.Next.testPrefix, ``ISA.RV64.Next.sizePrefix,
    ``ISA.RV64.Next.testError, ``ISA.RV64.Next.box_of_failed_read,
    ``ISA.RV64.Next.arrives_one, ``ISA.RV64.Next.Pair.call, ``ISA.RV64.Next.Pair.fill,
    ``ISA.RV64.GetOp.alloc, ``ISA.RV64.GetOp.release,
    ``ISA.RV64.GetOp.parse, ``ISA.RV64.GetOp.parseVector,
    ``ISA.RV64.GetOp.copyGrowth, ``ISA.RV64.GetOp.copyReuse,
    ``ISA.RV64.GetOp.capacity,
    ``ISA.RV64.GetOp.reuse, ``ISA.RV64.GetOp.enter,
    ``ISA.RV64.GetOp.bodyWithRoom,
    ``ISA.RV64.GetOp.afterAlloc,
    ``ISA.RV64.GetOp.skipRelease, ``ISA.RV64.GetOp.afterRelease, ``ISA.RV64.GetOp.install,
    ``ISA.RV64.GetOp.grow, ``ISA.RV64.GetOp.releaseOld,
    ``ISA.RV64.GetOp.growth,
    ``ISA.RV64.GetOp.expand,
    ``ISA.RV64.GetOp.body, ``ISA.RV64.SigOps.increment, ``ISA.RV64.SigOps.first,
    ``ISA.RV64.SigOps.next, ``ISA.RV64.SigOps.call, ``ISA.RV64.SigOps.loop]
  let x86Calls := [``ISA.X86.Next.concat_of_failed_read, ``ISA.X86.Next.enter_box,
    ``ISA.X86.Barrier.enterTwo, ``ISA.X86.Barrier.enterThree, ``ISA.X86.Barrier.capacity,
    ``ISA.X86.Barrier.spill, ``ISA.X86.Barrier.flush,
    ``ISA.X86.Barrier.reload,
    ``ISA.X86.Barrier.recheck,
    ``ISA.X86.Next.testOne, ``ISA.X86.Next.callThree, ``ISA.X86.Next.fillThree,
    ``ISA.X86.Next.run_of_width,
    ``ISA.X86.Next.testDirect, ``ISA.X86.Next.sizeDirect,
    ``ISA.X86.Next.testPrefix, ``ISA.X86.Next.sizePrefix,
    ``ISA.X86.Next.testError, ``ISA.X86.Next.box_of_failed_read,
    ``ISA.X86.Next.arrives_one, ``ISA.X86.Next.Pair.call, ``ISA.X86.Next.Pair.fill,
    ``ISA.X86.GetOp.alloc, ``ISA.X86.GetOp.release,
    ``ISA.X86.GetOp.parse, ``ISA.X86.GetOp.parseVector,
    ``ISA.X86.GetOp.copyGrowth, ``ISA.X86.GetOp.copyReuse,
    ``ISA.X86.GetOp.capacity,
    ``ISA.X86.GetOp.reuse, ``ISA.X86.GetOp.enter,
    ``ISA.X86.GetOp.bodyWithRoom,
    ``ISA.X86.GetOp.afterAlloc,
    ``ISA.X86.GetOp.skipRelease, ``ISA.X86.GetOp.afterRelease, ``ISA.X86.GetOp.install,
    ``ISA.X86.GetOp.grow, ``ISA.X86.GetOp.releaseOld,
    ``ISA.X86.GetOp.growth,
    ``ISA.X86.GetOp.expand,
    ``ISA.X86.GetOp.body, ``ISA.X86.SigOps.increment, ``ISA.X86.SigOps.first,
    ``ISA.X86.SigOps.next, ``ISA.X86.SigOps.call, ``ISA.X86.SigOps.loop]
  let checkedRet := [``ISA.RV64.Guard.returns_initialized, ``ISA.RV64.Eval.cleanup,
    ``ISA.RV64.Verify.shortP2SH, ``ISA.RV64.Verify.shortWitness,
    ``ISA.RV64.Verify.P2SH.finish,
    ``ISA.RV64.Verify.Witness.finish,
    ``ISA.RV64.Verify.Witness.restore,
    ``ISA.RV64.Verify.retire,
    ``ISA.RV64.Eval.retire,
    ``ISA.RV64.Eval.retireAfter,
    ``ISA.RV64.Eval.retireStatus,
    ``ISA.RV64.Eval.returns_afterReport,
    ``ISA.RV64.Eval.AtHandler.returns_report,
    ``ISA.RV64.GetOp.leaveWithAccess,
    ``ISA.RV64.SigOps.checked_word, ``ISA.RV64.SigOps.checked_getSigOpCount,
    ``ISA.RV64.StackCopy.cleanup,
    ``ISA.RV64.Verify.cleanup, ``ISA.RV64.Number.cleanup, ``ISA.RV64.StackMove.cleanup]
  let interpreter := [``ISA.RV64.Verify.start, ``ISA.RV64.Verify.initialized,
    ``ISA.RV64.SigOps.incrementWithAccess, ``ISA.RV64.SigOps.firstWithAccess,
    ``ISA.RV64.SigOps.nextWithAccess, ``ISA.RV64.SigOps.callWithAccess,
    ``ISA.RV64.SigOps.loopWithAccess,
    ``ISA.RV64.GetOp.copyGrowthWithAccess, ``ISA.RV64.GetOp.copyReuseWithAccess,
    ``ISA.RV64.GetOp.checkedCopyGrowth, ``ISA.RV64.GetOp.checkedCopyReuse,
    ``ISA.RV64.GetOp.capacityWithAccess,
    ``ISA.RV64.GetOp.rejectAtWithAccess, ``ISA.RV64.GetOp.publishAtWithAccess,
    ``ISA.RV64.GetOp.parsePayloadWithAccess, ``ISA.RV64.GetOp.parsePrefixedWithAccess,
    ``ISA.RV64.GetOp.parseWithAccess, ``ISA.RV64.GetOp.parseVectorWithAccess,
    ``ISA.RV64.GetOp.bodyWithAccess, ``ISA.RV64.GetOp.checked_getScriptOp,
    ``ISA.RV64.GetOp.reuseWithAccess, ``ISA.RV64.GetOp.writeResultWithAccess,
    ``ISA.RV64.GetOp.bodyWithAccessAndRoom, ``ISA.RV64.GetOp.checked_withRoom,
    ``ISA.RV64.GetOp.checkedExpand, ``ISA.RV64.GetOp.checked_vector,
    ``ISA.RV64.GetOp.allocWithAccess, ``ISA.RV64.GetOp.releaseWithAccess,
    ``ISA.RV64.GetOp.afterAllocWithAccess, ``ISA.RV64.GetOp.skipReleaseWithAccess,
    ``ISA.RV64.GetOp.afterReleaseWithAccess, ``ISA.RV64.GetOp.installWithAccess,
    ``ISA.RV64.GetOp.checkedGrow, ``ISA.RV64.GetOp.checkedReleaseOld, ``ISA.RV64.GetOp.checkedGrowth,
    ``ISA.RV64.NewEngine.selectInput, ``ISA.RV64.NewEngine.requestEngine,
    ``ISA.RV64.NewEngine.clearEngine,
    ``ISA.RV64.NewEngine.install,
    ``ISA.RV64.NewEngine.requestPair,
    ``ISA.RV64.NewEngine.requestScripts,
    ``ISA.RV64.NewEngine.installHeaders,
    ``ISA.RV64.NewEngine.AtPair.toLoop, ``ISA.RV64.NewEngine.enterLoop,
    ``ISA.RV64.NewEngine.requestParse, ``ISA.RV64.NewEngine.AtLoop.first,
    ``ISA.RV64.NewEngine.enterParser,
    ``ISA.RV64.Parse.start, ``ISA.RV64.Parse.firstNext,
    ``ISA.RV64.Next.checked_of_lookup, ``ISA.RV64.Next.checked_stopped,
    ``ISA.RV64.Parse.finish, ``ISA.RV64.Parse.exhausted, ``ISA.RV64.Parse.returns_empty,
    ``ISA.RV64.Next.checked_width, ``ISA.RV64.Next.checked_testOne,
    ``ISA.RV64.Next.checked_finishOne, ``ISA.RV64.Next.checked_arrives_one,
    ``ISA.RV64.Next.checked_one,
    ``ISA.RV64.Parse.repeatCall, ``ISA.RV64.Parse.consume,
    ``ISA.RV64.Parse.loop, ``ISA.RV64.Parse.returns_widthOne,
    ``ISA.RV64.Next.PushAccess.branch, ``ISA.RV64.Next.checked_direct,
    ``ISA.RV64.Next.checked_length, ``ISA.RV64.Next.checked_payload,
    ``ISA.RV64.Next.checked_prefixed, ``ISA.RV64.Next.checked_of_read,
    ``ISA.RV64.Scan.start, ``ISA.RV64.Scan.callNext, ``ISA.RV64.Scan.testSuccess,
    ``ISA.RV64.Scan.returnFalse, ``ISA.RV64.Scan.returns_checked,
    ``ISA.RV64.Scan.reach_malformed, ``ISA.RV64.Scan.returns_malformed,
    ``ISA.RV64.PushOnly.start, ``ISA.RV64.PushOnly.callNext, ``ISA.RV64.PushOnly.testOpcode,
    ``ISA.RV64.PushOnly.returnTrue, ``ISA.RV64.PushOnly.returns_complete, ``ISA.RV64.PushOnly.returns_pushOnly,
    ``ISA.RV64.PushOnly.advance, ``ISA.RV64.PushOnly.returnError, ``ISA.RV64.PushOnly.reachOrReturn,
    ``ISA.RV64.PushOnly.failed, ``ISA.RV64.PushOnly.returns_all,
    ``ISA.RV64.Parse.returns_malformed_at,
    ``ISA.RV64.Parse.consume_read, ``ISA.RV64.Parse.loop_complete, ``ISA.RV64.Parse.returns_complete,
    ``ISA.RV64.Next.checked_direct_bounds, ``ISA.RV64.Next.checked_header,
    ``ISA.RV64.Next.checked_payload_bounds, ``ISA.RV64.Next.checked_error,
    ``ISA.RV64.Next.checked_concat, ``ISA.RV64.Next.checked_box,
    ``ISA.RV64.Next.checked_box_of_concat, ``ISA.RV64.Next.checked_publish_error,
    ``ISA.RV64.Next.checked_failed_read, ``ISA.RV64.Parse.startLoop,
    ``ISA.RV64.Parse.reach_failure, ``ISA.RV64.Parse.returnError, ``ISA.RV64.Parse.returns_malformed,
    ``ISA.RV64.NewEngine.advanceParse, ``ISA.RV64.NewEngine.exitParse,
    ``ISA.RV64.NewEngine.Parsing.run, ``ISA.RV64.NewEngine.Parsing.step,
    ``ISA.RV64.NewEngine.AtLoop.parseBoth, ``ISA.RV64.NewEngine.parseScripts,
    ``ISA.RV64.NewEngine.assign,
    ``ISA.RV64.NewEngine.requestMain, ``ISA.RV64.NewEngine.requestAlt,
    ``ISA.RV64.NewEngine.installMain, ``ISA.RV64.NewEngine.installAlt, ``ISA.RV64.NewEngine.skipWitness,
    ``ISA.RV64.NewEngine.Parsed.toMain, ``ISA.RV64.NewEngine.AtMain.toAlt, ``ISA.RV64.NewEngine.AtAlt.toTokenizer,
    ``ISA.RV64.NewEngine.initStacks,
    ``ISA.RV64.NewEngine.selectHeader, ``ISA.RV64.NewEngine.AtTokenizer.select,
    ``ISA.RV64.NewEngine.clearTokenizer, ``ISA.RV64.NewEngine.fillTokenizer,
    ``ISA.RV64.NewEngine.AtTokenizer.initialize,
    ``ISA.RV64.NewEngine.copyTransaction, ``ISA.RV64.NewEngine.installIndex,
    ``ISA.RV64.NewEngine.leaveSuccess, ``ISA.RV64.NewEngine.AtCopy.finish, ``ISA.RV64.NewEngine.Ready.finish,
    ``ISA.RV64.NewEngine.returns_widthOne,
    ``ISA.RV64.NewEngine.stepOfReturn, ``ISA.RV64.NewEngine.AtLoop.parsePair,
    ``ISA.RV64.NewEngine.ParseInput.run, ``ISA.RV64.NewEngine.ParseInput.step,
    ``ISA.RV64.NewEngine.inspectHash, ``ISA.RV64.NewEngine.hashPointer,
    ``ISA.RV64.NewEngine.requestPairUnlessHash, ``ISA.RV64.NewEngine.requestScriptsUnlessHash,
    ``ISA.RV64.NewEngine.returns_unlessHash,
    ``ISA.RV64.NewEngine.AtAltWith.toWitness, ``ISA.RV64.NewEngine.callWitness,
    ``ISA.RV64.NewEngine.AtAlt.toBuild, ``ISA.RV64.NewEngine.returns_unexpected,
    ``ISA.RV64.BuildWitness.returns_absent, ``ISA.RV64.NewEngine.resumeWitness,
    ``ISA.RV64.NewEngine.returns_witnessAbsent,
    ``ISA.RV64.BuildWitness.callTest, ``ISA.RV64.BuildWitness.test_none,
    ``ISA.RV64.BuildWitness.requestBox, ``ISA.RV64.BuildWitness.reject, ``ISA.RV64.BuildWitness.run,
    ``ISA.RV64.PushOnly.returns_preserving,
    ``ISA.RV64.NewEngine.prepareChecks, ``ISA.RV64.NewEngine.reachHash,
    ``ISA.RV64.NewEngine.callPushOnly, ``ISA.RV64.NewEngine.BeforeChecks.toPush,
    ``ISA.RV64.NewEngine.ParseInput.runPushOnly, ``ISA.RV64.NewEngine.AtPush.run,
    ``ISA.RV64.NewEngine.markHash, ``ISA.RV64.NewEngine.AfterPush.requestPair,
    ``ISA.RV64.NewEngine.requestScriptsHash,
    ``ISA.RV64.NewEngine.ObjectCall.toLoopWith, ``ISA.RV64.NewEngine.AtLoopWith.parsePair,
    ``ISA.RV64.NewEngine.AtMarkedPair.toLoop, ``ISA.RV64.NewEngine.AtLoopWith.parseMarked,
    ``ISA.RV64.NewEngine.parseScriptsHash,
    ``ISA.RV64.NewEngine.assignAtZero, ``ISA.RV64.NewEngine.FrameData.toMain,
    ``ISA.RV64.NewEngine.AtMainWith.toAlt, ``ISA.RV64.NewEngine.AtAltWith.toTokenizer,
    ``ISA.RV64.NewEngine.AtTokenizerWith.select, ``ISA.RV64.NewEngine.AtTokenizerWith.initialize,
    ``ISA.RV64.NewEngine.AtCopyWith.finish, ``ISA.RV64.NewEngine.ReadyWith.finish,
    ``ISA.RV64.NewEngine.ParsedWith.toMarkedMain, ``ISA.RV64.NewEngine.ParsedWith.markedStacks,
    ``ISA.RV64.NewEngine.AtTokenizerWith.finishHash, ``ISA.RV64.NewEngine.returns_hash,
    ``ISA.RV64.NewEngine.requestPushError, ``ISA.RV64.NewEngine.leavePushError,
    ``ISA.RV64.NewEngine.AtPush.decline, ``ISA.RV64.NewEngine.Declined.reject,
    ``ISA.RV64.NewEngine.returns_notPushOnly,
    ``ISA.RV64.NewEngine.returns_complete,
    ``ISA.RV64.NewEngine.rejectParse, ``ISA.RV64.NewEngine.InvalidInput.run,
    ``ISA.RV64.NewEngine.returns_malformed_sig, ``ISA.RV64.NewEngine.returns_malformed_pk,
    ``ISA.RV64.Execute.enter, ``ISA.RV64.Execute.firstStep, ``ISA.RV64.Execute.toStep,
    ``ISA.RV64.Next.checked_readSlice, ``ISA.RV64.Execute.ToNext.readOfRead,
    ``ISA.RV64.Execute.readStepOfRead, ``ISA.RV64.Execute.readStep, ``ISA.RV64.Execute.readFirst,
    ``ISA.RV64.Execute.ReadPath.dispatch, ``ISA.RV64.Execute.PushDispatch.resume,
    ``ISA.RV64.Execute.ReadPath.push,
    ``ISA.RV64.Execute.firstPush, ``ISA.RV64.Execute.newEngineFirstPush,
    ``ISA.RV64.Execute.stackLimitPush, ``ISA.RV64.Execute.PushAfter.resumeLoop,
    ``ISA.RV64.Execute.FirstPush.nextStep, ``ISA.RV64.Execute.PushReady.push,
    ``ISA.RV64.Execute.FirstPush.secondPush,
    ``ISA.RV64.Execute.dupOne, ``ISA.RV64.Execute.dispatchDup,
    ``ISA.RV64.Execute.ReadCall.counted, ``ISA.RV64.Execute.CountedDispatch.dup,
    ``ISA.RV64.Execute.ReadPath.dup, ``ISA.RV64.Execute.PushReady.dup,
    ``ISA.RV64.Execute.PushAfter.loop, ``ISA.RV64.Execute.FirstPush.sequence,
    ``ISA.RV64.Execute.executePushSequence,
    ``ISA.RV64.Execute.executePushSequenceControl, ``ISA.RV64.Execute.PushAfter.condition,
    ``ISA.RV64.Execute.PushAfter.loopControl, ``ISA.RV64.Execute.FirstPush.sequenceControl,
    ``ISA.RV64.Execute.callNext, ``ISA.RV64.Execute.AtStep.toNext,
    ``ISA.RV64.Execute.firstNext,
    ``ISA.RV64.Execute.ToNext.run, ``ISA.RV64.Execute.FirstToken.call,
    ``ISA.RV64.Execute.firstOpcode,
    ``ISA.RV64.Execute.opcodeEntry, ``ISA.RV64.Execute.smallOpcode,
    ``ISA.RV64.Execute.smallElement, ``ISA.RV64.Execute.active,
    ``ISA.RV64.Execute.AtOpcode.dispatch, ``ISA.RV64.Execute.firstDispatch,
    ``ISA.RV64.Execute.dispatchEntry, ``ISA.RV64.Execute.selectZero, ``ISA.RV64.Execute.skipGrowth,
    ``ISA.RV64.Execute.pushZero, ``ISA.RV64.Execute.leaveZero, ``ISA.RV64.Execute.leaveOpcode,
    ``ISA.RV64.Execute.dispatchZero,
    ``ISA.RV64.Execute.DispatchCall.zero, ``ISA.RV64.Execute.ZeroDispatched.resume,
    ``ISA.RV64.Execute.firstZero,
    ``ISA.RV64.Execute.moreBytes, ``ISA.RV64.Execute.leaveMore, ``ISA.RV64.Execute.again,
    ``ISA.RV64.Execute.AfterZero.more, ``ISA.RV64.Execute.repeatStep,
    ``ISA.RV64.Execute.secondNext, ``ISA.RV64.Execute.ToNext.runAt,
    ``ISA.RV64.Execute.TokenAt.call, ``ISA.RV64.Execute.secondOpcode,
    ``ISA.RV64.Execute.SecondOpcode.nop, ``ISA.RV64.Execute.NopCall.finish,
    ``ISA.RV64.Execute.zeroNop, ``ISA.RV64.Execute.AfterNop.drop,
    ``ISA.RV64.Execute.zeroNopDropped, ``ISA.RV64.Execute.zeroNopObserved,
    ``ISA.RV64.Execute.executeZeroNop, ``ISA.RV64.Execute.returns_zeroNop,
    ``ISA.RV64.NewEngine.returns_widthOneUnlessHash,
    ``ISA.RV64.Execute.NopReady.run, ``ISA.RV64.Execute.NopReady.check,
    ``ISA.RV64.Execute.NopChecked.advance, ``ISA.RV64.Execute.NopReady.loop,
    ``ISA.RV64.Execute.zeroNopsDropped, ``ISA.RV64.Execute.executeZeroNops,
    ``ISA.RV64.Execute.returns_zeroNops,
    ``ISA.RV64.Execute.stackLimit, ``ISA.RV64.Execute.singleDone,
    ``ISA.RV64.Execute.AfterZero.drop, ``ISA.RV64.Execute.dropAfterZero,
    ``ISA.RV64.Execute.requestDrop, ``ISA.RV64.Execute.leaveDrop,
    ``ISA.RV64.Execute.DropRequest.finish,
    ``ISA.RV64.Execute.DropCall.run, ``ISA.RV64.Execute.zeroDropped,
    ``ISA.RV64.Execute.ignoreDrop, ``ISA.RV64.Execute.plainScript, ``ISA.RV64.Execute.finishScript,
    ``ISA.RV64.Execute.leaveStep, ``ISA.RV64.Execute.resumeStep,
    ``ISA.RV64.Execute.Dropped.finish, ``ISA.RV64.Execute.StepDone.check,
    ``ISA.RV64.Execute.zeroCondition,
    ``ISA.RV64.Execute.conditionEntry, ``ISA.RV64.Execute.conditionPlain, ``ISA.RV64.Execute.cleanOne,
    ``ISA.RV64.Execute.checkPop,
    ``ISA.RV64.Execute.nipEntry, ``ISA.RV64.Execute.nipIndex, ``ISA.RV64.Execute.nipLoad,
    ``ISA.RV64.Execute.leaveNip, ``ISA.RV64.Execute.nipOne,
    ``ISA.RV64.Execute.popEntry, ``ISA.RV64.Execute.callNip, ``ISA.RV64.Execute.leavePopEmpty,
    ``ISA.RV64.Execute.popOne, ``ISA.RV64.Execute.popEmpty,
    ``ISA.RV64.Execute.toPop,
    ``ISA.RV64.Execute.AtPop.empty, ``ISA.RV64.Execute.AtCondition.observe,
    ``ISA.RV64.Execute.zeroObserved,
    ``ISA.RV64.Execute.requestFalse, ``ISA.RV64.Execute.leaveFalse,
    ``ISA.RV64.Execute.leaveLoop, ``ISA.RV64.Execute.leaveWrapper,
    ``ISA.RV64.Execute.Observed.box,
    ``ISA.RV64.Execute.FalseCopy.finish, ``ISA.RV64.Execute.executeZero,
    ``ISA.RV64.Execute.returns_zero,
    ``ISA.RV64.Execute.selectPositive, ``ISA.RV64.Execute.leavePositive,
    ``ISA.RV64.Execute.requestNumber,
    ``ISA.RV64.Execute.encodeNumber, ``ISA.RV64.Execute.numberSlice,
    ``ISA.RV64.Execute.numberRoom, ``ISA.RV64.Execute.pushNumber,
    ``ISA.RV64.Execute.leavePushInt,
    ``ISA.RV64.Execute.numberJump,
    ``ISA.RV64.Execute.encodeFirst,
    ``ISA.RV64.Execute.finishNumber,
    ``ISA.RV64.Execute.DispatchCall.positive,
    ``ISA.RV64.Execute.AtNumber.request,
    ``ISA.RV64.Execute.returnNumber, ``ISA.RV64.Execute.firstPushed,
    ``ISA.RV64.Execute.Pushed.resume, ``ISA.RV64.Execute.firstPositive,
    ``ISA.RV64.Execute.AfterPositive.drop, ``ISA.RV64.Execute.AfterPositive.dropped,
    ``ISA.RV64.Execute.Dropped.positive, ``ISA.RV64.Execute.PositiveDone.check,
    ``ISA.RV64.Execute.positiveCondition,
    ``ISA.RV64.Execute.leavePopPositive, ``ISA.RV64.Execute.leaveTrue,
    ``ISA.RV64.Execute.popPositive,
    ``ISA.RV64.Execute.AtPop.positive, ``ISA.RV64.Execute.PositiveCondition.observe,
    ``ISA.RV64.Execute.castScan, ``ISA.RV64.Execute.leavePopPayload,
    ``ISA.RV64.Execute.popPayload, ``ISA.RV64.Execute.AtPop.payload,
    ``ISA.RV64.Execute.FirstPush.payloadDrop, ``ISA.RV64.Execute.PayloadDone.check,
    ``ISA.RV64.Execute.PayloadCondition.observe, ``ISA.RV64.Execute.FirstPush.observed,
    ``ISA.RV64.Execute.returns_payloadAbsent, ``ISA.RV64.Execute.returns_payloadUnexpected,
    ``ISA.RV64.Execute.returns_pushSequenceAbsent, ``ISA.RV64.Execute.returns_pushSequenceUnexpected,
    ``ISA.RV64.Execute.PushCondition.observe, ``ISA.RV64.Execute.toPopTop,
    ``ISA.RV64.Execute.popFromStack, ``ISA.RV64.Execute.popTop,
    ``ISA.RV64.Execute.nipTop, ``ISA.RV64.Execute.PoppedStack.finish,
    ``ISA.RV64.Execute.returns_splitPush,
    ``ISA.RV64.Execute.returns_dup, ``ISA.RV64.Execute.executeDup,
    ``ISA.RV64.Execute.memEqual,
    ``ISA.Spend.KeyHashFixture.rvReject_of_weight,
    ``ISA.RV64.EngineWitness.KeyHash.verifierKey_of_weight,
    ``ISA.RV64.EngineWitness.KeyHash.verifierEncoding_of_weight,
    ``ISA.RV64.EngineWitness.KeyHash.verifierParser_of_weight,
    ``ISA.RV64.EngineWitness.KeyHash.verifierTransaction_of_weight,
    ``ISA.RV64.EngineWitness.KeyHash.verifierTransaction,
    ``ISA.RV64.EngineWitness.KeyHash.baseVerifier,
    ``ISA.RV64.EngineWitness.KeyHash.checkSigPopped,
    ``ISA.RV64.EngineWitness.KeyHash.checkSigLoaded,
    ``ISA.RV64.EngineWitness.KeyHash.checkSigDispatch,
    ``ISA.RV64.EngineWitness.KeyHash.equalFinished,
    ``ISA.RV64.EngineWitness.KeyHash.equalVerified,
    ``ISA.RV64.EngineWitness.KeyHash.equalDecision,
    ``ISA.RV64.EngineWitness.KeyHash.equalPlaced,
    ``ISA.RV64.EngineWitness.KeyHash.equalCompared,
    ``ISA.RV64.EngineWitness.KeyHash.equalLoaded,
    ``ISA.RV64.EngineWitness.KeyHash.equalDispatch,
    ``ISA.RV64.EngineWitness.KeyHash.keyHashPushed,
    ``ISA.RV64.EngineWitness.KeyHash.baseVerifierHolding,
    ``ISA.RV64.EngineWitness.KeyHash.hashStepHolding,
    ``ISA.RV64.EngineWitness.KeyHash.hashStep,
    ``ISA.RV64.EngineWitness.KeyHash.hashPublished,
    ``ISA.RV64.EngineWitness.KeyHash.hashReturned,
    ``ISA.RV64.EngineWitness.KeyHash.ripemdSumReply,
    ``ISA.RV64.EngineWitness.KeyHash.ripemdWriteReply,
    ``ISA.RV64.EngineWitness.KeyHash.ripemdWriteEntry,
    ``ISA.RV64.EngineWitness.KeyHash.ripemd,
    ``ISA.RV64.EngineWitness.KeyHash.sha256Reply,
    ``ISA.RV64.EngineWitness.KeyHash.sha256,
    ``ISA.RV64.EngineWitness.KeyHash.hash,
    ``ISA.RV64.EngineWitness.KeyHash.request,
    ``ISA.RV64.EngineWitness.KeyHash.mapped,
    ``ISA.RV64.EngineWitness.KeyHash.dispatch,
    ``ISA.RV64.EngineWitness.KeyHash.selected,
    ``ISA.RV64.Execute.SplitStack.returnsDup, ``ISA.RV64.EngineWitness.Dup.agrees,
    ``ISA.RV64.Execute.executeSplitPush,
    ``ISA.RV64.Execute.SplitStack.returns,
    ``ISA.RV64.Execute.FirstPush.beforeSwitchSequence, ``ISA.RV64.Execute.executeSwitchSequence,
    ``ISA.RV64.Execute.executePairDupHolding,
    ``ISA.RV64.Execute.executeSwitchDup, ``ISA.RV64.Execute.executePairDup,
    ``ISA.RV64.Execute.FirstPush.switch,
    ``ISA.RV64.Execute.executePushVerdict, ``ISA.RV64.Execute.returns_pushSequence,
    ``ISA.RV64.Execute.PushAfter.loopUntil, ``ISA.RV64.Execute.executePushLimit,
    ``ISA.RV64.Execute.stackExcess, ``ISA.RV64.Execute.leaveDepthError,
    ``ISA.RV64.Execute.PushAfter.boxDepth, ``ISA.RV64.Execute.DepthCopy.finish,
    ``ISA.RV64.Execute.executePushOverLimit, ``ISA.RV64.Execute.returns_pushSequenceOverLimit,
    ``ISA.RV64.Execute.returns_pushLimitAbsent, ``ISA.RV64.Execute.returns_pushLimitUnexpected,
    ``ISA.RV64.Execute.FirstPush.finish, ``ISA.RV64.Execute.returns_payload,
    ``ISA.RV64.Execute.PoppedTrue.finish,
    ``ISA.RV64.Execute.executePositive, ``ISA.RV64.Execute.returns_positive,
    ``ISA.RV64.Execute.firstNumber, ``ISA.RV64.Execute.SingletonReady.run,
    ``ISA.RV64.Execute.SingletonChecked.advance, ``ISA.RV64.Execute.SingletonChecked.loop,
    ``ISA.RV64.Execute.AfterPositive.numberDropped, ``ISA.RV64.Execute.executeNumberSuffix,
    ``ISA.RV64.Execute.returns_numberSuffix,
    ``ISA.RV64.Execute.returns_numberSuffixAbsent,
    ``ISA.RV64.Execute.executeNumberOverLimit, ``ISA.RV64.Execute.returns_numberOverLimit,
    ``ISA.RV64.Execute.SingletonReady.boxOver, ``ISA.RV64.Execute.OverCopy.finish,
    ``ISA.RV64.Execute.executeZeroOverLimit, ``ISA.RV64.Execute.returns_zeroOverLimit,
    ``ISA.RV64.EngineWitness.positiveRun, ``ISA.RV64.EngineWitness.dropReadbacks,
    ``ISA.RV64.EngineWitness.agrees,
    ``ISA.RV64.EngineWitness.SequenceWit.agrees,
    ``ISA.RV64.EngineWitness.SequenceWit.agreesLimit,
    ``ISA.RV64.EngineWitness.Split.agrees,
    ``ISA.RV64.EngineWitness.Sequence.agrees,
    ``ISA.RV64.EngineWitness.Sequence.agreesLimit,
    ``ISA.RV64.EngineWitness.Push.agrees, ``ISA.RV64.EngineWitness.Push.accepted,
    ``ISA.RV64.EngineWitness.Push.slots, ``ISA.RV64.EngineWitness.Push.dropReadbacks,
    ``ISA.RV64.EngineWitness.ZeroNop.agrees, ``ISA.RV64.EngineWitness.ZeroNop.readbacks,
    ``ISA.RV64.Verify.policyOff, ``ISA.RV64.Verify.firstFill, ``ISA.RV64.Verify.enter,
    ``ISA.RV64.Verify.invoke, ``ISA.RV64.Verify.secondFill, ``ISA.RV64.Verify.fourthFill,
    ``ISA.RV64.Verify.firstEval, ``ISA.RV64.Verify.secondEval,
    ``ISA.RV64.Verify.prepareSig, ``ISA.RV64.Verify.preparePk,
    ``ISA.RV64.Verify.invokeKeeping, ``ISA.RV64.Verify.fourthFillKeeping,
    ``ISA.RV64.Verify.secondEvalKeeping, ``ISA.RV64.Verify.preparePkKeeping,
    ``ISA.RV64.Verify.requestPk, ``ISA.RV64.Verify.passStack,
    ``ISA.RV64.Verify.passNumber, ``ISA.RV64.Verify.reachPkNumeric,
    ``ISA.RV64.Verify.evaluateKeeping, ``ISA.RV64.Verify.numericAfterEmpty,
    ``ISA.RV64.Verify.routePlain, ``ISA.RV64.Verify.finishPlain,
    ``ISA.RV64.Verify.finishNumericEmpty, ``ISA.RV64.Verify.returns_numericEmpty,
    ``ISA.RV64.Verify.evaluateNops, ``ISA.RV64.Verify.testInherited,
    ``ISA.RV64.Verify.finishNumericNops, ``ISA.RV64.Verify.returns_numericNops,
    ``ISA.RV64.Verify.requestStackCopy, ``ISA.RV64.Verify.copyNumber,
    ``ISA.RV64.Verify.reachCopyNumber,
    ``ISA.RV64.Verify.saveCopyVector, ``ISA.RV64.Verify.requestCopyPayload,
    ``ISA.RV64.Verify.startCopyPayload, ``ISA.RV64.Verify.copyPayloadNumber,
    ``ISA.RV64.Verify.reachCopyPayload,
    ``ISA.RV64.Verify.copySingle, ``ISA.RV64.Verify.installCopy,
    ``ISA.RV64.Verify.finishCopyNumber, ``ISA.RV64.Verify.publishCopyNumber,
    ``ISA.RV64.Verify.saveNumber,
    ``ISA.RV64.Verify.passSavedNumber, ``ISA.RV64.Verify.evaluateSavedNops,
    ``ISA.RV64.Verify.returnSavedNumber,
    ``ISA.RV64.Verify.testSavedNumber, ``ISA.RV64.Verify.decideSavedNumber,
    ``ISA.RV64.Verify.evaluate, ``ISA.RV64.Verify.runSig, ``ISA.RV64.Verify.runPk,
    ``ISA.RV64.Verify.thirdFill, ``ISA.RV64.Verify.both, ``ISA.RV64.Verify.reject,
    ``ISA.RV64.Verify.readyForSig, ``ISA.RV64.Verify.reachPk,
    ``ISA.RV64.Verify.reachSig,
    ``ISA.RV64.Verify.finish, ``ISA.RV64.Verify.rejects_empty, ``ISA.RV64.Verify.returns_empty,
    ``ISA.RV64.Verify.scanItem, ``ISA.RV64.Verify.topItem, ``ISA.RV64.Verify.singleItem,
    ``ISA.RV64.Verify.destroyOne, ``ISA.RV64.Verify.dropPayload, ``ISA.RV64.Verify.dropHeader,
    ``ISA.RV64.Verify.destroyMain, ``ISA.RV64.Verify.releaseAtMain, ``ISA.RV64.Verify.finishAtMain,
    ``ISA.RV64.Verify.dropSavedPayload, ``ISA.RV64.Verify.dropSavedHeader,
    ``ISA.RV64.Verify.releaseSaved,
    ``ISA.RV64.Verify.returnBoth, ``ISA.RV64.Verify.returns_savedNops,
    ``ISA.RV64.Verify.evaluateSavedEmpty, ``ISA.RV64.Verify.returns_savedEmpty,
    ``ISA.RV64.VerifySavedWitness.agrees, ``ISA.RV64.VerifySavedWitness.savedRun,
    ``ISA.RV64.Verify.releasePayload, ``ISA.RV64.Verify.finishOne,
    ``ISA.RV64.Verify.destroyFirst, ``ISA.RV64.Verify.destroyNext, ``ISA.RV64.Verify.skipCopy,
    ``ISA.RV64.Verify.dropPayloadAt, ``ISA.RV64.Verify.dropArray,
    ``ISA.RV64.Verify.releaseSelected, ``ISA.RV64.Verify.returnArray,
    ``ISA.RV64.Verify.TwoItems.start, ``ISA.RV64.Verify.TwoItems.next,
    ``ISA.RV64.Verify.finishTwo, ``ISA.RV64.Verify.returnReportedPair,
    ``ISA.RV64.Verify.Pending.first, ``ISA.RV64.Verify.Pending.advance,
    ``ISA.RV64.Verify.Pending.release, ``ISA.RV64.Verify.Pending.finish,
    ``ISA.RV64.Verify.finishStack,
    ``ISA.RV64.Verify.MainStack.test, ``ISA.RV64.Verify.returnStackDecision,
    ``ISA.RV64.Verify.returnReportedStack, ``ISA.RV64.Verify.returnFalseStack,
    ``ISA.RV64.Verify.finishStackShort, ``ISA.RV64.Verify.MainStack.choice,
    ``ISA.RV64.Verify.MainStack.finish,
    ``ISA.RV64.Verify.finishSequence,
    ``ISA.RV64.Verify.returns_sequence,
    ``ISA.RV64.Verify.MainStack.failed, ``ISA.RV64.Verify.finishExcess,
    ``ISA.RV64.Verify.returns_sequenceOverLimit,
    ``ISA.RV64.Verify.returnFalsePair, ``ISA.RV64.Verify.returnPairDecision,
    ``ISA.RV64.Verify.finishPairShort,
    ``ISA.RV64.Verify.noProgram, ``ISA.RV64.Verify.accept, ``ISA.RV64.Verify.unexpected,
    ``ISA.RV64.Verify.publish,
    ``ISA.RV64.Verify.acceptWithCopy, ``ISA.RV64.Verify.unexpectedWithCopy,
    ``ISA.RV64.Verify.noProgramWithCopy, ``ISA.RV64.Verify.publishSaved,
    ``ISA.RV64.Verify.inspectWitness, ``ISA.RV64.Verify.plain, ``ISA.RV64.Verify.afterP2SH,
    ``ISA.RV64.Verify.returnDecision,
    ``ISA.RV64.Verify.clearProgram, ``ISA.RV64.Verify.selectP2SH, ``ISA.RV64.Verify.invokeWitness,
    ``ISA.RV64.Verify.missedWitness, ``ISA.RV64.Verify.noWitness, ``ISA.RV64.Verify.invokeP2SH,
    ``ISA.RV64.Verify.callP2SH, ``ISA.RV64.Verify.callWitness,
    ``ISA.RV64.Verify.P2SH.enter, ``ISA.RV64.Verify.P2SH.inlineFirst,
    ``ISA.RV64.Verify.P2SH.externalFirst, ``ISA.RV64.Verify.P2SH.pushLength,
    ``ISA.RV64.Verify.P2SH.checkLast, ``ISA.RV64.Verify.P2SH.inspect,
    ``ISA.RV64.Verify.P2SH.returns_matches,
    ``ISA.RV64.Verify.Witness.enter, ``ISA.RV64.Verify.Witness.checkLength,
    ``ISA.RV64.Verify.Witness.inlineHeader, ``ISA.RV64.Verify.Witness.externalHeader,
    ``ISA.RV64.Verify.Witness.inspect, ``ISA.RV64.Verify.Witness.decideHeader,
    ``ISA.RV64.Verify.Witness.returns_none,
    ``ISA.RV64.Verify.Witness.copyProgram, ``ISA.RV64.Verify.Witness.beginCopy,
    ``ISA.RV64.Verify.Witness.copy, ``ISA.RV64.Verify.Witness.install,
    ``ISA.RV64.Verify.Witness.afterNew,
    ``ISA.RV64.Verify.Witness.select, ``ISA.RV64.Verify.Witness.request,
    ``ISA.RV64.Verify.Witness.reachNew, ``ISA.RV64.Verify.Witness.resume,
    ``ISA.RV64.Verify.Witness.returns_some,
    ``ISA.RV64.Verify.chooseP2SH, ``ISA.RV64.Verify.chooseWitness, ``ISA.RV64.Verify.chooseLegacy,
    ``ISA.RV64.Verify.chooseShort,
    ``ISA.RV64.Verify.routeShort,
    ``ISA.RV64.Verify.finishShort,
    ``ISA.RV64.Verify.Continuation.finish,
    ``ISA.RV64.Verify.fromPositivePk,
    ``ISA.RV64.Verify.returns_positive,
    ``ISA.RV64.VerifyWitness.agrees, ``ISA.RV64.VerifyWitness.positiveRun,
    ``ISA.RV64.VerifyPairExample.agrees, ``ISA.RV64.VerifyPairExample.accepted,
    ``ISA.RV64.Verify.lockingDup, ``ISA.RV64.Verify.DupPushed.finish,
    ``ISA.RV64.Verify.returns_dup, ``ISA.RV64.VerifyDupFixture.agrees,
    ``ISA.RV64.VerifySplitFixture.agrees,
    ``ISA.RV64.Verify.returns_splitPush,
    ``ISA.RV64.VerifySplitFixture.KeyHash.pushCommitment,
    ``ISA.RV64.VerifySplitFixture.KeyHash.equalEntry,
    ``ISA.RV64.VerifySplitFixture.KeyHash.compareCommitment,
    ``ISA.RV64.VerifySplitFixture.KeyHash.afterOperands,
    ``ISA.RV64.VerifySplitFixture.KeyHash.prepareBoolean,
    ``ISA.RV64.VerifySplitFixture.KeyHash.fillBoolean,
    ``ISA.RV64.VerifySplitFixture.KeyHash.branchBoolean,
    ``ISA.RV64.VerifySplitFixture.KeyHash.branchCaller,
    ``ISA.RV64.VerifySplitFixture.KeyHash.failComparison,
    ``ISA.RV64.VerifySplitFixture.KeyHash.reject,
    ``ISA.RV64.VerifySplitFixture.KeyHash.reachCheckSig,
    ``ISA.RV64.VerifySplitFixture.KeyHash.reachSigCall,
    ``ISA.RV64.VerifySplitFixture.KeyHash.reachBoundSigCall,
    ``ISA.RV64.VerifySplitFixture.KeyHash.readCommitment,
    ``ISA.RV64.VerifySplitFixture.KeyHash.commitmentSupply,
    ``ISA.RV64.VerifySplitFixture.KeyHash.reachCommitment,
    ``ISA.RV64.VerifySplitFixture.KeyHash.stackResult,
    ``ISA.RV64.VerifySplitFixture.KeyHash.copyResult,
    ``ISA.RV64.VerifySplitFixture.KeyHash.allocateResult,
    ``ISA.RV64.VerifySplitFixture.KeyHash.dropCopy,
    ``ISA.RV64.VerifySplitFixture.KeyHash.hashReturned,
    ``ISA.RV64.VerifySplitFixture.KeyHash.callRipemd,
    ``ISA.RV64.VerifySplitFixture.KeyHash.callWrite,
    ``ISA.RV64.VerifySplitFixture.KeyHash.callSha,
    ``ISA.RV64.VerifySplitFixture.KeyHash.beginSha,
    ``ISA.RV64.VerifySplitFixture.KeyHash.acquire,
    ``ISA.RV64.VerifySplitFixture.KeyHash.enterHash,
    ``ISA.RV64.VerifySplitFixture.KeyHash.duplicate,
    ``ISA.RV64.VerifySplitFixture.reachDupPrefix, ``ISA.RV64.VerifySplitFixture.KeyHash.reach,
    ``ISA.RV64.Verify.MainStack.enterDup, ``ISA.RV64.Eval.Dup.enterPrefix,
    ``ISA.RV64.Eval.handlerAtWithState,
    ``ISA.RV64.Verify.reachUnlockSequence,
    ``ISA.RV64.Verify.reachSplitPush,
    ``ISA.RV64.VerifySequenceExample.agrees,
    ``ISA.RV64.VerifySequenceExample.accepted,
    ``ISA.RV64.VerifySequenceExample.readbacks,
    ``ISA.RV64.VerifyPairExample.readbacks,
    ``ISA.RV64.VerifyWitness.readbacks,
    ``ISA.RV64.Verify.returns_positiveNops,
    ``ISA.RV64.Verify.fromNopPk, ``ISA.RV64.Verify.returns_bothNops,
    ``ISA.RV64.Verify.unlock_numeric,
    ``ISA.RV64.Verify.Nonmatching.p2sh, ``ISA.RV64.Verify.Nonmatching.witness,
    ``ISA.RV64.Verify.failedPk, ``ISA.RV64.Verify.returns_failedPk,
    ``ISA.RV64.Verify.failedSig, ``ISA.RV64.Verify.returns_failedSig,
    ``ISA.RV64.Verify.returnAfterFailureAt, ``ISA.RV64.Verify.finishFailedAt,
    ``ISA.RV64.Verify.returns_badUnlock,
    ``ISA.RV64.Verify.reachFirst, ``ISA.RV64.Verify.returns_direct,
    ``ISA.RV64.Verify.returns_malformedNops,
    ``ISA.RV64.Verify.returns_opcodeFailure,
    ``ISA.RV64.Verify.reachSigWithWitness, ``ISA.RV64.Verify.reachPkNops,
    ``ISA.RV64.Verify.returns_nopsEmpty,
    ``ISA.RV64.Verify.finishCount, ``ISA.RV64.Verify.returns_overCount,
    ``ISA.RV64.Verify.finishFailed, ``ISA.RV64.Verify.returns_malformed,
    ``ISA.RV64.Verify.returns_disabled,
    ``ISA.RV64.Verify.returns_invalid,
    ``ISA.RV64.Verify.returns_underflow,
    ``ISA.RV64.Verify.returnAfterFailure, ``ISA.RV64.Verify.returns_oversize,
    ``ISA.RV64.Verify.testZero, ``ISA.RV64.Verify.rejectItem,
    ``ISA.RV64.Verify.returnFalse, ``ISA.RV64.Verify.returns_zero,
    ``ISA.RV64.Eval.Copy.beginSuffix, ``ISA.RV64.Eval.Copy.Suffix.read,
    ``ISA.RV64.Eval.Copy.Suffix.loop, ``ISA.RV64.Eval.Copy.returns_zeroNops,
    ``ISA.RV64.Verify.returns_zeroNops,
    ``ISA.RV64.Eval.Numeric.beginSuffix, ``ISA.RV64.Eval.Copy.Suffix.loopWith,
    ``ISA.RV64.Eval.Numeric.returns_numberSuffix, ``ISA.RV64.Verify.returns_numberSuffix,
    ``ISA.RV64.Eval.Numeric.returns_numberOverLimit, ``ISA.RV64.Verify.returns_numberOverLimit,
    ``ISA.RV64.Eval.Copy.returns_zeroOverLimit, ``ISA.RV64.Verify.returns_zeroOverLimit,
    ``ISA.RV64.Verify.returnFalseItem, ``ISA.RV64.Verify.Pushed.test,
    ``ISA.RV64.Verify.secondItem, ``ISA.RV64.Verify.PairPushed.test,
    ``ISA.RV64.Verify.startPair, ``ISA.RV64.Verify.pairTest,
    ``ISA.RV64.Verify.Pushed.finish, ``ISA.RV64.Verify.returns_payload,
    ``ISA.RV64.Verify.PairPushed.finish, ``ISA.RV64.Verify.returns_pair,
    ``ISA.RV64.Verify.positiveItem, ``ISA.RV64.Verify.testPositive, ``ISA.RV64.Verify.runPositive,
    ``ISA.RV64.Memset.arrives, ``ISA.RV64.Eval.start, ``ISA.RV64.Eval.initialized,
    ``ISA.RV64.Eval.jumpNumber, ``ISA.RV64.Eval.callNumber, ``ISA.RV64.Eval.callMove,
    ``ISA.RV64.Eval.jumpOpcode, ``ISA.RV64.Eval.tableTarget, ``ISA.RV64.Eval.uncountedTarget,
    ``ISA.RV64.Number.start, ``ISA.RV64.Number.request,
    ``ISA.RV64.Number.payload, ``ISA.RV64.Number.sign, ``ISA.RV64.Number.install,
    ``ISA.RV64.Number.encoded, ``ISA.RV64.Number.returns_small,
    ``ISA.RV64.StackMove.start, ``ISA.RV64.StackMove.request,
    ``ISA.RV64.StackMove.insert, ``ISA.RV64.StackMove.returns_first,
    ``ISA.RV64.StackCopy.start, ``ISA.RV64.StackCopy.request,
    ``ISA.RV64.StackCopy.startFull, ``ISA.RV64.StackCopy.requestFull,
    ``ISA.RV64.StackCopy.insert, ``ISA.RV64.StackCopy.returns_first,
    ``ISA.RV64.Memmove.arrives, ``ISA.RV64.Memmove.invoke,
    ``ISA.RV64.StackCopy.reserve, ``ISA.RV64.StackCopy.requestData,
    ``ISA.RV64.StackCopy.copyData, ``ISA.RV64.StackCopy.publish,
    ``ISA.RV64.StackCopy.transfer, ``ISA.RV64.StackCopy.copyPayload,
    ``ISA.RV64.StackCopy.requestDataAt, ``ISA.RV64.StackCopy.copyDataAt,
    ``ISA.RV64.StackCopy.transferAt,
    ``ISA.RV64.StackCopy.beginMove, ``ISA.RV64.StackCopy.moveOne,
    ``ISA.RV64.StackCopy.relocate, ``ISA.RV64.StackCopy.moveExisting,
    ``ISA.RV64.StackCopy.releaseOld, ``ISA.RV64.StackCopy.installMoved,
    ``ISA.RV64.StackCopy.returns_moved, ``ISA.RV64.StackCopy.reserveArray,
    ``ISA.RV64.StackCopy.allocateLarger, ``ISA.RV64.StackCopy.copyLarger,
    ``ISA.RV64.StackCopy.moveLarger, ``ISA.RV64.StackCopy.returns_rearranged,
    ``ISA.RV64.StackCopy.returns_growth,
    ``ISA.RV64.StackCopy.returns_copied, ``ISA.RV64.StackCopy.allocate,
    ``ISA.RV64.StackCopy.returns_payload,
    ``ISA.RV64.Eval.Numeric.serialize, ``ISA.RV64.Eval.Numeric.insert,
    ``ISA.RV64.Eval.Numeric.cleanup, ``ISA.RV64.Eval.Numeric.push,
    ``ISA.RV64.Eval.limit, ``ISA.RV64.Eval.advance, ``ISA.RV64.Eval.exhausted,
    ``ISA.RV64.Eval.chooseSuccess, ``ISA.RV64.Eval.recordSuccess,
    ``ISA.RV64.Eval.returns_success, ``ISA.RV64.Eval.returns_last,
    ``ISA.RV64.Eval.Numeric.returns_push,
    ``ISA.RV64.Eval.afterRead, ``ISA.RV64.Eval.Numeric.returns_afterRead,
    ``ISA.RV64.Eval.charge, ``ISA.RV64.Eval.jumpNop, ``ISA.RV64.Eval.routeNop,
    ``ISA.RV64.Eval.routeEnabled, ``ISA.RV64.Eval.separator, ``ISA.RV64.Eval.dispatchOpcode,
    ``ISA.RV64.Eval.recordSeparator, ``ISA.RV64.Eval.separatorLimit,
    ``ISA.RV64.Eval.separatorChecked, ``ISA.RV64.Eval.separatorNext, ``ISA.RV64.Eval.stepSeparator,
    ``ISA.RV64.Eval.nopToLimit, ``ISA.RV64.Eval.continueLoop, ``ISA.RV64.Eval.nopNext,
    ``ISA.RV64.Eval.beginLoop, ``ISA.RV64.Eval.callReader,
    ``ISA.RV64.Eval.readOne,
    ``ISA.RV64.Eval.firstReader, ``ISA.RV64.Eval.readFailed,
    ``ISA.RV64.Eval.recordFailedRead, ``ISA.RV64.Eval.returns_failedRead,
    ``ISA.RV64.Eval.returns_malformed,
    ``ISA.RV64.Eval.returns_malformedAt, ``ISA.RV64.Eval.returns_malformedNops,
    ``ISA.RV64.Eval.disabledBranch,
    ``ISA.RV64.Eval.recordDisabled, ``ISA.RV64.Eval.returns_disabledError,
    ``ISA.RV64.Eval.returns_disabled, ``ISA.RV64.Eval.readTokenKeeping,
    ``ISA.RV64.Eval.firstHandler, ``ISA.RV64.Eval.recordInvalid,
    ``ISA.RV64.Eval.returns_invalidError, ``ISA.RV64.Eval.returns_invalid,
    ``ISA.RV64.Eval.Dup.request, ``ISA.RV64.Eval.Dup.install, ``ISA.RV64.Eval.Dup.transfer,
    ``ISA.RV64.Eval.Dup.inlineEnd, ``ISA.RV64.Eval.Dup.bulkEnd, ``ISA.RV64.Eval.Dup.growCall,
    ``ISA.RV64.Eval.Dup.release, ``ISA.RV64.Eval.Dup.resume,
    ``ISA.RV64.checkedWindow, ``ISA.RV64.Eval.underflow, ``ISA.RV64.Eval.returns_underflow,
    ``ISA.RV64.Eval.opReturn, ``ISA.RV64.Eval.checkSigAdd, ``ISA.RV64.Eval.returns_direct,
    ``ISA.RV64.Eval.Dup.copy, ``ISA.RV64.Eval.Dup.Temporary.allocate,
    ``ISA.RV64.Eval.Dup.Call.discard, ``ISA.RV64.Eval.Dup.Call.finish,
    ``ISA.RV64.Eval.Dup.returns_dup,
    ``ISA.RV64.Eval.Dup.invoke, ``ISA.RV64.Eval.Dup.Call.insert,
    ``ISA.RV64.Eval.Dup.Temporary.reachGrowth,
    ``ISA.RV64.Eval.Dup.Prefix.growth,
    ``ISA.RV64.Eval.Dup.Prefix.step,
    ``ISA.RV64.Eval.Dup.readHash, ``ISA.RV64.Eval.readTokenFrame,
    ``ISA.RV64.Eval.handlerAtWithCursor, ``ISA.RV64.Eval.Dup.enter,
    ``ISA.RV64.Eval.handlerAt, ``ISA.RV64.Eval.handlerAfterNops,
    ``ISA.RV64.Eval.AtHandler.returns_invalid,
    ``ISA.RV64.Eval.AtHandler.returns_underflow, ``ISA.RV64.Eval.AtHandler.returns_direct,
    ``ISA.RV64.Eval.AtHandler.returns_failure, ``ISA.RV64.Eval.returns_opcodeFailure,
    ``ISA.RV64.Eval.firstTokenWithMask,
    ``ISA.RV64.Eval.tooLarge, ``ISA.RV64.Eval.recordOversize,
    ``ISA.RV64.Eval.Payload.rejectSize, ``ISA.RV64.Eval.Payload.discard,
    ``ISA.RV64.Eval.Payload.returns_oversize,
    ``ISA.RV64.Eval.startLoop, ``ISA.RV64.Eval.firstIteration,
    ``ISA.RV64.Eval.firstToken,
    ``ISA.RV64.Eval.readToken, ``ISA.RV64.Eval.readAt, ``ISA.RV64.Eval.repeatNop,
    ``ISA.RV64.Eval.afterNops,
    ``ISA.RV64.Eval.returns_nops,
    ``ISA.RV64.Eval.readNopCursor, ``ISA.RV64.Eval.advanceNopCursor,
    ``ISA.RV64.Eval.checkedNopLoop, ``ISA.RV64.Eval.returns_nopProgram,
    ``ISA.RV64.Eval.repeatNopKeeping, ``ISA.RV64.Eval.readerAfterNops,
    ``ISA.RV64.Eval.Numeric.returns_positive,
    ``ISA.RV64.Eval.Numeric.finishPositive, ``ISA.RV64.Eval.Numeric.returns_positiveNops,
    ``ISA.RV64.Eval.recordCount, ``ISA.RV64.Eval.returns_countError,
    ``ISA.RV64.Eval.returns_overCount,
    ``ISA.RV64.Eval.callCopy, ``ISA.RV64.Eval.copyLimit, ``ISA.RV64.Eval.returns_copy,
    ``ISA.RV64.Eval.Copy.ready, ``ISA.RV64.Eval.Copy.insert, ``ISA.RV64.Eval.Copy.returns_zero,
    ``ISA.RV64.Eval.Payload.read, ``ISA.RV64.Eval.Payload.first, ``ISA.RV64.Eval.Payload.ready,
    ``ISA.RV64.Eval.copyDone, ``ISA.RV64.Eval.successReady,
    ``ISA.RV64.Eval.Payload.release, ``ISA.RV64.Eval.Payload.returns_released,
    ``ISA.RV64.Eval.Payload.returns_push,
    ``ISA.RV64.Eval.Payload.returns_boundedPush, ``ISA.RV64.Eval.Payload.finishPair,
    ``ISA.RV64.Eval.Payload.returns_pair,
    ``ISA.RV64.Eval.Payload.Spare.request,
    ``ISA.RV64.Eval.Payload.Spare.transfer,
    ``ISA.RV64.Eval.Payload.Spare.copy,
    ``ISA.RV64.Eval.Payload.Spare.publish,
    ``ISA.RV64.Eval.Payload.Spare.Ready.check,
    ``ISA.RV64.Eval.Payload.Spare.Layout.allocate,
    ``ISA.RV64.Eval.Payload.Spare.Layout.move,
    ``ISA.RV64.Eval.Payload.Spare.Layout.place,
    ``ISA.RV64.Eval.Payload.Spare.Layout.dispatch,
    ``ISA.RV64.Eval.Payload.sparePush,
    ``ISA.RV64.Eval.Payload.spareLimit,
    ``ISA.RV64.Eval.Payload.Full.Layout.dispatch,
    ``ISA.RV64.Eval.Payload.Full.Layout.insert,
    ``ISA.RV64.Eval.Payload.Full.countAfter,
    ``ISA.RV64.Eval.Payload.Full.Layout.resume,
    ``ISA.RV64.Eval.Payload.fullPush,
    ``ISA.RV64.Eval.Payload.fullLimit,
    ``ISA.RV64.Eval.Payload.advancePush,
    ``ISA.RV64.Eval.Payload.Sequence.Setup.readerCall,
    ``ISA.RV64.Eval.Payload.Sequence.linkedResponse,
    ``ISA.RV64.Eval.Payload.Sequence.readToken,
    ``ISA.RV64.Eval.Payload.Sequence.Current.read,
    ``ISA.RV64.Eval.Payload.Sequence.advance,
    ``ISA.RV64.Eval.Payload.Sequence.advanceAt, ``ISA.RV64.Eval.Payload.Sequence.Position.insert,
    ``ISA.RV64.Eval.Payload.Sequence.returns_splitPush,
    ``ISA.RV64.Eval.Payload.Sequence.finishAt,
    ``ISA.RV64.Eval.Payload.Sequence.Current.insert,
    ``ISA.RV64.Eval.Payload.Sequence.firstAdvance,
    ``ISA.RV64.Eval.Payload.Sequence.loop, ``ISA.RV64.Eval.Payload.Sequence.toSuccess,
    ``ISA.RV64.Eval.Payload.Sequence.finish, ``ISA.RV64.Eval.Payload.returns_sequence,
    ``ISA.RV64.Eval.Payload.Excess.reportDepth,
    ``ISA.RV64.Eval.Payload.Excess.finish,
    ``ISA.RV64.Eval.Payload.Excess.insert,
    ``ISA.RV64.Eval.Payload.Excess.loop,
    ``ISA.RV64.Eval.Payload.Excess.toError,
    ``ISA.RV64.Eval.Payload.firstExcess,
    ``ISA.RV64.Eval.Payload.returns_excess,
    ``ISA.RV64.Eval.Payload.insert, ``ISA.RV64.Eval.Payload.resume,
    ``ISA.RV64.Eval.Payload.returns_single,
    ``ISA.RV64.Eval.Payload.readyWithRefs, ``ISA.RV64.Eval.copyNext,
    ``ISA.RV64.Eval.Payload.following, ``ISA.RV64.Eval.Payload.secondReader,
    ``ISA.RV64.Eval.Payload.readAgain, ``ISA.RV64.Eval.Payload.Following.reuse,
    ``ISA.RV64.Eval.Payload.Following.readFits, ``ISA.RV64.Eval.Payload.secondFits,
    ``ISA.RV64.Eval.Payload.readLarger, ``ISA.RV64.Eval.Payload.Following.grow,
    ``ISA.RV64.Eval.Payload.second,
    ``ISA.RV64.Eval.callCopyFull, ``ISA.RV64.Eval.Payload.ReadBack.dispatch,
    ``ISA.RV64.Eval.Payload.secondCopy,
    ``ISA.RV64.Eval.Payload.append, ``ISA.RV64.Eval.Payload.secondGrowth,
    ``ISA.RV64.GetOp.checkedEnter, ``ISA.RV64.GetOp.readOne,
    ``ISA.RV64.GetOp.bodyOne, ``ISA.RV64.GetOp.returns_one,
    ``ISA.RV64.Eval.bounds, ``ISA.RV64.Eval.vectors, ``ISA.RV64.Eval.testCursor,
    ``ISA.RV64.Eval.cursors, ``ISA.RV64.Eval.setup, ``ISA.RV64.Eval.skip, ``ISA.RV64.Eval.returns_empty]
  let xInterpreter := [``ISA.X86.Eval.start, ``ISA.X86.Eval.initialized,
    ``ISA.X86.Opcode.jump,
    ``ISA.X86.NewEngine.selectInput, ``ISA.X86.NewEngine.requestEngine,
    ``ISA.X86.NewEngine.clearEngine,
    ``ISA.X86.NewEngine.install,
    ``ISA.X86.NewEngine.requestPair,
    ``ISA.X86.NewEngine.requestScripts,
    ``ISA.X86.NewEngine.installHeaders,
    ``ISA.X86.NewEngine.enterLoop,
    ``ISA.X86.NewEngine.requestParse,
    ``ISA.X86.NewEngine.enterParser,
    ``ISA.X86.Parse.start, ``ISA.X86.Parse.firstNext,
    ``ISA.X86.Next.checked_of_lookup, ``ISA.X86.Next.checked_stopped,
    ``ISA.X86.Parse.finish, ``ISA.X86.Parse.exhausted, ``ISA.X86.Parse.returns_empty,
    ``ISA.X86.Next.checked_width, ``ISA.X86.Next.checked_finishOne,
    ``ISA.X86.Next.checked_testOne, ``ISA.X86.Next.checked_arrives_one,
    ``ISA.X86.Next.checked_one, ``ISA.X86.Parse.repeatCall, ``ISA.X86.Parse.consume,
    ``ISA.X86.Parse.loop, ``ISA.X86.Parse.returns_widthOne,
    ``ISA.X86.NewEngine.advanceParse, ``ISA.X86.NewEngine.exitParse,
    ``ISA.X86.NewEngine.Parsing.run, ``ISA.X86.NewEngine.Parsing.step,
    ``ISA.X86.NewEngine.AtLoop.parseBoth, ``ISA.X86.NewEngine.parseScripts,
    ``ISA.X86.NewEngine.assign, ``ISA.X86.NewEngine.requestMain, ``ISA.X86.NewEngine.requestAlt,
    ``ISA.X86.NewEngine.installMain, ``ISA.X86.NewEngine.installAlt, ``ISA.X86.NewEngine.skipWitness,
    ``ISA.X86.NewEngine.Parsed.toMain, ``ISA.X86.NewEngine.AtMain.toAlt,
    ``ISA.X86.NewEngine.AtAlt.toTokenizer, ``ISA.X86.NewEngine.initStacks,
    ``ISA.X86.NewEngine.selectHeader, ``ISA.X86.NewEngine.AtTokenizer.select,
    ``ISA.X86.NewEngine.clearTokenizer, ``ISA.X86.NewEngine.fillTokenizer,
    ``ISA.X86.NewEngine.AtTokenizer.initialize,
    ``ISA.X86.NewEngine.copyTransaction, ``ISA.X86.NewEngine.installIndex,
    ``ISA.X86.NewEngine.leaveSuccess, ``ISA.X86.NewEngine.AtCopy.finish,
    ``ISA.X86.NewEngine.Ready.finish, ``ISA.X86.NewEngine.returns_widthOne,
    ``ISA.X86.Next.PushAccess.branch, ``ISA.X86.Next.checkedDirectBounds,
    ``ISA.X86.Next.checked_direct, ``ISA.X86.Next.checked_length,
    ``ISA.X86.Next.checked_payload, ``ISA.X86.Next.checkedPrefixBounds,
    ``ISA.X86.Next.checked_prefixed, ``ISA.X86.Next.checked_of_read,
    ``ISA.X86.Scan.start, ``ISA.X86.Scan.callNext, ``ISA.X86.Scan.testSuccess,
    ``ISA.X86.Scan.returnFalse, ``ISA.X86.Scan.returns_checked, ``ISA.X86.Scan.returns_malformed,
    ``ISA.X86.PushOnly.start, ``ISA.X86.PushOnly.callNext, ``ISA.X86.PushOnly.testOpcode,
    ``ISA.X86.PushOnly.returnTrue, ``ISA.X86.PushOnly.returns_complete, ``ISA.X86.PushOnly.returns_pushOnly,
    ``ISA.X86.PushOnly.returnError, ``ISA.X86.PushOnly.failed,
    ``ISA.X86.PushOnly.loop_all, ``ISA.X86.PushOnly.returns_all,
    ``ISA.X86.Parse.returns_malformed_at,
    ``ISA.X86.Parse.consume_read, ``ISA.X86.Parse.loop_complete, ``ISA.X86.Parse.returns_complete,
    ``ISA.X86.NewEngine.stepOfReturn, ``ISA.X86.NewEngine.AtLoop.parsePair,
    ``ISA.X86.NewEngine.ParseInput.run, ``ISA.X86.NewEngine.ParseInput.step,
    ``ISA.X86.NewEngine.inspectHash, ``ISA.X86.NewEngine.hashPointer,
    ``ISA.X86.NewEngine.requestPairUnlessHash, ``ISA.X86.NewEngine.requestScriptsUnlessHash,
    ``ISA.X86.NewEngine.returns_unlessHash,
    ``ISA.X86.NewEngine.AtAltWith.toWitness, ``ISA.X86.NewEngine.callWitness,
    ``ISA.X86.NewEngine.AtAlt.toBuild, ``ISA.X86.NewEngine.returns_unexpected,
    ``ISA.X86.BuildWitness.returns_absent, ``ISA.X86.NewEngine.resumeWitness,
    ``ISA.X86.NewEngine.returns_witnessAbsent,
    ``ISA.X86.BuildWitness.callCheck, ``ISA.X86.BuildWitness.returns_unexpected,
    ``ISA.X86.NewEngine.prepareChecks, ``ISA.X86.NewEngine.reachHash,
    ``ISA.X86.NewEngine.callPushOnly, ``ISA.X86.NewEngine.BeforeChecks.toPush,
    ``ISA.X86.NewEngine.ParseInput.runPushOnly, ``ISA.X86.NewEngine.AtPush.run,
    ``ISA.X86.NewEngine.markHash, ``ISA.X86.NewEngine.AfterPush.requestPair,
    ``ISA.X86.NewEngine.requestScriptsHash,
    ``ISA.X86.NewEngine.ObjectCall.toLoopWith, ``ISA.X86.NewEngine.AtLoopWith.parsePair,
    ``ISA.X86.NewEngine.AtMarkedPair.toLoop, ``ISA.X86.NewEngine.AtLoopWith.parseMarked,
    ``ISA.X86.NewEngine.parseScriptsHash,
    ``ISA.X86.NewEngine.assignAtZero, ``ISA.X86.NewEngine.FrameData.toMain,
    ``ISA.X86.NewEngine.AtMainWith.toAlt, ``ISA.X86.NewEngine.AtAltWith.toTokenizer,
    ``ISA.X86.NewEngine.AtTokenizerWith.select, ``ISA.X86.NewEngine.AtTokenizerWith.initialize,
    ``ISA.X86.NewEngine.AtCopyWith.finish, ``ISA.X86.NewEngine.ReadyWith.finish,
    ``ISA.X86.NewEngine.ParsedWith.toMarkedMain, ``ISA.X86.NewEngine.ParsedWith.markedStacks,
    ``ISA.X86.NewEngine.AtTokenizerWith.finishHash, ``ISA.X86.NewEngine.returns_hash,
    ``ISA.X86.NewEngine.requestPushError, ``ISA.X86.NewEngine.leavePushError,
    ``ISA.X86.NewEngine.AtPush.decline, ``ISA.X86.NewEngine.Declined.reject,
    ``ISA.X86.NewEngine.returns_notPushOnly,
    ``ISA.X86.NewEngine.returns_complete,
    ``ISA.X86.Next.checked_error, ``ISA.X86.Next.checked_concat,
    ``ISA.X86.Next.checked_box, ``ISA.X86.Next.checked_box_of_concat,
    ``ISA.X86.Next.checked_publish_error, ``ISA.X86.Next.checked_failed_read,
    ``ISA.X86.Parse.startLoop, ``ISA.X86.Parse.reach_failure,
    ``ISA.X86.Parse.returnError, ``ISA.X86.Parse.returns_malformed,
    ``ISA.X86.NewEngine.rejectParse, ``ISA.X86.NewEngine.InvalidInput.run,
    ``ISA.X86.NewEngine.returns_malformed_sig, ``ISA.X86.NewEngine.returns_malformed_pk,
    ``ISA.X86.Execute.enter, ``ISA.X86.Execute.firstStep, ``ISA.X86.Execute.toStep,
    ``ISA.X86.Next.checked_readSlice, ``ISA.X86.Execute.ToNext.readOfRead,
    ``ISA.X86.Execute.readStep, ``ISA.X86.Execute.readOpcode, ``ISA.X86.Execute.readFirst,
    ``ISA.X86.Execute.ReadOpcode.dispatchPush, ``ISA.X86.Execute.ReadOpcode.push,
    ``ISA.X86.Execute.pushStep,
    ``ISA.X86.Execute.firstPush, ``ISA.X86.Execute.newEngineFirstPush,
    ``ISA.X86.Execute.stackLimitWithin, ``ISA.X86.Execute.PushedSlice.nextStep,
    ``ISA.X86.Execute.FirstPush.nextStep, ``ISA.X86.Execute.PushReady.push,
    ``ISA.X86.Execute.FirstPush.secondPush,
    ``ISA.X86.Execute.PushStage.run, ``ISA.X86.Execute.FirstPush.sequence,
    ``ISA.X86.Execute.executePushSequence,
    ``ISA.X86.Execute.executePushSequenceWith, ``ISA.X86.Execute.PushResult.condition,
    ``ISA.X86.Execute.PushStage.runWith, ``ISA.X86.Execute.FirstPush.sequenceWith,
    ``ISA.X86.Execute.PushStage.append,
    ``ISA.X86.Execute.callNext, ``ISA.X86.Execute.AtStep.toNext, ``ISA.X86.Execute.firstNext,
    ``ISA.X86.Execute.ToNext.run, ``ISA.X86.Execute.FirstToken.call, ``ISA.X86.Execute.firstOpcode,
    ``ISA.X86.Execute.opcodeEntry, ``ISA.X86.Execute.smallOpcode,
    ``ISA.X86.Execute.AtOpcode.dispatch, ``ISA.X86.Execute.firstDispatch,
    ``ISA.X86.Execute.dispatchEntry, ``ISA.X86.Execute.AtJump.run,
    ``ISA.X86.Execute.DispatchCall.select, ``ISA.X86.Execute.firstHandler,
    ``ISA.X86.Execute.skipGrowth, ``ISA.X86.Execute.pushZero, ``ISA.X86.Execute.leaveZero,
    ``ISA.X86.Execute.leaveOpcode, ``ISA.X86.Execute.Handler.zero, ``ISA.X86.Execute.firstZero,
    ``ISA.X86.Execute.moreBytes, ``ISA.X86.Execute.leaveMore, ``ISA.X86.Execute.returnMore,
    ``ISA.X86.Execute.again, ``ISA.X86.Execute.repeatNext, ``ISA.X86.Execute.repeatAfterZero,
    ``ISA.X86.Execute.ToNext.readToken, ``ISA.X86.Execute.secondAfterZero,
    ``ISA.X86.Execute.TokenAt.call, ``ISA.X86.Execute.OpcodeCall.nop,
    ``ISA.X86.Execute.Handler.nop, ``ISA.X86.Execute.zeroNop,
    ``ISA.X86.Execute.AfterNop.drop, ``ISA.X86.Execute.zeroNopDropped,
    ``ISA.X86.Execute.executeZeroNop, ``ISA.X86.Execute.returns_zeroNop,
    ``ISA.X86.NewEngine.returns_widthOneUnlessHash,
    ``ISA.X86.Execute.NopToken.run, ``ISA.X86.Execute.NopChecked.next,
    ``ISA.X86.Execute.NopChecked.advance, ``ISA.X86.Execute.NopToken.loop,
    ``ISA.X86.Execute.zeroNopsDropped, ``ISA.X86.Execute.executeZeroNops,
    ``ISA.X86.Execute.dupOne, ``ISA.X86.Execute.OpcodeCall.dup,
    ``ISA.X86.Execute.returns_zeroNops,
    ``ISA.X86.Execute.stackLimit, ``ISA.X86.Execute.singleDone,
    ``ISA.X86.Execute.AfterZero.drop, ``ISA.X86.Execute.dropAfterZero,
    ``ISA.X86.Execute.requestDrop, ``ISA.X86.Execute.leaveDrop,
    ``ISA.X86.Execute.DropRequest.finish, ``ISA.X86.Execute.DropCall.run,
    ``ISA.X86.Execute.zeroDropped,
    ``ISA.X86.Execute.finishScript, ``ISA.X86.Execute.leaveStep, ``ISA.X86.Execute.resumeStep,
    ``ISA.X86.Execute.conditionCall, ``ISA.X86.Execute.Dropped.finish,
    ``ISA.X86.Execute.StepDone.check, ``ISA.X86.Execute.zeroCondition,
    ``ISA.X86.Execute.conditionEntry, ``ISA.X86.Execute.cleanOne, ``ISA.X86.Execute.checkPop,
    ``ISA.X86.Execute.callNip, ``ISA.X86.Execute.nipEntry, ``ISA.X86.Execute.nipTop,
    ``ISA.X86.Execute.leaveNip, ``ISA.X86.Execute.nip, ``ISA.X86.Execute.leavePopEmpty,
    ``ISA.X86.Execute.AtCondition.toPop, ``ISA.X86.Execute.AtPop.toNip,
    ``ISA.X86.Execute.AtNip.remove, ``ISA.X86.Execute.AtCondition.remove,
    ``ISA.X86.Execute.Removed.empty, ``ISA.X86.Execute.zeroObserved,
    ``ISA.X86.Execute.requestFalse, ``ISA.X86.Execute.leaveFalse,
    ``ISA.X86.Execute.leaveLoop, ``ISA.X86.Execute.leaveWrapper,
    ``ISA.X86.Execute.Observed.box, ``ISA.X86.Execute.FalseCopy.finish,
    ``ISA.X86.Execute.executeZero, ``ISA.X86.Execute.returns_zero,
    ``ISA.X86.Execute.selectPositive, ``ISA.X86.Execute.leavePositive,
    ``ISA.X86.Execute.requestNumber, ``ISA.X86.Execute.Handler.number,
    ``ISA.X86.Execute.firstNumber,
    ``ISA.X86.Execute.encodeNumber, ``ISA.X86.Execute.numberSlice,
    ``ISA.X86.Execute.numberRoom, ``ISA.X86.Execute.pushNumber,
    ``ISA.X86.Execute.leavePushInt, ``ISA.X86.Execute.encodeFirst,
    ``ISA.X86.Execute.finishNumber, ``ISA.X86.Execute.returnNumber, ``ISA.X86.Execute.firstPushed,
    ``ISA.X86.Execute.Pushed.resume, ``ISA.X86.Execute.firstPositive,
    ``ISA.X86.Execute.AfterPositive.drop, ``ISA.X86.Execute.AfterPositive.dropped,
    ``ISA.X86.Execute.positiveCondition, ``ISA.X86.Execute.leavePopPositive,
    ``ISA.X86.Execute.Removed.positive, ``ISA.X86.Execute.positiveObserved,
    ``ISA.X86.Execute.scanPop, ``ISA.X86.Execute.leavePopBytes,
    ``ISA.X86.Execute.Removed.payload, ``ISA.X86.Execute.PushedSlice.drop,
    ``ISA.X86.Execute.FirstPush.observed, ``ISA.X86.Execute.FirstPush.finish,
    ``ISA.X86.Execute.returns_payloadAbsent, ``ISA.X86.Execute.returns_payloadUnexpected,
    ``ISA.X86.Execute.returns_pushSequenceAbsent, ``ISA.X86.Execute.returns_pushSequenceUnexpected,
    ``ISA.X86.Execute.PushCondition.toPop, ``ISA.X86.Execute.PushCondition.remove,
    ``ISA.X86.Execute.PushResult.observed, ``ISA.X86.Execute.PushResult.finish,
    ``ISA.X86.Execute.returns_dup, ``ISA.X86.EngineWitness.Dup.agrees,
    ``ISA.X86.EngineWitness.KeyHash.hash,
    ``ISA.X86.EngineWitness.KeyHash.request,
    ``ISA.X86.EngineWitness.KeyHash.mapped,
    ``ISA.X86.EngineWitness.KeyHash.sha256Reply,
    ``ISA.X86.EngineWitness.KeyHash.sha256,
    ``ISA.X86.EngineWitness.KeyHash.ripemd,
    ``ISA.X86.EngineWitness.KeyHash.ripemdWriteEntry,
    ``ISA.X86.EngineWitness.KeyHash.ripemdWriteReply,
    ``ISA.X86.EngineWitness.KeyHash.ripemdSumReply,
    ``ISA.X86.EngineWitness.KeyHash.hashReturned,
    ``ISA.X86.EngineWitness.KeyHash.hashPublished,
    ``ISA.X86.EngineWitness.KeyHash.hashStep,
    ``ISA.X86.EngineWitness.KeyHash.hashReady,
    ``ISA.X86.EngineWitness.KeyHash.keyHashPushed,
    ``ISA.X86.Execute.PushReady.enterEqualVerify,
    ``ISA.X86.Execute.memEqual,
    ``ISA.X86.EngineWitness.KeyHash.equalReady,
    ``ISA.X86.EngineWitness.KeyHash.equalDispatch,
    ``ISA.X86.EngineWitness.KeyHash.equalCompared,
    ``ISA.X86.EngineWitness.KeyHash.equalPlaced,
    ``ISA.X86.EngineWitness.KeyHash.equalTested,
    ``ISA.X86.EngineWitness.KeyHash.equalDecision,
    ``ISA.X86.EngineWitness.KeyHash.equalVerified,
    ``ISA.X86.EngineWitness.KeyHash.equalFinished,
    ``ISA.X86.EngineWitness.KeyHash.checkSigDispatch,
    ``ISA.X86.EngineWitness.KeyHash.checkSigLoaded,
    ``ISA.X86.EngineWitness.KeyHash.checkSigPopped,
    ``ISA.X86.EngineWitness.KeyHash.installedRequest,
    ``ISA.X86.EngineWitness.KeyHash.installedHash,
    ``ISA.X86.Execute.enterBase,
    ``ISA.X86.EngineWitness.KeyHash.installedEqual,
    ``ISA.X86.EngineWitness.KeyHash.baseVerifier,
    ``ISA.X86.EngineWitness.KeyHash.verifierTransaction_of_weight,
    ``ISA.X86.Execute.enterValueParser,
    ``ISA.X86.EngineWitness.KeyHash.verifierParser_of_weight,
    ``ISA.X86.EngineWitness.KeyHash.verifierEncoding_of_weight,
    ``ISA.X86.EngineWitness.KeyHash.verifierKey_of_weight,
    ``ISA.X86.EngineWitness.KeyHash.verifierParsed_of_weight,
    ``ISA.X86.EngineWitness.KeyHash.verifierReturned_of_weight,
    ``ISA.X86.EngineWitness.KeyHash.dispatch,
    ``ISA.X86.EngineWitness.KeyHash.selected,
    ``ISA.X86.Execute.returns_splitPush,
    ``ISA.X86.Execute.executePushSequenceFramed,
    ``ISA.X86.Execute.executeSwitchSequence,
    ``ISA.X86.Execute.executeSwitchDup,
    ``ISA.X86.Execute.executePairDup,
    ``ISA.X86.Execute.FirstPush.switch,
    ``ISA.X86.Execute.executePushVerdict, ``ISA.X86.Execute.returns_pushSequence,
    ``ISA.X86.Execute.PushStage.appendThrough, ``ISA.X86.Execute.PushStage.runUntil,
    ``ISA.X86.Execute.executePushLimit,
    ``ISA.X86.Execute.stackExcess, ``ISA.X86.Execute.leaveDepthError,
    ``ISA.X86.Execute.PushResult.boxDepth, ``ISA.X86.Execute.DepthCopy.finish,
    ``ISA.X86.Execute.executePushOverLimit, ``ISA.X86.Execute.returns_pushSequenceOverLimit,
    ``ISA.X86.Execute.returns_pushLimitAbsent, ``ISA.X86.Execute.returns_pushLimitUnexpected,
    ``ISA.X86.Execute.checkPopDepth, ``ISA.X86.Execute.nipEntryAt,
    ``ISA.X86.Execute.nipTopAt, ``ISA.X86.Execute.nipAt,
    ``ISA.X86.Execute.AtNip.removeAt, ``ISA.X86.Execute.RemovedAt.payload,
    ``ISA.X86.Execute.ObservedAt.box, ``ISA.X86.Execute.FalseCopyAt.finish,
    ``ISA.X86.Execute.ObservedAt.finish,
    ``ISA.X86.Execute.returns_payload,
    ``ISA.X86.Execute.leaveTrue, ``ISA.X86.Execute.Observed.finish,
    ``ISA.X86.Execute.executePositive, ``ISA.X86.Execute.returns_positive,
    ``ISA.X86.Execute.firstNumberHead, ``ISA.X86.Execute.NopTokenFor.run,
    ``ISA.X86.Execute.NopCheckedFor.advance, ``ISA.X86.Execute.NopCheckedFor.loop,
    ``ISA.X86.Execute.AfterPositive.nops, ``ISA.X86.Execute.executeNumberSuffix,
    ``ISA.X86.Execute.returns_numberSuffix,
    ``ISA.X86.Execute.returns_numberSuffixAbsent,
    ``ISA.X86.Execute.zeroOverPrefix, ``ISA.X86.Execute.numberOverPrefix,
    ``ISA.X86.Execute.NopTokenFor.over, ``ISA.X86.Execute.NopTokenFor.failCount,
    ``ISA.X86.Execute.returns_zeroOverLimit, ``ISA.X86.Execute.returns_numberOverLimit,
    ``ISA.X86.EngineWitness.agrees, ``ISA.X86.EngineWitness.positiveRun,
    ``ISA.X86.EngineWitness.ZeroNop.agrees, ``ISA.X86.EngineWitness.ZeroNop.readbacks,
    ``ISA.X86.EngineWitness.dropReadbacks,
    ``ISA.X86.EngineWitness.SequenceWit.agrees,
    ``ISA.X86.EngineWitness.SequenceWit.agreesLimit,
    ``ISA.X86.EngineWitness.Split.agrees,
    ``ISA.X86.EngineWitness.Sequence.agrees,
    ``ISA.X86.EngineWitness.Sequence.agreesLimit,
    ``ISA.X86.EngineWitness.Push.agrees, ``ISA.X86.EngineWitness.Push.accepted,
    ``ISA.X86.EngineWitness.Push.slots, ``ISA.X86.EngineWitness.Push.dropReadbacks,
    ``ISA.X86.Eval.jumpNumber, ``ISA.X86.Eval.callNumber, ``ISA.X86.Eval.callMove,
    ``ISA.X86.Number.start, ``ISA.X86.Number.request,
    ``ISA.X86.Number.payload, ``ISA.X86.Number.sign, ``ISA.X86.Number.install, ``ISA.X86.Number.encoded,
    ``ISA.X86.Number.cleanup, ``ISA.X86.Number.returns_small,
    ``ISA.X86.StackMove.start, ``ISA.X86.StackMove.request,
    ``ISA.X86.StackMove.insert,
    ``ISA.X86.StackMove.cleanup, ``ISA.X86.StackMove.returns_first,
    ``ISA.X86.Eval.Numeric.serialize,
    ``ISA.X86.Eval.Numeric.insert,
    ``ISA.X86.Eval.Numeric.cleanup, ``ISA.X86.Eval.Numeric.push,
    ``ISA.X86.Eval.limit, ``ISA.X86.Eval.advance, ``ISA.X86.Eval.succeed,
    ``ISA.X86.Eval.retire, ``ISA.X86.Eval.returns_last,
    ``ISA.X86.Eval.Numeric.returns_push,
    ``ISA.X86.Eval.afterRead, ``ISA.X86.Eval.Numeric.returns_afterRead,
    ``ISA.X86.GetOp.checkedEnter, ``ISA.X86.GetOp.readOne, ``ISA.X86.GetOp.bodyOne,
    ``ISA.X86.GetOp.leaveWithAccess, ``ISA.X86.GetOp.returns_one,
    ``ISA.X86.GetOp.rejectAtWithAccess, ``ISA.X86.GetOp.publishAtWithAccess,
    ``ISA.X86.GetOp.parsePayloadWithAccess, ``ISA.X86.GetOp.parsePrefixedWithAccess,
    ``ISA.X86.GetOp.parseWithAccess, ``ISA.X86.GetOp.bodyWithAccess,
    ``ISA.X86.GetOp.checked_getScriptOp,
    ``ISA.X86.GetOp.parseVectorWithAccess, ``ISA.X86.GetOp.capacityWithAccess,
    ``ISA.X86.GetOp.copyReuseWithAccess, ``ISA.X86.GetOp.reuseWithAccess,
    ``ISA.X86.GetOp.writeResultWithAccess, ``ISA.X86.GetOp.bodyWithAccessAndRoom,
    ``ISA.X86.GetOp.checked_withRoom,
    ``ISA.X86.SigOps.incrementWithAccess, ``ISA.X86.SigOps.firstWithAccess,
    ``ISA.X86.SigOps.nextWithAccess, ``ISA.X86.SigOps.callWithAccess,
    ``ISA.X86.SigOps.loopWithAccess, ``ISA.X86.SigOps.checked_word,
    ``ISA.X86.SigOps.checked_getSigOpCount,
    ``ISA.X86.GetOp.allocWithAccess, ``ISA.X86.GetOp.releaseWithAccess,
    ``ISA.X86.GetOp.copyGrowthWithAccess, ``ISA.X86.GetOp.afterAllocWithAccess,
    ``ISA.X86.GetOp.skipReleaseWithAccess, ``ISA.X86.GetOp.afterReleaseWithAccess,
    ``ISA.X86.GetOp.installWithAccess, ``ISA.X86.GetOp.checkedGrow,
    ``ISA.X86.GetOp.checkedReleaseOld, ``ISA.X86.GetOp.checkedGrowth,
    ``ISA.X86.GetOp.checkedExpand, ``ISA.X86.GetOp.checked_vector,
    ``ISA.X86.Eval.beginLoop, ``ISA.X86.Eval.callReader, ``ISA.X86.Eval.readOne,
    ``ISA.X86.Eval.versionSlots, ``ISA.X86.Eval.position,
    ``ISA.X86.Eval.testLoop, ``ISA.X86.Eval.startLoop, ``ISA.X86.Eval.firstIteration,
    ``ISA.X86.Eval.firstToken,
    ``ISA.X86.Eval.Numeric.returns_positive,
    ``ISA.X86.Eval.version, ``ISA.X86.Eval.setup, ``ISA.X86.Eval.skip,
    ``ISA.X86.Eval.cleanup, ``ISA.X86.Eval.returns_empty, ``ISA.X86.Verify.start,
    ``ISA.X86.Verify.firstSaved, ``ISA.X86.Verify.secondSaved,
    ``ISA.X86.Verify.evaluateSaved, ``ISA.X86.Verify.copySaved,
    ``ISA.X86.Verify.choose, ``ISA.X86.Verify.enter, ``ISA.X86.Verify.first, ``ISA.X86.Verify.second,
    ``ISA.X86.Verify.evaluate, ``ISA.X86.Verify.runSig, ``ISA.X86.Verify.runPk, ``ISA.X86.Verify.copy,
    ``ISA.X86.Verify.requestStackCopy, ``ISA.X86.Verify.requestCopyPayload,
    ``ISA.X86.Verify.copySingle, ``ISA.X86.Verify.installCopy,
    ``ISA.X86.Verify.reachCopyPayload, ``ISA.X86.Verify.finishCopyByte,
    ``ISA.X86.Verify.publishCopy, ``ISA.X86.Verify.saveByte,
    ``ISA.X86.Verify.secondWithHeaders, ``ISA.X86.Verify.reachUnlocking,
    ``ISA.X86.Verify.unlock_numeric, ``ISA.X86.Verify.saveNumber,
    ``ISA.X86.Verify.passSavedNumber, ``ISA.X86.Verify.reachSavedNumber,
    ``ISA.X86.Verify.evaluateEmpty, ``ISA.X86.Verify.evaluateSavedEmpty,
    ``ISA.X86.Verify.testSavedNumber, ``ISA.X86.Verify.runSavedEmpty,
    ``ISA.X86.Verify.chooseSavedNumber, ``ISA.X86.Verify.decideSavedNumber,
    ``ISA.X86.Verify.publishStack, ``ISA.X86.Verify.dropSavedPayload,
    ``ISA.X86.Verify.dropSavedHeader, ``ISA.X86.Verify.afterSavedHeader,
    ``ISA.X86.Verify.releaseSavedPayload, ``ISA.X86.Verify.releaseSaved,
    ``ISA.X86.Verify.publishSavedNumber, ``ISA.X86.Verify.returnSavedNumber,
    ``ISA.X86.Verify.returns_savedEmpty,
    ``ISA.X86.VerifySavedWitness.agrees, ``ISA.X86.VerifySavedWitness.savedRun,
    ``ISA.X86.Verify.scanItem, ``ISA.X86.Verify.topItem, ``ISA.X86.Verify.singleItem,
    ``ISA.X86.Verify.positiveItem, ``ISA.X86.Verify.testPositive, ``ISA.X86.Verify.runPositive,
    ``ISA.X86.Verify.shortP2SH, ``ISA.X86.Verify.shortWitness,
    ``ISA.X86.Verify.p2shMiss, ``ISA.X86.Verify.witnessMiss,
    ``ISA.X86.Verify.numberP2SH, ``ISA.X86.Verify.numberWitness,
    ``ISA.X86.Verify.clearProgram, ``ISA.X86.Verify.invokeWitness, ``ISA.X86.Verify.invokeP2SH,
    ``ISA.X86.Verify.selectP2SH, ``ISA.X86.Verify.noWitness, ``ISA.X86.Verify.missedWitness,
    ``ISA.X86.Verify.callP2SH, ``ISA.X86.Verify.callWitness,
    ``ISA.X86.Verify.plain, ``ISA.X86.Verify.inspectWitness, ``ISA.X86.Verify.afterP2SH,
    ``ISA.X86.Verify.chooseP2SH, ``ISA.X86.Verify.chooseShort,
    ``ISA.X86.Verify.publish,
    ``ISA.X86.Verify.destroyOne, ``ISA.X86.Verify.dropPayload, ``ISA.X86.Verify.dropHeader,
    ``ISA.X86.Verify.releasePayload, ``ISA.X86.Verify.finishOne,
    ``ISA.X86.Verify.destroyFirst,
    ``ISA.X86.Verify.dropPayloadAt,
    ``ISA.X86.Verify.dropArray,
    ``ISA.X86.Verify.destroySecond,
    ``ISA.X86.Verify.dropPair,
    ``ISA.X86.Verify.releaseBoth,
    ``ISA.X86.Verify.finishPair,
    ``ISA.X86.Verify.Pending.first, ``ISA.X86.Verify.Pending.advance,
    ``ISA.X86.Verify.Pending.release, ``ISA.X86.Verify.Pending.finish,
    ``ISA.X86.Verify.finishStackArray, ``ISA.X86.Verify.finishStack,
    ``ISA.X86.Verify.MainStack.test, ``ISA.X86.Verify.returnStackDecision,
    ``ISA.X86.Verify.finishStackChoice,
    ``ISA.X86.Verify.reachSequence, ``ISA.X86.Verify.testSequence,
    ``ISA.X86.Verify.Suffix.finishSequence, ``ISA.X86.Verify.returns_sequence,
    ``ISA.X86.Verify.routeFailure, ``ISA.X86.Verify.Suffix.finishExcess,
    ``ISA.X86.Verify.returns_sequenceOverLimit,
    ``ISA.X86.Verify.returnPairDecision,
    ``ISA.X86.Verify.returnPairPublished,
    ``ISA.X86.Verify.returnDecision,
    ``ISA.X86.Verify.finishShort,
    ``ISA.X86.Verify.Continuation.finish,
    ``ISA.X86.Verify.fromPositivePk,
    ``ISA.X86.Verify.unlock, ``ISA.X86.Verify.reachPk,
    ``ISA.X86.Verify.returns_positive,
    ``ISA.X86.VerifyWitness.agrees, ``ISA.X86.VerifyWitness.positiveRun,
    ``ISA.X86.VerifyPairExample.agrees, ``ISA.X86.VerifyPairExample.accepted,
    ``ISA.X86.Verify.returns_splitPush,
    ``ISA.X86.Verify.SequencePool.Split.agrees,
    ``ISA.X86.Verify.SplitReady.duplicate, ``ISA.X86.Verify.returns_dup,
    ``ISA.X86.Verify.SequencePool.Dup.agrees,
    ``ISA.X86.Verify.reachUnlockSequence, ``ISA.X86.Verify.LockStack.dup,
    ``ISA.X86.Verify.reachDupPrefix, ``ISA.X86.Verify.reachKeyHashDup,
    ``ISA.X86.Verify.SequencePool.KeyHash.reach,
    ``ISA.X86.Verify.SequencePool.KeyHash.duplicate,
    ``ISA.X86.Verify.SequencePool.KeyHash.enterHash,
    ``ISA.X86.Verify.SequencePool.KeyHash.acquire,
    ``ISA.X86.Verify.SequencePool.KeyHash.beginSha,
    ``ISA.X86.Verify.SequencePool.KeyHash.callSha,
    ``ISA.X86.Verify.SequencePool.KeyHash.writeSha,
    ``ISA.X86.Verify.SequencePool.KeyHash.callRipemd,
    ``ISA.X86.Verify.SequencePool.KeyHash.hashReturned,
    ``ISA.X86.Verify.SequencePool.KeyHash.afterDrop,
    ``ISA.X86.Verify.SequencePool.KeyHash.copyResult,
    ``ISA.X86.Verify.SequencePool.KeyHash.stackHash,
    ``ISA.X86.Verify.SequencePool.KeyHash.readCommitment,
    ``ISA.X86.Verify.SequencePool.KeyHash.pushCommitment,
    ``ISA.X86.Verify.SequencePool.KeyHash.reachEqualVerify,
    ``ISA.X86.Verify.SequencePool.KeyHash.reachCompare,
    ``ISA.X86.Verify.SequencePool.KeyHash.compareCommitment,
    ``ISA.X86.Verify.SequencePool.KeyHash.afterOperands,
    ``ISA.X86.Verify.SequencePool.KeyHash.selectBoolean,
    ``ISA.X86.Verify.SequencePool.KeyHash.selectWithCaller,
    ``ISA.X86.Verify.SequencePool.KeyHash.prepareBoolean,
    ``ISA.X86.Verify.SequencePool.KeyHash.placeBoolean,
    ``ISA.X86.Verify.SequencePool.KeyHash.failComparison,
    ``ISA.X86.Verify.SequencePool.KeyHash.reject,
    ``ISA.X86.Verify.SequencePool.KeyHash.passComparison,
    ``ISA.X86.Verify.SequencePool.KeyHash.reachCheckSig,
    ``ISA.X86.Verify.SequencePool.KeyHash.reachSigCall,
    ``ISA.X86.Verify.SequencePool.KeyHash.existsBoundSigCall,
    ``ISA.X86.Verify.SplitReady.push,
    ``ISA.X86.Verify.reachSplitPush,
    ``ISA.X86.VerifySequenceExample.agrees,
    ``ISA.X86.VerifySequenceExample.accepted,
    ``ISA.X86.VerifySequenceExample.readbacks,
    ``ISA.X86.VerifyPairExample.readbacks,
    ``ISA.X86.StackCopy.start, ``ISA.X86.StackCopy.request,
    ``ISA.X86.StackCopy.insert,
    ``ISA.X86.StackCopy.cleanup, ``ISA.X86.StackCopy.returns_first,
    ``ISA.X86.StackCopy.requestHeader, ``ISA.X86.StackCopy.allocateHeader,
    ``ISA.X86.StackCopy.requestData, ``ISA.X86.StackCopy.allocate,
    ``ISA.X86.StackCopy.prepareData, ``ISA.X86.StackCopy.inlineByte,
    ``ISA.X86.StackCopy.callCopy, ``ISA.X86.StackCopy.resumeCopy,
    ``ISA.X86.StackCopy.bulkCopy, ``ISA.X86.StackCopy.copyPayload,
    ``ISA.X86.StackCopy.publish, ``ISA.X86.StackCopy.returns_copied,
    ``ISA.X86.StackCopy.returns_payload,
    ``ISA.X86.StackCopy.beginMove,
    ``ISA.X86.StackCopy.moveOne,
    ``ISA.X86.StackCopy.relocate,
    ``ISA.X86.StackCopy.relocateGrowth,
    ``ISA.X86.StackCopy.fromRequest,
    ``ISA.X86.StackCopy.releaseOld,
    ``ISA.X86.StackCopy.installMoved,
    ``ISA.X86.StackCopy.resumeDelete,
    ``ISA.X86.StackCopy.returns_moved,
    ``ISA.X86.StackCopy.toRelease,
    ``ISA.X86.StackCopy.returns_relocated,
    ``ISA.X86.StackCopy.returns_growth,
    ``ISA.X86.StackCopy.requestDataAt,
    ``ISA.X86.StackCopy.prepareDataAt,
    ``ISA.X86.StackCopy.inlineByteAt,
    ``ISA.X86.StackCopy.callCopyAt,
    ``ISA.X86.StackCopy.resumeCopyAt,
    ``ISA.X86.StackCopy.bulkCopyAt,
    ``ISA.X86.StackCopy.allocateGrowth,
    ``ISA.X86.StackCopy.copyGrowth,
    ``ISA.X86.Memmove.arrives, ``ISA.X86.Memmove.invoke,
    ``ISA.X86.Eval.Copy.callCopy, ``ISA.X86.Eval.Copy.copied,
    ``ISA.X86.Eval.Copy.copyLimit, ``ISA.X86.Eval.returns_balanced,
    ``ISA.X86.Eval.Copy.insert,
    ``ISA.X86.Eval.Copy.dispatch, ``ISA.X86.Eval.Copy.finish,
    ``ISA.X86.Eval.Copy.returns_zero,
    ``ISA.X86.Eval.Payload.read, ``ISA.X86.Eval.Payload.first,
    ``ISA.X86.Eval.Payload.call, ``ISA.X86.Eval.Payload.ready,
    ``ISA.X86.Eval.firstIterationCount, ``ISA.X86.Eval.firstIterationCounters,
    ``ISA.X86.Eval.Payload.firstWithCounters, ``ISA.X86.Eval.Payload.readyWithCounters,
    ``ISA.X86.Eval.Reader.enterWith, ``ISA.X86.Eval.Copy.copiedAt,
    ``ISA.X86.Eval.Copy.copiedToLoop, ``ISA.X86.Eval.Payload.following,
    ``ISA.X86.Eval.Payload.Following.invoke, ``ISA.X86.Eval.Payload.secondReader,
    ``ISA.X86.Eval.Payload.SecondCall.read, ``ISA.X86.Eval.Payload.Following.readSecond,
    ``ISA.X86.Eval.Payload.second,
    ``ISA.X86.StackCopy.startFull, ``ISA.X86.StackCopy.requestFull,
    ``ISA.X86.Eval.Payload.requestGrowth, ``ISA.X86.Eval.Payload.AtAppend.request,
    ``ISA.X86.Eval.Copy.callCopyFull, ``ISA.X86.Eval.Payload.dispatch,
    ``ISA.X86.Eval.Payload.ReadBack.appendCall,
    ``ISA.X86.Eval.Payload.AtAppend.grow,
    ``ISA.X86.Eval.Payload.secondGrowth,
    ``ISA.X86.Eval.Payload.AtAppend.retire,
    ``ISA.X86.Eval.Payload.secondReturned,
    ``ISA.X86.Eval.Payload.Installed.finish, ``ISA.X86.Eval.Payload.returns_pair,
    ``ISA.X86.Eval.Payload.spareRequest,
    ``ISA.X86.Eval.Payload.sparePrepare,
    ``ISA.X86.Eval.Payload.spareInline,
    ``ISA.X86.Eval.Payload.spareCall,
    ``ISA.X86.Eval.Payload.spareResume,
    ``ISA.X86.Eval.Payload.sparePublish,
    ``ISA.X86.Eval.Payload.spareBulk,
    ``ISA.X86.Eval.Payload.spareAcquire,
    ``ISA.X86.Eval.Payload.spareMove,
    ``ISA.X86.Eval.Payload.spareFill,
    ``ISA.X86.Eval.Payload.sparePlace,
    ``ISA.X86.Eval.Payload.SpareInputs.dispatch,
    ``ISA.X86.Eval.Payload.sparePush,
    ``ISA.X86.Eval.Payload.SpareReady.check,
    ``ISA.X86.Eval.Payload.spareLimit,
    ``ISA.X86.Eval.Payload.Sequence.Point.advance,
    ``ISA.X86.Eval.Payload.Sequence.firstPoint,
    ``ISA.X86.Eval.Payload.Sequence.begin, ``ISA.X86.Eval.Payload.Sequence.Point.invoke,
    ``ISA.X86.Eval.Payload.Sequence.readToken, ``ISA.X86.Eval.Payload.Sequence.Current.load,
    ``ISA.X86.Eval.Payload.Sequence.place, ``ISA.X86.Eval.Payload.Sequence.Point.check,
    ``ISA.X86.Eval.Payload.Sequence.linkedResponse,
    ``ISA.X86.Eval.Payload.Sequence.Current.step,
    ``ISA.X86.Eval.Payload.Sequence.finish, ``ISA.X86.Eval.Payload.Sequence.runPrefix,
    ``ISA.X86.Eval.Payload.returns_sequence,
    ``ISA.X86.Eval.Payload.SpareReady.excess,
    ``ISA.X86.Eval.Payload.Excess.mark,
    ``ISA.X86.Eval.Payload.Excess.release,
    ``ISA.X86.Eval.Payload.Excess.finish,
    ``ISA.X86.Eval.Payload.Excess.insert,
    ``ISA.X86.Eval.Payload.firstExcess,
    ``ISA.X86.Eval.Payload.returns_sequenceOverLimit,
    ``ISA.X86.Eval.Payload.FullInputs.call, ``ISA.X86.Eval.Payload.FullInputs.insert,
    ``ISA.X86.Eval.Payload.FullInputs.resume, ``ISA.X86.Eval.Payload.fullPush,
    ``ISA.X86.Eval.Payload.fullLimit,
    ``ISA.X86.Eval.Payload.secondInsertion,
    ``ISA.X86.Eval.Payload.callDelete, ``ISA.X86.Eval.Payload.release,
    ``ISA.X86.Eval.Payload.finish, ``ISA.X86.Eval.Payload.resume,
    ``ISA.X86.Eval.Copy.copiedDepth, ``ISA.X86.Eval.Copy.copyLimitBounded,
    ``ISA.X86.Eval.Copy.passBounded, ``ISA.X86.Eval.Payload.finishBounded,
    ``ISA.X86.Eval.Payload.finishAfterLimit,
    ``ISA.X86.Eval.Payload.insert, ``ISA.X86.Eval.Payload.returns_single,
    ``ISA.X86.Verify.testZero, ``ISA.X86.Verify.routeFalse, ``ISA.X86.Verify.finishZero,
    ``ISA.X86.Verify.Zero.evaluate, ``ISA.X86.Verify.returns_zero,
    ``ISA.X86.Verify.Pushed.test, ``ISA.X86.Verify.Suffix.pushChecks,
    ``ISA.X86.Verify.PairPushed.test, ``ISA.X86.Verify.startPair, ``ISA.X86.Verify.pairTest,
    ``ISA.X86.Verify.finishFalsePush, ``ISA.X86.Verify.Suffix.finishPush,
    ``ISA.X86.Verify.returns_payload,
    ``ISA.X86.Verify.Suffix.pushChecksFrom,
    ``ISA.X86.Verify.finishFalsePair,
    ``ISA.X86.Verify.finishTruePair,
    ``ISA.X86.Verify.Suffix.pairChecks,
    ``ISA.X86.Verify.Suffix.finishPair,
    ``ISA.X86.Verify.returns_pair,
    ``ISA.X86.Eval.chargeCounted, ``ISA.X86.Eval.countActive, ``ISA.X86.Eval.jumpIndexed,
    ``ISA.X86.Eval.Dup.route, ``ISA.X86.Eval.Dup.request,
    ``ISA.X86.Eval.Dup.enterPrefix,
    ``ISA.X86.Eval.Dup.enter, ``ISA.X86.Eval.Dup.prepare,
    ``ISA.X86.Eval.Dup.inlineCopy, ``ISA.X86.Eval.Dup.call, ``ISA.X86.Eval.Dup.reload,
    ``ISA.X86.Eval.Dup.growCall, ``ISA.X86.Eval.Dup.release, ``ISA.X86.Eval.Dup.resume,
    ``ISA.X86.Eval.Dup.acquire, ``ISA.X86.Eval.Dup.temporary, ``ISA.X86.Eval.Dup.bulk,
    ``ISA.X86.Eval.Dup.move, ``ISA.X86.Eval.Dup.fill, ``ISA.X86.Eval.Dup.invoke,
    ``ISA.X86.Eval.Dup.grow, ``ISA.X86.Eval.Dup.retire, ``ISA.X86.Eval.Dup.depth,
    ``ISA.X86.Eval.Dup.handlerToDepth,
    ``ISA.X86.Verify.DupPrefix.copyKey,
    ``ISA.X86.Eval.Dup.returns_dup,
    ``ISA.X86.Eval.countNop, ``ISA.X86.Eval.jumpNop, ``ISA.X86.Eval.dispatchNop,
    ``ISA.X86.Eval.Copy.NopSite.readNop, ``ISA.X86.Eval.Copy.NopSite.next,
    ``ISA.X86.Eval.Copy.NopSite.loop, ``ISA.X86.Eval.Copy.returns_zeroNops,
    ``ISA.X86.Verify.Zero.evaluateNops, ``ISA.X86.Verify.returns_zeroNops,
    ``ISA.X86.Eval.Numeric.startNumber, ``ISA.X86.Eval.Copy.ItemSite.loop,
    ``ISA.X86.Eval.Numeric.returns_numberSuffix, ``ISA.X86.Verify.chooseMiss,
    ``ISA.X86.Verify.Suffix.finishNumber, ``ISA.X86.Verify.returns_numberSuffix,
    ``ISA.X86.Eval.Copy.returns_zeroOverLimit, ``ISA.X86.Eval.Numeric.returns_numberOverLimit,
    ``ISA.X86.Eval.Copy.itemLoop, ``ISA.X86.Eval.Copy.ItemSite.returns_run,
    ``ISA.X86.Eval.Copy.returns_zeroRun, ``ISA.X86.Eval.Numeric.returns_numberRun,
    ``ISA.X86.Verify.routeCount, ``ISA.X86.Verify.finishCount,
    ``ISA.X86.Verify.returns_zeroOverLimit, ``ISA.X86.Verify.returns_numberOverLimit,
    ``ISA.X86.Verify.retire,
    ``ISA.X86.Verify.both, ``ISA.X86.Verify.test, ``ISA.X86.Verify.setError,
    ``ISA.X86.Verify.reject, ``ISA.X86.Verify.cleanup, ``ISA.X86.Verify.finish,
    ``ISA.X86.Verify.rejects_empty, ``ISA.X86.Verify.returns_empty]
  let agreement := ``ISA.Spend.agree_empty
  let zeroAgreement := ``ISA.Spend.agree_zero
  let positiveAgreement := ``ISA.Spend.agree_positive
  let agreements := [agreement, zeroAgreement, ``ISA.Spend.agree_zeroNops,
    ``ISA.Spend.agree_numberSuffix,
    ``ISA.Spend.agree_payload,
    ``ISA.Spend.agree_pair,
    ``ISA.Spend.agree_pushSequence,
    ``ISA.Spend.agree_pushSequenceOverLimit,
    ``ISA.Spend.agree_btcdPushSequence,
    ``ISA.Spend.agree_btcdPushLimit,
    ``ISA.Spend.SplitFixture.agree_four, ``ISA.Spend.SplitFixture.agree_four_of_weight,
    ``ISA.Spend.SplitBoundary.accepted, ``ISA.Spend.SplitBoundary.negativeZero,
    ``ISA.Spend.DupFixture.agree_four, ``ISA.Spend.DupFixture.agree_four_of_weight,
    ``ISA.Spend.DupBoundary.accepted, ``ISA.Spend.DupBoundary.negativeZero,
    ``ISA.Spend.KeyHashFixture.xReject_of_weight,
    ``ISA.Spend.KeyHashFixture.hashStacks_four, ``ISA.Spend.KeyHashFixture.hashStacks_four_of_weight,
    ``ISA.Spend.KeyHashFixture.comparisons_four,
    ``ISA.Spend.KeyHashFixture.comparisons_four_of_weight,
    ``ISA.Spend.KeyHashBoundary.matching_comparisons,
    ``ISA.Spend.KeyHashBoundary.mismatching_comparisons,
    ``ISA.Spend.KeyHashBoundary.maximum_comparisons,
    ``ISA.Spend.KeyHashFixture.reject_four,
    ``ISA.Spend.KeyHashFixture.reject_four_of_weight,
    ``ISA.Spend.KeyHashBoundary.mixed_rejections,
    ``ISA.Spend.KeyHashBoundary.maximum_rejections,
    ``ISA.Spend.KeyHashFixture.signatures_four,
    ``ISA.Spend.KeyHashFixture.signatures_four_of_weight,
    ``ISA.Spend.KeyHashFixture.signatures_four_invalid,
    ``ISA.Spend.KeyHashFixture.signatures_four_signed,
    ``ISA.Spend.KeyHashBoundary.mixed_signatures,
    ``ISA.Spend.KeyHashBoundary.maximum_signatures,
    ``ISA.Spend.KeyHashBoundary.matching_stacks, ``ISA.Spend.KeyHashBoundary.mismatching_stacks,
    ``ISA.Spend.KeyHashFixture.hashPairs_four, ``ISA.Spend.KeyHashFixture.hashPairs_four_of_weight,
    ``ISA.Spend.KeyHashBoundary.matching_pairs, ``ISA.Spend.KeyHashBoundary.maximum_pairs,
    ``ISA.Spend.KeyHashFixture.hashCalls_four, ``ISA.Spend.KeyHashFixture.hashCalls_four_of_weight,
    ``ISA.Spend.KeyHashBoundary.mixed_calls, ``ISA.Spend.KeyHashBoundary.maximum_calls,
    ``ISA.Spend.KeyHashFixture.handlers_four, ``ISA.Spend.KeyHashFixture.handlers_four_of_weight,
    ``ISA.Spend.KeyHashBoundary.mixed_handlers, ``ISA.Spend.KeyHashBoundary.maximum_handlers,
    ``ISA.Spend.KeyHashFixture.reach_four, ``ISA.Spend.KeyHashFixture.reach_four_of_weight,
    ``ISA.Spend.KeyHashBoundary.mixed, ``ISA.Spend.KeyHashBoundary.maximum,
    ``ISA.Spend.DupFixture.agree, ``ISA.Spend.DupFixture.agree_of_weight,
    ``ISA.Spend.SplitFixture.agree, ``ISA.Spend.SplitFixture.agree_of_weight,
    ``ISA.Spend.SequenceFixture.agree,
    ``ISA.Spend.SequenceBoundary.capacity,
    ``ISA.Spend.SequenceBoundary.excess,
    ``ISA.Spend.SequenceBoundary.negativeZero,
    ``ISA.Spend.SequenceWitnessFields.agree_four,
    ``ISA.Spend.SequenceWitnessFields.agree_four_of_weight,
    ``ISA.Spend.SequenceFixture.agree_four,
    ``ISA.Spend.SequenceFixture.agree_four_of_weight,
    ``ISA.Spend.SequenceFixture.agree_of_weight,
    ``ISA.Spend.PushExample.agree,
    ``ISA.Spend.PushExample.agree_four_sequence,
    ``ISA.Spend.PushExample.agree_four,
    ``ISA.Spend.agree_zeroOverLimit, ``ISA.Spend.agree_numberOverLimit,
    ``ISA.Spend.agree_numberSuffixUnexpected,
    ``ISA.Spend.agree_numberSuffixAbsent,
    positiveAgreement, ``ISA.Spend.PositiveExample.agree]
  let spend := constructors ++ checkedRet ++ interpreter ++ xInterpreter ++ agreements
  let mut graph : Graph := {}
  for n in rv ++ compact ++ x86 ++ rvCalls ++ x86Calls ++ spend do
    let (used, next) := ((visit env n).run ({}, graph)).2
    graph := next
    for (proof, rule) in original do
      if used.contains proof || used.contains rule then
        throwError "{n} depends on a manual proof or step rule"
    let rule :=
      if checkedRet.contains n then ``ISA.RV64.returnsC_block
      else if n == ``ISA.RV64.Execute.DropRequest.finish then ``ISA.RV64.returns_block
      else if n == ``ISA.RV64.Execute.leaveNip then ``ISA.RV64.returns_block
      else if n == ``ISA.RV64.Execute.leavePopEmpty then ``ISA.RV64.returns_block
      else if n == ``ISA.RV64.Execute.leaveFalse || n == ``ISA.RV64.Execute.leaveLoop ||
          n == ``ISA.RV64.Execute.leaveWrapper then ``ISA.RV64.returns_block
      else if n == ``ISA.RV64.Execute.FalseCopy.finish then ``ISA.RV64.returns_block
      else if n == ``ISA.RV64.Execute.leaveDepthError ||
          n == ``ISA.RV64.Execute.DepthCopy.finish then ``ISA.RV64.returns_block
      else if n == ``ISA.RV64.Execute.OverCopy.finish then ``ISA.RV64.returns_block
      else if n == ``ISA.RV64.Execute.leavePositive then ``ISA.RV64.returns_block
      else if n == ``ISA.RV64.Execute.leavePushInt then ``ISA.RV64.returns_block
      else if n == ``ISA.RV64.Execute.Pushed.resume then ``ISA.RV64.returns_block
      else if n == ``ISA.RV64.Execute.castScan || n == ``ISA.RV64.Execute.leavePopPayload then
        ``ISA.RV64.returns_block
      else if n == ``ISA.RV64.Execute.leavePopPositive || n == ``ISA.RV64.Execute.leaveTrue
         then ``ISA.RV64.returns_block
      else if n == ``ISA.RV64.Execute.PoppedTrue.finish then ``ISA.RV64.returns_block
      else if n == ``ISA.RV64.Execute.leaveMore then ``ISA.RV64.returns_block
      else if n == ``ISA.RV64.Execute.leaveStep then ``ISA.RV64.returns_block
      else if n == ``ISA.RV64.Execute.leaveDrop then ``ISA.RV64.returns_block
      else if n == ``ISA.RV64.Execute.ZeroDispatched.resume then ``ISA.RV64.returns_block
      else if n == ``ISA.RV64.Execute.leaveZero || n == ``ISA.RV64.Execute.leaveOpcode then
        ``ISA.RV64.returns_block
      else if n == ``ISA.RV64.NewEngine.rejectParse then ``ISA.RV64.returns_block
      else if n == ``ISA.RV64.Parse.returnError then ``ISA.RV64.returns_block
      else if n == ``ISA.RV64.PushOnly.returnError then ``ISA.RV64.returns_block
      else if n == ``ISA.RV64.PushOnly.returnTrue || n == ``ISA.RV64.PushOnly.testOpcode then
        ``ISA.RV64.returns_block
      else if n == ``ISA.RV64.Scan.returnFalse || n == ``ISA.RV64.Scan.testSuccess then
        ``ISA.RV64.returns_block
      else if n == ``ISA.RV64.Parse.finish then ``ISA.RV64.returns_block
      else if n == ``ISA.RV64.NewEngine.leavePushError then ``ISA.RV64.returns_block
      else if n == ``ISA.RV64.NewEngine.ReadyWith.finish then ``ISA.RV64.returns_block
      else if n == ``ISA.RV64.NewEngine.leaveSuccess || n == ``ISA.RV64.NewEngine.Ready.finish then
        ``ISA.RV64.returns_block
      else if n == ``ISA.RV64.Next.checked_finishOne then ``ISA.RV64.returns_block
      else if n == ``ISA.X86.Execute.ObservedAt.finish ||
          n == ``ISA.X86.Execute.FalseCopyAt.finish then ``ISA.X86.returns_block
      else if n == ``ISA.X86.Execute.leaveTrue || n == ``ISA.X86.Execute.Observed.finish then
        ``ISA.X86.returns_block
      else if n == ``ISA.X86.Execute.Pushed.resume || n == ``ISA.X86.Execute.leavePopPositive ||
          n == ``ISA.X86.Execute.Removed.positive then ``ISA.X86.returns_block
      else if n == ``ISA.X86.Execute.leavePushInt then ``ISA.X86.returns_block
      else if n == ``ISA.X86.Execute.leavePositive then ``ISA.X86.returns_block
      else if n == ``ISA.X86.Execute.leaveFalse || n == ``ISA.X86.Execute.leaveLoop ||
          n == ``ISA.X86.Execute.leaveWrapper || n == ``ISA.X86.Execute.FalseCopy.finish then
        ``ISA.X86.returns_block
      else if n == ``ISA.X86.Execute.leaveNip || n == ``ISA.X86.Execute.leavePopEmpty ||
          n == ``ISA.X86.Execute.Removed.empty then ``ISA.X86.returns_block
      else if n == ``ISA.X86.Execute.Handler.nop then ``ISA.X86.returns_block
      else if n == ``ISA.X86.Execute.leaveDepthError ||
          n == ``ISA.X86.Execute.DepthCopy.finish then ``ISA.X86.returns_block
      else if n == ``ISA.X86.Execute.leaveMore then ``ISA.X86.returns_block
      else if n == ``ISA.X86.Execute.leaveStep then ``ISA.X86.returns_block
      else if n == ``ISA.X86.Execute.leaveDrop || n == ``ISA.X86.Execute.DropRequest.finish then
        ``ISA.X86.returns_block
      else if n == ``ISA.X86.Execute.leaveZero || n == ``ISA.X86.Execute.leaveOpcode then
        ``ISA.X86.returns_block
      else if n == ``ISA.X86.NewEngine.leavePushError then ``ISA.X86.returns_block
      else if n == ``ISA.X86.NewEngine.ReadyWith.finish then ``ISA.X86.returns_block
      else if n == ``ISA.X86.NewEngine.leaveSuccess || n == ``ISA.X86.NewEngine.Ready.finish then
        ``ISA.X86.returns_block
      else if n == ``ISA.X86.PushOnly.returnError then ``ISA.X86.returns_block
      else if n == ``ISA.X86.PushOnly.returnTrue then
        ``ISA.X86.returns_block
      else if n == ``ISA.X86.Scan.returnFalse || n == ``ISA.X86.Scan.testSuccess then
        ``ISA.X86.returns_block
      else if n == ``ISA.X86.NewEngine.rejectParse || n == ``ISA.X86.Parse.returnError then
        ``ISA.X86.returns_block
      else if n == ``ISA.X86.Next.checked_finishOne then ``ISA.X86.returns_block
      else if n == ``ISA.X86.Parse.finish || n == ``ISA.X86.Eval.cleanup ||
          n == ``ISA.X86.Eval.retire ||
          n == ``ISA.X86.Verify.retire || n == ``ISA.X86.Verify.cleanup ||
          n == ``ISA.X86.StackCopy.cleanup ||
          n == ``ISA.X86.GetOp.leaveWithAccess ||
          n == ``ISA.X86.Number.cleanup || n == ``ISA.X86.StackMove.cleanup then
        ``ISA.X86.returns_block
      else if xInterpreter.contains n || agreements.contains n then
        ``ISA.X86.checked_arrives_block
      else if interpreter.contains n then ``ISA.RV64.checked_arrives_block
      else if rv.contains n then ``ISA.RV64.finishes_block
      else if compact.contains n then ``ISA.RV64.finishesC_block
      else if x86.contains n then ``ISA.X86.finishes_block
      else if rvCalls.contains n then ``ISA.RV64.arrives_block
      else if n == ``ISA.RV64.NewEngine.returns_empty then ``ISA.RV64.checked_arrives_block
      else if n == ``ISA.X86.NewEngine.returns_empty then ``ISA.X86.checked_arrives_block
      else ``ISA.X86.arrives_block
    unless used.contains rule do
      throwError "{n} does not use the checked block rule"
    if n == ``ISA.RV64.GetOp.checkedCopyGrowth || n == ``ISA.RV64.GetOp.checkedCopyReuse then
      let loop := if n == ``ISA.RV64.GetOp.checkedCopyGrowth then
          ``ISA.RV64.GetOp.copyGrowthWithAccess
        else ``ISA.RV64.GetOp.copyReuseWithAccess
      for part in [loop, ``ISA.RV64.arrivesWith_block, ``ISA.RV64.checked_of_decodeAt,
          ``ISA.Core.Copy.run, ``ISA.Core.Copy.Prefix.advance] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.Spend.PositiveExample.agree then
      for part in [``ISA.Spend.agree_positive, ``ISA.Spend.PositiveExample.ordered,
          ``ISA.Spend.PositiveExample.selected, ``ISA.Spend.PositiveExample.spent,
          ``ISA.Spend.PositiveExample.sig, ``ISA.Spend.PositiveExample.pk,
          ``ISA.Spend.PositiveExample.allowed, ``ISA.RV64.EngineWitness.positiveEntry,
          ``ISA.X86.EngineWitness.positiveEntry, ``ISA.RV64.VerifyWitness.positiveEntry,
          ``ISA.X86.VerifyWitness.positiveEntry, ``ISA.RV64.Execute.returns_positive,
          ``ISA.X86.Execute.returns_positive, ``ISA.RV64.Verify.returns_positive,
          ``ISA.X86.Verify.returns_positive, ``ISA.Spend.scriptCheck_positive,
          ``ISA.RV64.checked_of_decodeAt, ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == positiveAgreement then
      for part in [``ISA.RV64.Execute.returns_positive, ``ISA.X86.Execute.returns_positive,
          ``ISA.RV64.Verify.returns_positive, ``ISA.X86.Verify.returns_positive,
          ``ISA.Spend.scriptCheck_positive] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.Spend.agree_zeroOverLimit then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.Spend.scriptCheck_zeroOverLimit,
          ``ISA.RV64.Execute.returns_zeroOverLimit, ``ISA.X86.Execute.returns_zeroOverLimit,
          ``ISA.RV64.Verify.returns_zeroOverLimit, ``ISA.X86.Verify.returns_zeroOverLimit] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``ISA.RV64.Execute.countOverLimit, ``ISA.X86.Execute.requestCountError,
          ``ISA.RV64.Eval.Copy.returns_zeroOverLimit, ``ISA.X86.Eval.Copy.returns_zeroOverLimit,
          ``ISA.X86.Execute.zeroOverPrefix, ``ISA.RV64.Execute.executeZeroOverLimit,
          ``ISA.X86.Verify.finishCount, ``ISA.X86.checked_of_decodeAt,
          ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} missing transitive edge to {part}"
    if n == ``ISA.Spend.agree_numberOverLimit then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.Spend.scriptCheck_numberOverLimit,
          ``ISA.RV64.Execute.returns_numberOverLimit, ``ISA.X86.Execute.returns_numberOverLimit,
          ``ISA.RV64.Verify.returns_numberOverLimit, ``ISA.X86.Verify.returns_numberOverLimit] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``ISA.RV64.Execute.countOverLimit, ``ISA.X86.Execute.requestCountError,
          ``ISA.RV64.Eval.Numeric.returns_numberOverLimit,
          ``ISA.X86.Eval.Numeric.returns_numberOverLimit,
          ``ISA.X86.Execute.numberOverPrefix, ``ISA.RV64.Execute.executeNumberOverLimit,
          ``ISA.X86.Verify.finishCount, ``ISA.X86.checked_of_decodeAt,
          ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} missing transitive edge to {part}"
    if n == ``ISA.RV64.EngineWitness.SequenceWit.agrees ||
        n == ``ISA.RV64.EngineWitness.SequenceWit.agreesLimit then
      for part in [``ISA.RV64.EngineWitness.SequenceWit.machineAbsent,
          ``ISA.RV64.EngineWitness.SequenceWit.machineUnexpected,
          ``ISA.RV64.EngineWitness.SequenceWit.box, ``ISA.RV64.EngineWitness.SequenceWit.observed,
          ``ISA.RV64.NewEngine.returns_witnessAbsent, ``ISA.RV64.NewEngine.returns_unexpected,
          ``ISA.RV64.BuildWitness.returns_absent, ``ISA.RV64.BuildWitness.reject,
          ``ISA.Spend.SequenceWitnessFields.observed, ``ISA.Spend.SequenceWitnessFields.script] do
        unless used.contains part do throwError "{n} omits {part}"
      for part in [``ISA.RV64.Execute.returns_pushSequence,
          ``ISA.RV64.Execute.returns_pushSequenceOverLimit] do
        if used.contains part then throwError "{n} unexpectedly uses {part}"
    if n == ``ISA.RV64.EngineWitness.SequenceWit.agrees then
      for part in [``ISA.RV64.Execute.returns_pushSequenceAbsent,
          ``ISA.RV64.Execute.returns_pushSequenceUnexpected] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.RV64.EngineWitness.SequenceWit.agreesLimit then
      for part in [``ISA.RV64.Execute.returns_pushLimitAbsent,
          ``ISA.RV64.Execute.returns_pushLimitUnexpected] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.RV64.Execute.memEqual then
      for (caller, parts) in [
          (n, [``ISA.RV64.Execute.equalLoop]),
          (``ISA.RV64.Execute.equalLoop,
            [``ISA.RV64.Execute.equalFour, ``ISA.RV64.Execute.equalAdvance])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.SpendImages.btcdRV64MemEqual, ``ISA.RV64.returns_block,
          ``ISA.RV64.checked_arrives_block] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.Spend.KeyHashFixture.rvReject_of_weight then
      for (caller, parts) in [
          (n, [``ISA.Spend.KeyHashFixture.rvReject, ``ISA.Spend.SequenceFixture.count_of_weight]),
          (``ISA.Spend.KeyHashFixture.rvReject,
            [``ISA.Spend.scriptCheck_keyHashReject, ``ISA.Spend.KeyHashFixture.rvRejects]),
          (``ISA.Spend.scriptCheck_keyHashReject,
            [``BtcLean.Script.scriptCheck_eq, ``ISA.Spend.verifyScript_keyHashReject]),
          (``ISA.Spend.verifyScript_keyHashReject,
            [``ISA.Spend.eval_pushSequence, ``ISA.Spend.PushSequence.pairLength,
            ``ISA.Spend.eval_keyHashReject]),
          (``ISA.Spend.eval_keyHashReject,
            [``BtcLean.Script.run_opcode, ``BtcLean.Script.run_pushEncoding_append,
            ``ISA.Spend.keyHashLength]),
          (``ISA.Spend.KeyHashFixture.rvRejects,
            [``ISA.RV64.EngineWitness.KeyHash.equalFinished,
            ``ISA.RV64.EngineWitness.KeyHash.EqualThrough.continueWith,
            ``ISA.RV64.EngineWitness.DigestLayout.entry, ``ISA.Spend.SplitFixture.unlocking,
            ``ISA.Spend.SplitFixture.locking])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.RV64.Execute.leaveStepError, ``ISA.RV64.Execute.leaveLoopError,
          ``ISA.RV64.Execute.leaveWrapper, ``ISA.RV64.Execute.memEqual,
          ``ISA.RV64.EngineWitness.KeyHash.EqualReturns.reject, ``ISA.DigestEqual.agrees,
          ``BtcLean.Script.Interpreter.equal, ``BtcLean.Hash160.hash160] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.RV64.EngineWitness.KeyHash.verifierKey_of_weight then
      for (caller, parts) in [
          (n, [``ISA.RV64.EngineWitness.KeyHash.verifierKey, ``ISA.Spend.TxLimits.of_weight]),
          (``ISA.RV64.EngineWitness.KeyHash.verifierKey, [
            ``ISA.RV64.EngineWitness.KeyHash.verifierEncoding, ``ISA.RV64.EngineWitness.KeyHash.CheckSigThroughIn.continueWith, ``ISA.RV64.EngineWitness.KeyHash.EncodingEntry.parseKey,
            ``ISA.RV64.EngineWitness.KeyHash.ParserSlice.afterPolicy, ``ISA.RV64.EngineWitness.KeyHash.FromConstructor.after, ``ISA.RV64.EngineWitness.KeyHash.FromConstructor.moved,
            ``ISA.Spend.TxFixture.bodyAt]),
          (``ISA.RV64.EngineWitness.KeyHash.EncodingEntry.parseKey, [
            ``ISA.RV64.EngineWitness.KeyHash.EncodingEntry.state, ``ISA.RV64.EngineWitness.KeyHash.EncodingState.check, ``ISA.RV64.EngineWitness.KeyHash.EncodingState.after,
            ``ISA.RV64.EngineWitness.KeyHash.PolicyFrame.trans, ``ISA.RV64.Execute.policyNext, ``ISA.RV64.Execute.policyParse]),
          (``ISA.RV64.EngineWitness.KeyHash.EncodingEntry.state, [``ISA.RV64.Execute.EncodingCall.saved, ``ISA.RV64.EngineWitness.KeyHash.encodingKept]),
          (``ISA.RV64.EngineWitness.KeyHash.EncodingState.check, [
            ``ISA.RV64.EngineWitness.KeyHash.checkedPolicy, ``ISA.RV64.EngineWitness.KeyHash.EncodingState.after, ``ISA.RV64.EngineWitness.KeyHash.CheckedPolicy.frame]),
          (``ISA.RV64.EngineWitness.KeyHash.CheckedPolicy.frame, [``ISA.RV64.EngineWitness.KeyHash.policyFrame_spills]),
          (``ISA.RV64.EngineWitness.KeyHash.checkedPolicy, [``ISA.RV64.Execute.PolicySite.returns]),
          (``ISA.RV64.Execute.PolicySite.returns, [
            ``ISA.RV64.Execute.PolicySite.regions, ``ISA.RV64.Execute.policyGuard, ``ISA.RV64.Execute.policySpill, ``ISA.RV64.Execute.signatureMasks, ``ISA.RV64.Execute.keyMasks]),
          (``ISA.RV64.Execute.PolicySite.regions, [
            ``ISA.RV64.Execute.signaturePolicyCode, ``ISA.RV64.Execute.keyPolicyCode, ``ISA.region_mapped,
            ``ISA.region_span, ``ISA.region_apart]),
          (``ISA.RV64.Execute.policyGuard, [``ISA.RV64.checked_arrives_block]),
          (``ISA.RV64.Execute.policySpill, [``ISA.RV64.checked_arrives_block]),
          (``ISA.RV64.Execute.signatureMasks, [``ISA.RV64.returns_block]),
          (``ISA.RV64.Execute.keyMasks, [``ISA.RV64.returns_block]),
          (``ISA.RV64.Execute.policyNext, [``ISA.RV64.checked_arrives_block]),
          (``ISA.RV64.Execute.policyParse, [``ISA.RV64.checked_arrives_block])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.RV64.NewEngine.returns_unlessHash,
          ``ISA.RV64.Execute.executePairDupHolding, ``ISA.RV64.Execute.PushReady.hash,
          ``ISA.RV64.Execute.memEqual, ``ISA.RV64.Execute.PushReady.checkSig,
          ``ISA.RV64.Execute.callBaseVerifier, ``ISA.RV64.Execute.callParser, ``ISA.RV64.Execute.callValueParser, ``ISA.RV64.Execute.callEncoding,
          ``ISA.RV64.Execute.signatureMasks, ``ISA.RV64.Execute.keyMasks, ``ISA.RV64.Execute.policyParse, ``ISA.RV64.returns_block,
          ``ISA.RV64.checked_of_decodeAt, ``ISA.Spend.TxFixture.Loader.inputAt,
          ``ISA.Spend.TxFixture.Loader.outputAt, ``ISA.RV64.NewEngine.txCopy] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.RV64.EngineWitness.KeyHash.verifierEncoding_of_weight then
      for (caller, parts) in [
          (n, [``ISA.RV64.EngineWitness.KeyHash.verifierEncoding, ``ISA.Spend.TxLimits.of_weight]),
          (``ISA.RV64.EngineWitness.KeyHash.verifierEncoding, [
            ``ISA.RV64.EngineWitness.KeyHash.verifierParser,
            ``ISA.RV64.EngineWitness.KeyHash.CheckSigThroughIn.continueWith,
            ``ISA.RV64.EngineWitness.KeyHash.ParserEntry.encoding,
            ``ISA.RV64.EngineWitness.KeyHash.encodingKept,
            ``ISA.RV64.EngineWitness.KeyHash.ParserSlice.kept,
            ``ISA.RV64.EngineWitness.KeyHash.ParserSlice.checkedPrefix,
            ``ISA.RV64.Execute.EncodingCall.methodWord,
            ``ISA.RV64.EngineWitness.KeyHash.FromConstructor.moved, ``ISA.Spend.TxFixture.bodyAt]),
          (``ISA.RV64.EngineWitness.KeyHash.ParserEntry.encoding, [
            ``ISA.RV64.EngineWitness.KeyHash.ParserSlice.method,
            ``ISA.RV64.EngineWitness.KeyHash.ParserSlice.lastOffset, ``ISA.RV64.Execute.callEncoding]),
          (``ISA.RV64.EngineWitness.KeyHash.ParserSlice.method, [
            ``ISA.RV64.EngineWitness.KeyHash.ParserSlice.lastOffset,
            ``BtcLean.Impl.Btcd.RiscV.readByte, ``List.getLast?_eq_getElem?]),
          (``ISA.RV64.EngineWitness.KeyHash.ParserSlice.checkedPrefix, [
            ``ISA.RV64.EngineWitness.KeyHash.ParserSlice.lastOffset, ``List.getElem_dropLast]),
          (``ISA.RV64.Execute.callEncoding, [``ISA.RV64.Execute.encodingEnter,
            ``ISA.RV64.Execute.encodingBegin_framed, ``ISA.RV64.Execute.encodingSpill,
            ``ISA.RV64.Execute.encodingWords_framed, ``ISA.RV64.Execute.encodingLink]),
          (``ISA.RV64.Execute.encodingEnter, [``ISA.RV64.Execute.frameStore,
            ``ISA.RV64.checked_arrives_block]),
          (``ISA.RV64.Execute.encodingSpill, [``ISA.RV64.Execute.frameStore,
            ``ISA.RV64.checked_arrives_block]),
          (``ISA.RV64.Execute.encodingLink, [``ISA.RV64.checked_arrives_block]),
          (``ISA.RV64.Execute.EncodingCall.frame, [``ISA.RV64.Execute.encodingWords_framed]),
          (``ISA.RV64.Execute.EncodingCall.methodWord,
            [``BtcLean.Impl.Btcd.RiscV.readLE_store32]),
          (``ISA.RV64.Execute.EncodingCall.saved,
            [``ISA.Scan.read_eight, ``ISA.RV64.Execute.EncodingCall.memory])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.RV64.NewEngine.returns_unlessHash,
          ``ISA.RV64.Execute.executePairDupHolding, ``ISA.RV64.Execute.PushReady.hash,
          ``ISA.RV64.Execute.memEqual, ``ISA.RV64.Execute.PushReady.checkSig,
          ``ISA.RV64.Execute.callBaseVerifier, ``ISA.RV64.Execute.callParser, ``ISA.RV64.Execute.callValueParser,
          ``ISA.RV64.checked_of_decodeAt, ``ISA.Spend.TxFixture.Loader.inputAt,
          ``ISA.Spend.TxFixture.Loader.outputAt, ``ISA.RV64.NewEngine.txCopy] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.RV64.EngineWitness.KeyHash.verifierParser_of_weight then
      for (caller, parts) in [
          (n, [``ISA.RV64.EngineWitness.KeyHash.verifierParser, ``ISA.Spend.TxLimits.of_weight]),
          (``ISA.RV64.EngineWitness.KeyHash.verifierParser, [
            ``ISA.RV64.EngineWitness.KeyHash.verifierReceiver,
            ``ISA.RV64.EngineWitness.KeyHash.CheckSigThroughIn.continueWith,
            ``ISA.RV64.EngineWitness.KeyHash.VerifierContext.invoke,
            ``ISA.RV64.EngineWitness.KeyHash.ParserPath.fixed,
            ``ISA.RV64.EngineWitness.KeyHash.ParserPath.flags,
            ``ISA.RV64.EngineWitness.KeyHash.ParserPath.inputs,
            ``ISA.RV64.EngineWitness.KeyHash.transactionKept,
            ``ISA.RV64.EngineWitness.KeyHash.FromConstructor.moved, ``ISA.Spend.TxFixture.bodyAt]),
          (``ISA.RV64.EngineWitness.KeyHash.VerifierContext.invoke, [
            ``ISA.RV64.EngineWitness.KeyHash.VerifierContext.constructorImage,
            ``ISA.RV64.EngineWitness.KeyHash.VerifierContext.code,
            ``ISA.RV64.EngineWitness.KeyHash.BaseVerifier.savedLink,
            ``ISA.RV64.Execute.callParser, ``ISA.RV64.Execute.callValueParser]),
          (``ISA.RV64.EngineWitness.KeyHash.ParserPath.inputs, [
            ``ISA.RV64.EngineWitness.KeyHash.BaseVerifier.kept,
            ``ISA.RV64.EngineWitness.KeyHash.ParserPath.kept,
            ``ISA.Spend.PushSequence.bounds, ``ISA.RV64.Execute.PayloadView.after]),
          (``ISA.RV64.EngineWitness.KeyHash.ParserPath.flags, [
            ``ISA.RV64.EngineWitness.KeyHash.BaseVerifier.read,
            ``ISA.RV64.EngineWitness.KeyHash.CheckSigPopped.legacy]),
          (``ISA.RV64.Execute.callParser, [``ISA.RV64.Execute.verifierEnter,
            ``ISA.RV64.Execute.verifierSpills_framed, ``ISA.RV64.Execute.clearCode_verifier,
            ``ISA.RV64.Execute.clearRegion, ``ISA.RV64.Execute.verifierJump, ``ISA.region_mapped]),
          (``ISA.RV64.Execute.callValueParser, [``ISA.RV64.Execute.parserEnter,
            ``ISA.RV64.Execute.parserSpills_framed, ``ISA.RV64.Execute.parserInvoke,
            ``ISA.RV64.Execute.parserSpills_saved, ``ISA.RV64.Execute.parserClear_framed]),
          (``ISA.RV64.Execute.parserEnter, [``ISA.RV64.Execute.frameStore,
            ``ISA.RV64.checked_arrives_block]),
          (``ISA.RV64.Execute.parserInvoke, [``ISA.RV64.Execute.frameStore,
            ``ISA.RV64.checked_arrives_block])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.RV64.NewEngine.returns_unlessHash,
          ``ISA.RV64.Execute.executePairDupHolding, ``ISA.RV64.Execute.PushReady.hash,
          ``ISA.RV64.Execute.memEqual, ``ISA.RV64.Execute.PushReady.checkSig,
          ``ISA.RV64.Execute.callBaseVerifier, ``ISA.RV64.Execute.clearGroupAll,
          ``ISA.RV64.Execute.ClearPoint.advanceAll, ``ISA.RV64.Execute.clearLoopAll,
          ``ISA.RV64.Execute.clearEnd, ``ISA.RV64.checked_arrives_block,
          ``ISA.RV64.checked_of_decodeAt, ``ISA.Spend.TxFixture.Loader.inputAt,
          ``ISA.Spend.TxFixture.Loader.outputAt, ``ISA.RV64.NewEngine.txCopy] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.RV64.EngineWitness.KeyHash.verifierTransaction_of_weight then
      for (caller, parts) in [
          (n, [``ISA.RV64.EngineWitness.KeyHash.verifierReceiver, ``ISA.Spend.TxLimits.of_weight]),
          (``ISA.RV64.EngineWitness.KeyHash.verifierReceiver, [
            ``ISA.RV64.EngineWitness.KeyHash.baseVerifierHolding,
            ``ISA.RV64.EngineWitness.KeyHash.CheckSigThroughIn.continueWith,
            ``ISA.RV64.EngineWitness.KeyHash.verifierInstalled,
            ``ISA.RV64.EngineWitness.KeyHash.BaseVerifier.context,
            ``ISA.RV64.EngineWitness.KeyHash.FromConstructor.scripts,
            ``ISA.RV64.EngineWitness.KeyHash.FromConstructor.transaction,
            ``ISA.RV64.EngineWitness.KeyHash.FromConstructor.caches,
            ``ISA.RV64.EngineWitness.KeyHash.FromConstructor.moved,
            ``ISA.RV64.EngineWitness.KeyHash.transactionKept, ``ISA.RV64.EngineWitness.KeyHash.BaseVerifier.kept,
            ``ISA.RV64.EngineWitness.KeyHash.BaseVerifier.engine]),
          (``ISA.RV64.EngineWitness.KeyHash.FromConstructor.moved,
            [``ISA.RV64.EngineWitness.KeyHash.FromConstructor.transaction,
            ``ISA.Spend.TxFixture.BodyAt.moved, ``ISA.Spend.TxFixture.Kept.read]),
          (``ISA.RV64.EngineWitness.KeyHash.FromConstructor.transaction, [
            ``ISA.RV64.EngineWitness.KeyHash.FromConstructor.prefix,
            ``ISA.RV64.NewEngine.completed_input, ``ISA.RV64.EngineWitness.KeyHash.completedWord]),
          (``ISA.RV64.EngineWitness.KeyHash.FromConstructor.prefix, [
            ``ISA.RV64.EngineWitness.KeyHash.prefixFixed, ``ISA.RV64.Execute.returnedFrame,
            ``ISA.RV64.NewEngine.EngineBytes.read]),
          (``ISA.RV64.EngineWitness.KeyHash.FromConstructor.scripts, [
            ``ISA.RV64.EngineWitness.KeyHash.prefixFixed, ``ISA.RV64.Execute.returnedFrame,
            ``ISA.RV64.NewEngine.Success.headers]),
          (``ISA.RV64.EngineWitness.KeyHash.FromConstructor.caches,
            [``ISA.RV64.EngineWitness.KeyHash.FromConstructor.prefix, ``ISA.RV64.NewEngine.fields])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.RV64.NewEngine.returns_unlessHash,
          ``ISA.RV64.Execute.executePairDupHolding, ``ISA.RV64.Execute.PushReady.hash,
          ``ISA.RV64.Execute.memEqual, ``ISA.RV64.Execute.PushReady.checkSig,
          ``ISA.RV64.Execute.callBaseVerifier, ``ISA.RV64.checked_of_decodeAt,
          ``ISA.Spend.TxFixture.Loader.inputAt, ``ISA.Spend.TxFixture.Loader.outputAt,
          ``ISA.Spend.TxFixture.bodyAt, ``ISA.Spend.SplitFixture.lockingIn,
          ``ISA.RV64.NewEngine.txCopy, ``ISA.SpendImages.btcdRV64NewBaseSigVerifier] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.RV64.EngineWitness.KeyHash.verifierTransaction then
      for (caller, parts) in [
          (n, [``ISA.RV64.EngineWitness.KeyHash.baseVerifierIn,
            ``ISA.RV64.EngineWitness.KeyHash.CheckSigThroughIn.continueWith,
            ``ISA.RV64.EngineWitness.KeyHash.verifierInstalled,
            ``ISA.RV64.EngineWitness.KeyHash.BaseVerifier.context]),
          (``ISA.RV64.EngineWitness.KeyHash.BaseVerifier.context, [
            ``ISA.RV64.EngineWitness.KeyHash.BaseVerifier.contents,
            ``ISA.RV64.EngineWitness.KeyHash.BaseVerifier.kept,
            ``ISA.RV64.EngineWitness.KeyHash.transactionKept, ``ISA.Spend.TxFixture.bodyAt,
            ``ISA.Spend.SplitFixture.lockingIn, ``ISA.RV64.EngineWitness.KeyHash.verifierCode,
            ``ISA.RV64.NewEngine.Loaded.after]),
          (``ISA.RV64.EngineWitness.KeyHash.verifierInstalled, [
            ``ISA.RV64.EngineWitness.Segment.Installed.subset,
            ``ISA.RV64.EngineWitness.Segment.Installed.overlay,
            ``ISA.Spend.SplitFixture.parts_subset, ``ISA.RV64.EngineWitness.DigestLayout.ordered,
            ``ISA.RV64.EngineWitness.KeyHash.verifierFits]),
          (``ISA.RV64.EngineWitness.KeyHash.transactionKept, [``ISA.Core.Heap.Preserved.byte]),
          (``ISA.RV64.EngineWitness.KeyHash.verifierCode, [
            ``ISA.RV64.EngineWitness.Segment.Installed.mapped]),
          (``ISA.RV64.EngineWitness.KeyHash.VerifierContext.constructorImage, [
            ``ISA.RV64.EngineWitness.KeyHash.VerifierContext.code,
            ``ISA.SpendImages.btcdRV64NewBaseSigVerifier])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.RV64.EngineWitness.KeyHash.checkSigLoadedIn,
          ``ISA.RV64.EngineWitness.KeyHash.equalFinishedIn, ``ISA.RV64.checked_of_decodeAt,
          ``ISA.Spend.TxFixture.Loader.inputAt, ``ISA.Spend.TxFixture.Loader.outputAt,
          ``ISA.SpendImages.btcdRV64ParseBaseSigVerifier,
          ``ISA.SpendImages.btcdRV64BaseSigVerifierVerify,
          ``ISA.SpendImages.btcdRV64NewBaseSigVerifier] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.RV64.EngineWitness.KeyHash.baseVerifier then
      for (caller, parts) in [
          (n, [``ISA.RV64.EngineWitness.KeyHash.baseVerifierIn,
            ``ISA.RV64.EngineWitness.KeyHash.stock]),
          (``ISA.RV64.EngineWitness.DigestLayout.entry,
            [``ISA.RV64.EngineWitness.DigestLayout.entryIn]),
          (``ISA.RV64.EngineWitness.DigestLayout.reload,
            [``ISA.RV64.EngineWitness.DigestLayout.reloadIn]),
          (``ISA.RV64.EngineWitness.DigestLayout.setup,
            [``ISA.RV64.EngineWitness.DigestLayout.setupIn]),
          (``ISA.RV64.EngineWitness.DigestLayout.guard,
            [``ISA.RV64.EngineWitness.DigestLayout.guardIn]),
          (``ISA.RV64.EngineWitness.DigestLayout.image,
            [``ISA.RV64.EngineWitness.DigestLayout.imageIn]),
          (``ISA.RV64.EngineWitness.DigestLayout.code,
            [``ISA.RV64.EngineWitness.DigestLayout.codeIn]),
          (``ISA.RV64.EngineWitness.DigestLayout.digest,
            [``ISA.RV64.EngineWitness.DigestLayout.digestIn]),
          (``ISA.RV64.EngineWitness.KeyHash.reachDigest,
            [``ISA.RV64.EngineWitness.KeyHash.reachDigestIn]),
          (``ISA.RV64.EngineWitness.KeyHash.ripemdCode,
            [``ISA.RV64.EngineWitness.KeyHash.ripemdCodeIn]),
          (``ISA.RV64.EngineWitness.KeyHash.ripemdSumEntry,
            [``ISA.RV64.EngineWitness.KeyHash.ripemdSumEntryIn]),
          (``ISA.RV64.EngineWitness.KeyHash.HashThrough,
            [``ISA.RV64.EngineWitness.KeyHash.HashThroughIn]),
          (``ISA.RV64.EngineWitness.KeyHash.HashThrough.continueWith,
            [``ISA.RV64.EngineWitness.KeyHash.HashThroughIn.continueWith]),
          (``ISA.RV64.EngineWitness.KeyHash.lockingContext,
            [``ISA.RV64.EngineWitness.KeyHash.lockingContextIn]),
          (``ISA.RV64.EngineWitness.KeyHash.hashReady,
            [``ISA.RV64.EngineWitness.KeyHash.hashReadyIn]),
          (``ISA.RV64.EngineWitness.KeyHash.equalCode,
            [``ISA.RV64.EngineWitness.KeyHash.equalCodeIn]),
          (``ISA.RV64.EngineWitness.KeyHash.EqualThrough,
            [``ISA.RV64.EngineWitness.KeyHash.EqualThroughIn]),
          (``ISA.RV64.EngineWitness.KeyHash.EqualThrough.continueWith,
            [``ISA.RV64.EngineWitness.KeyHash.EqualThroughIn.continueWith]),
          (``ISA.RV64.EngineWitness.KeyHash.verifyFields,
            [``ISA.RV64.EngineWitness.KeyHash.verifyFieldsIn]),
          (``ISA.RV64.EngineWitness.KeyHash.CheckSigCall.loaded,
            [``ISA.RV64.EngineWitness.KeyHash.CheckSigCall.loadedIn]),
          (``ISA.RV64.EngineWitness.KeyHash.CheckSigThrough,
            [``ISA.RV64.EngineWitness.KeyHash.CheckSigThroughIn]),
          (``ISA.RV64.EngineWitness.KeyHash.CheckSigThrough.continueWith,
            [``ISA.RV64.EngineWitness.KeyHash.CheckSigThroughIn.continueWith]),
          (``ISA.RV64.EngineWitness.KeyHash.baseVerifierIn,
            [``ISA.RV64.EngineWitness.KeyHash.checkSigPoppedIn,
            ``ISA.RV64.EngineWitness.KeyHash.CheckSigThroughIn.continueWith,
            ``ISA.RV64.EngineWitness.KeyHash.CheckSigPopped.invoke,
            ``ISA.RV64.EngineWitness.KeyHash.BaseVerifier.contents]),
          (``ISA.RV64.EngineWitness.KeyHash.CheckSigPopped.invoke, [
            ``ISA.RV64.EngineWitness.KeyHash.CheckSigPopped.select,
            ``ISA.RV64.EngineWitness.KeyHash.LegacyReady.prepare,
            ``ISA.RV64.EngineWitness.KeyHash.Prepared.keyWords,
            ``ISA.RV64.Execute.callBaseVerifier]),
          (``ISA.RV64.EngineWitness.KeyHash.CheckSigPopped.select, [
            ``ISA.RV64.EngineWitness.KeyHash.CheckSigPopped.result,
            ``ISA.RV64.EngineWitness.KeyHash.CheckSigPopped.saved,
            ``ISA.RV64.EngineWitness.KeyHash.CheckSigPopped.legacy,
            ``ISA.RV64.Execute.saveSignature, ``ISA.RV64.Execute.selectLegacy]),
          (``ISA.RV64.EngineWitness.KeyHash.LegacyReady.prepare, [
            ``ISA.RV64.Execute.clearObject, ``ISA.RV64.Execute.nextVerifier,
            ``ISA.RV64.Execute.SignatureRegs.trans]),
          (``ISA.RV64.Execute.clearObject, [``ISA.RV64.Execute.clearSite,
            ``ISA.RV64.Execute.clearRegion]),
          (``ISA.RV64.Execute.clearSite, [``ISA.RV64.Execute.clearCode_first,
            ``ISA.RV64.Execute.clearCode_second, ``ISA.region_mapped]),
          (``ISA.RV64.Execute.clearRegion, [``ISA.RV64.Execute.clearLoopAll, ``ISA.RV64.Execute.clearEnd]),
          (``ISA.RV64.Execute.clearLoop, [``ISA.RV64.Execute.clearLoopAll]),
          (``ISA.RV64.Execute.clearLoopAll, [``ISA.Core.Copy.run,
            ``ISA.RV64.Execute.ClearPoint.advanceAll]),
          (``ISA.RV64.Execute.ClearPoint.advance, [``ISA.RV64.Execute.ClearPoint.advanceAll]),
          (``ISA.RV64.Execute.ClearPoint.advanceAll, [``ISA.RV64.Execute.clearGroupAll,
            ``ISA.Core.Copy.ptr_eq]),
          (``ISA.RV64.Execute.clearGroup, [``ISA.RV64.Execute.clearGroupAll]),
          (``ISA.RV64.Execute.clearGroupAll, [``ISA.RV64.Execute.frameStore]),
          (``ISA.RV64.EngineWitness.KeyHash.BaseVerifier.contents, [
            ``ISA.RV64.EngineWitness.KeyHash.BaseVerifier.kept,
            ``ISA.RV64.Execute.PayloadView.after]),
          (``ISA.RV64.EngineWitness.KeyHash.BaseVerifier.kept, [
            ``ISA.RV64.EngineWitness.KeyHash.BaseVerifier.read]),
          (``ISA.RV64.EngineWitness.KeyHash.BaseVerifier.read, [
            ``ISA.RV64.EngineWitness.KeyHash.CheckSigPopped.read,
            ``ISA.RV64.Execute.signatureSaved_framed])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.RV64.EngineWitness.KeyHash.checkSigLoadedIn,
          ``ISA.RV64.EngineWitness.KeyHash.equalFinishedIn, ``ISA.RV64.Execute.nipTop,
          ``ISA.RV64.checked_of_decodeAt, ``ISA.SpendImages.btcdRV64OpcodeCheckSig,
          ``ISA.SpendImages.btcdRV64NewBaseSigVerifierBase] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.RV64.EngineWitness.KeyHash.checkSigPopped then
      for (caller, parts) in [
          (n, [``ISA.RV64.EngineWitness.KeyHash.checkSigPoppedIn,
            ``ISA.RV64.EngineWitness.KeyHash.stock]),
          (``ISA.RV64.EngineWitness.KeyHash.checkSigPoppedIn,
            [``ISA.RV64.EngineWitness.KeyHash.checkSigLoadedIn,
            ``ISA.RV64.EngineWitness.KeyHash.CheckSigThroughIn.continueWith,
            ``ISA.RV64.EngineWitness.KeyHash.CheckSigCall.removeKey,
            ``ISA.RV64.EngineWitness.KeyHash.KeyRemoved.removeSignature]),
          (``ISA.RV64.EngineWitness.KeyHash.CheckSigCall.removeKey, [
            ``ISA.RV64.Execute.enterCheckSig, ``ISA.RV64.EngineWitness.KeyHash.checkSigFramed,
            ``ISA.RV64.EngineWitness.KeyHash.checkSigPop]),
          (``ISA.RV64.EngineWitness.KeyHash.KeyRemoved.removeSignature, [
            ``ISA.RV64.Execute.callSignaturePop,
            ``ISA.RV64.EngineWitness.KeyHash.KeyRemoved.trace,
            ``ISA.RV64.EngineWitness.KeyHash.afterKey_stack,
            ``ISA.RV64.EngineWitness.KeyHash.beforeSignature_read,
            ``ISA.RV64.EngineWitness.KeyHash.beforeSignature_depth,
            ``ISA.RV64.EngineWitness.KeyHash.checkSigPop]),
          (``ISA.RV64.EngineWitness.KeyHash.checkSigPop, [``ISA.RV64.Execute.nipTop]),
          (``ISA.RV64.EngineWitness.KeyHash.CheckSigPopped.trace, [
            ``ISA.RV64.EngineWitness.KeyHash.KeyRemoved.trace,
            ``ISA.RV64.EngineWitness.KeyHash.CheckSigPop.trace]),
          (``ISA.RV64.EngineWitness.KeyHash.CheckSigPopped.read, [
            ``ISA.RV64.EngineWitness.KeyHash.CheckSigPopped.result,
            ``ISA.RV64.EngineWitness.KeyHash.afterSignature_read]),
          (``ISA.RV64.EngineWitness.KeyHash.CheckSigPopped.saved, [
            ``ISA.RV64.EngineWitness.KeyHash.CheckSigPopped.result, ``ISA.Scan.read_eight]),
          (``ISA.RV64.EngineWitness.KeyHash.CheckSigPopped.main, [
            ``ISA.RV64.EngineWitness.KeyHash.CheckSigPopped.result,
            ``ISA.RV64.EngineWitness.KeyHash.CheckSigPopped.read]),
          (``ISA.RV64.EngineWitness.KeyHash.CheckSigPopped.items, [
            ``ISA.RV64.EngineWitness.KeyHash.CheckSigPopped.slots,
            ``ISA.RV64.EngineWitness.KeyHash.CheckSigPopped.kept,
            ``ISA.RV64.Execute.PushItem.keep])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.RV64.EngineWitness.KeyHash.checkSigDispatchIn,
          ``ISA.RV64.EngineWitness.KeyHash.equalFinishedIn, ``ISA.RV64.Execute.nipIndexAt,
          ``ISA.RV64.checked_of_decodeAt, ``ISA.SpendImages.btcdRV64OpcodeCheckSig,
          ``ISA.SpendImages.btcdRV64NipN] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.RV64.EngineWitness.KeyHash.checkSigLoaded then
      for (caller, parts) in [
          (n, [``ISA.RV64.EngineWitness.KeyHash.checkSigLoadedIn,
            ``ISA.RV64.EngineWitness.KeyHash.stock]),
          (``ISA.RV64.EngineWitness.DigestLayout.parts,
            [``ISA.RV64.EngineWitness.DigestLayout.segments]),
          (``ISA.RV64.EngineWitness.KeyHash.checkSigLoadedIn,
            [``ISA.RV64.EngineWitness.KeyHash.checkSigDispatchIn,
            ``ISA.RV64.EngineWitness.KeyHash.EqualThroughIn.continueWith,
            ``ISA.RV64.EngineWitness.KeyHash.CheckSigCall.loadedIn]),
          (``ISA.RV64.EngineWitness.KeyHash.CheckSigCall.loadedIn,
            [``ISA.RV64.EngineWitness.DigestLayout.codeIn,
            ``ISA.RV64.EngineWitness.KeyHash.equalCodeIn,
            ``ISA.RV64.EngineWitness.DigestLayout.guardIn, ``ISA.RV64.NewEngine.Loaded.after]),
          (``ISA.RV64.EngineWitness.DigestLayout.segments,
            [``ISA.SpendImages.btcdRV64OpcodeCheckSigBase,
            ``ISA.SpendImages.btcdRV64OpcodeCheckSig])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.RV64.Execute.selectCheckSig,
          ``ISA.RV64.EngineWitness.KeyHash.equalFinishedIn, ``ISA.RV64.checked_of_decodeAt,
          ``ISA.SpendImages.btcdRV64NipN, ``ISA.SpendImages.btcdRV64OpcodeCheckSig] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.RV64.EngineWitness.KeyHash.checkSigDispatch then
      for (caller, parts) in [
          (n, [``ISA.RV64.EngineWitness.KeyHash.checkSigDispatchIn,
            ``ISA.RV64.EngineWitness.KeyHash.stock]),
          (``ISA.RV64.EngineWitness.KeyHash.checkSigDispatchIn,
            [``ISA.RV64.EngineWitness.KeyHash.equalFinishedIn,
            ``ISA.RV64.EngineWitness.KeyHash.EqualThroughIn.continueWith,
            ``ISA.RV64.EngineWitness.KeyHash.CheckReady.dispatch]),
          (``ISA.RV64.EngineWitness.KeyHash.CheckReady.dispatch,
            [``ISA.RV64.Execute.PushReady.checkSig, ``ISA.RV64.Execute.PushItem.keep,
            ``ISA.RV64.Execute.PushControl.trans]),
          (``ISA.RV64.Execute.PushReady.checkSig, [``ISA.RV64.Execute.PushReady.readHandler,
            ``ISA.RV64.Execute.ReadPath.chargePassing,
            ``ISA.RV64.Execute.CountedDispatch.enterHandler,
            ``ISA.RV64.Execute.selectCheckSig, ``ISA.RV64.Execute.ReadPath.handlerFrame]),
          (``ISA.RV64.Execute.selectCheckSig, [``ISA.RV64.checked_arrives_block])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.RV64.Execute.upperOpcode, ``ISA.RV64.Execute.memEqual,
          ``ISA.RV64.EngineWitness.KeyHash.EqualReturns.advance,
          ``ISA.RV64.EngineWitness.KeyHash.CheckReady.nextByte,
          ``ISA.SpendImages.btcdRV64OpcodeCheckSigBase, ``ISA.RV64.checked_of_decodeAt,
          ``ISA.Spend.keyHashEncoding, ``BtcLean.Hash160.hash160] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.RV64.EngineWitness.KeyHash.equalFinished then
      for (caller, parts) in [
          (n, [``ISA.RV64.EngineWitness.KeyHash.equalFinishedIn,
            ``ISA.RV64.EngineWitness.KeyHash.stock]),
          (``ISA.RV64.EngineWitness.KeyHash.equalFinishedIn,
            [``ISA.RV64.EngineWitness.KeyHash.equalVerifiedIn,
            ``ISA.RV64.EngineWitness.KeyHash.EqualThroughIn.continueWith,
            ``ISA.RV64.EngineWitness.KeyHash.VerifiedEqual.leave,
            ``ISA.RV64.EngineWitness.KeyHash.EqualReturns.endpoint]),
          (``ISA.RV64.EngineWitness.KeyHash.VerifiedEqual.leave,
            [``ISA.RV64.EngineWitness.KeyHash.VerifiedEqual.links,
            ``ISA.RV64.Execute.leaveEqualDispatch, ``ISA.RV64.Execute.leaveOpcode]),
          (``ISA.RV64.EngineWitness.KeyHash.VerifiedEqual.links,
            [``ISA.RV64.EngineWitness.KeyHash.VerifiedEqual.higher,
            ``ISA.RV64.EngineWitness.KeyHash.CheckedBit.read,
            ``ISA.RV64.EngineWitness.KeyHash.VerifyResult.read]),
          (``ISA.RV64.EngineWitness.KeyHash.EqualReturns.endpoint,
            [``ISA.RV64.EngineWitness.KeyHash.EqualReturns.advance,
            ``ISA.RV64.EngineWitness.KeyHash.CheckReady.nextByte,
            ``ISA.RV64.EngineWitness.KeyHash.EqualReturns.reject]),
          (``ISA.RV64.EngineWitness.KeyHash.EqualReturns.advance,
            [``ISA.RV64.EngineWitness.KeyHash.EqualReturns.advanceStore]),
          (``ISA.RV64.EngineWitness.KeyHash.EqualReturns.advanceStore,
            [``ISA.RV64.EngineWitness.KeyHash.EqualReturns.after,
            ``ISA.RV64.Execute.PushAfter.nextStep, ``ISA.RV64.Execute.PushItem.keep]),
          (``ISA.RV64.EngineWitness.KeyHash.EqualReturns.reject,
            [``ISA.RV64.EngineWitness.KeyHash.EqualReturns.value,
            ``ISA.RV64.Execute.leaveStepError, ``ISA.RV64.Execute.leaveLoopError,
            ``ISA.RV64.Execute.leaveWrapper])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.RV64.Execute.memEqual, ``ISA.RV64.Execute.leaveVerify,
          ``ISA.RV64.Execute.verifyMatch, ``ISA.RV64.Execute.verifyMismatch,
          ``ISA.RV64.Execute.verifyReject, ``ISA.RV64.Execute.verifyBox,
          ``ISA.RV64.EngineWitness.KeyHash.VerifyResult.returned, ``ISA.VerifyMessage.rv64,
          ``ISA.RV64.checked_of_decodeAt, ``ISA.DigestEqual.agrees,
          ``ISA.Spend.keyHashEncoding, ``BtcLean.Hash160.hash160] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.RV64.EngineWitness.KeyHash.equalVerified then
      for (caller, parts) in [
          (n, [``ISA.RV64.EngineWitness.KeyHash.equalVerifiedIn,
            ``ISA.RV64.EngineWitness.KeyHash.stock]),
          (``ISA.RV64.EngineWitness.KeyHash.equalVerifiedIn,
            [``ISA.RV64.EngineWitness.KeyHash.equalDecisionIn,
            ``ISA.RV64.EngineWitness.KeyHash.EqualThroughIn.continueWith,
            ``ISA.RV64.EngineWitness.KeyHash.TestedEqual.finish]),
          (``ISA.RV64.EngineWitness.KeyHash.TestedEqual.finish,
            [``ISA.RV64.EngineWitness.KeyHash.TestedEqual.result,
            ``ISA.RV64.EngineWitness.KeyHash.VerifyResult.slots, ``ISA.RV64.Execute.PushItem.keep]),
          (``ISA.RV64.EngineWitness.KeyHash.TestedEqual.result,
            [``ISA.RV64.EngineWitness.KeyHash.VerifyConcat.reply,
            ``ISA.RV64.EngineWitness.KeyHash.StringReturned.box,
            ``ISA.RV64.EngineWitness.KeyHash.VerifyBox.reply,
            ``ISA.RV64.EngineWitness.KeyHash.ErrorReply.reject]),
          (``ISA.RV64.EngineWitness.KeyHash.VerifyConcat.reply,
            [``ISA.RV64.EngineWitness.KeyHash.VerifyConcat.data,
            ``ISA.RV64.EngineWitness.KeyHash.serviceReturn_spills]),
          (``ISA.RV64.EngineWitness.KeyHash.VerifyConcat.data,
            [``ISA.VerifyMessage.made, ``ISA.VerifyMessage.framed,
            ``ISA.RV64.EngineWitness.KeyHash.stringReply]),
          (``ISA.RV64.EngineWitness.KeyHash.StringReturned.box,
            [``ISA.RV64.Execute.verifyBox, ``ISA.RV64.EngineWitness.KeyHash.verifyError_read]),
          (``ISA.RV64.EngineWitness.KeyHash.VerifyBox.reply,
            [``ISA.RV64.EngineWitness.KeyHash.VerifyBox.data,
            ``ISA.RV64.EngineWitness.KeyHash.serviceReturn_spills]),
          (``ISA.RV64.EngineWitness.KeyHash.VerifyBox.data,
            [``ISA.RV64.EngineWitness.conversion, ``ISA.Spend.Copies.fields,
            ``ISA.RV64.EngineWitness.KeyHash.copyVerify_framed]),
          (``ISA.RV64.EngineWitness.KeyHash.ErrorReply.reject,
            [``ISA.RV64.Execute.verifyReject, ``ISA.RV64.EngineWitness.KeyHash.verifyExit,
            ``ISA.RV64.EngineWitness.KeyHash.ErrorReply.typed,
            ``ISA.RV64.EngineWitness.KeyHash.ErrorReply.message]),
          (``ISA.RV64.EngineWitness.KeyHash.ErrorReply.message,
            [``ISA.RV64.EngineWitness.KeyHash.SpillReply.bytes,
            ``ISA.Tokenizer.stringBytes_framed])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.RV64.Execute.memEqual, ``ISA.RV64.Execute.leaveVerify,
          ``ISA.RV64.Execute.verifyMatch, ``ISA.RV64.Execute.verifyMismatch,
          ``ISA.VerifyMessage.rv64, ``ISA.VerifyMessage.write,
          ``ISA.TokenizerImages.btcdRV64ConvTTrampoline, ``ISA.TokenizerImages.btcdRV64ConvT,
          ``ISA.RV64.checked_of_decodeAt, ``ISA.DigestEqual.agrees] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.RV64.EngineWitness.KeyHash.equalDecision then
      for (caller, parts) in [
          (n, [``ISA.RV64.EngineWitness.KeyHash.equalDecisionIn,
            ``ISA.RV64.EngineWitness.KeyHash.stock]),
          (``ISA.RV64.EngineWitness.KeyHash.equalDecisionIn,
            [``ISA.RV64.EngineWitness.KeyHash.equalPlacedIn,
            ``ISA.RV64.EngineWitness.KeyHash.EqualThroughIn.continueWith,
            ``ISA.RV64.EngineWitness.KeyHash.verifyFieldsIn,
            ``ISA.RV64.EngineWitness.KeyHash.PlacedEqual.test,
            ``ISA.RV64.EngineWitness.KeyHash.TestedEqual.branch]),
          (``ISA.RV64.EngineWitness.KeyHash.PlacedEqual.test,
            [``ISA.RV64.EngineWitness.KeyHash.PlacedEqual.checkBit,
            ``ISA.RV64.EngineWitness.KeyHash.CheckedBit.slots, ``ISA.RV64.Execute.PushItem.keep]),
          (``ISA.RV64.EngineWitness.KeyHash.PlacedEqual.checkBit,
            [``ISA.RV64.EngineWitness.KeyHash.PlacedEqual.verify,
            ``ISA.RV64.EngineWitness.KeyHash.PlacedEqual.boolean, ``ISA.RV64.Execute.popFromStack]),
          (``ISA.RV64.EngineWitness.KeyHash.PlacedEqual.verify,
            [``ISA.RV64.Execute.callVerify, ``ISA.RV64.Execute.enterVerify]),
          (``ISA.RV64.EngineWitness.KeyHash.TestedEqual.branch,
            [``ISA.RV64.EngineWitness.KeyHash.CheckedBit.concat,
            ``ISA.RV64.EngineWitness.KeyHash.CheckedBit.success]),
          (``ISA.RV64.EngineWitness.KeyHash.CheckedBit.success,
            [``ISA.RV64.Execute.verifyMatch, ``ISA.RV64.EngineWitness.KeyHash.verifyExit]),
          (``ISA.RV64.EngineWitness.KeyHash.CheckedBit.concat,
            [``ISA.RV64.Execute.verifyMismatch, ``ISA.VerifyMessage.rv64]),
          (``ISA.RV64.EngineWitness.KeyHash.verifyFieldsIn,
            [``ISA.Tokenizer.RecordsMapped.read,
            ``ISA.RV64.EngineWitness.Segment.Installed.records])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.RV64.Execute.memEqual, ``ISA.RV64.Execute.leaveVerify,
          ``ISA.RV64.Execute.popTop, ``ISA.RV64.EngineWitness.KeyHash.CheckedBit.saved,
          ``ISA.SpendImages.btcdRV64PopBool, ``ISA.SpendImages.btcdRV64AbstractVerify,
          ``ISA.SpendImages.btcdRV64ConcatString2Trampoline,
            ``ISA.SpendImages.btcdRV64ConcatString2,
          ``ISA.SpendImages.btcdRV64VerifyFailed, ``ISA.SpendImages.btcdRV64EqualVerifyName,
          ``ISA.RV64.checked_of_decodeAt, ``ISA.DigestEqual.agrees] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.RV64.EngineWitness.KeyHash.equalPlaced then
      for (caller, parts) in [
          (n, [``ISA.RV64.EngineWitness.KeyHash.equalPlacedIn,
            ``ISA.RV64.EngineWitness.KeyHash.stock]),
          (``ISA.RV64.EngineWitness.KeyHash.equalPlacedIn,
            [``ISA.RV64.EngineWitness.KeyHash.equalComparedIn,
            ``ISA.RV64.EngineWitness.KeyHash.EqualThroughIn.continueWith,
            ``ISA.RV64.EngineWitness.KeyHash.Compared.place,
            ``ISA.RV64.EngineWitness.DigestLayout.setupIn]),
          (``ISA.RV64.EngineWitness.KeyHash.Compared.place,
            [``ISA.RV64.EngineWitness.KeyHash.Compared.ready,
            ``ISA.RV64.EngineWitness.KeyHash.ReadyEqual.place,
            ``ISA.RV64.EngineWitness.KeyHash.EqualStored.slots,
            ``ISA.RV64.EngineWitness.KeyHash.EqualStored.one,
            ``ISA.RV64.EngineWitness.KeyHash.EqualStored.links,
            ``ISA.StackPush.fields, ``ISA.RV64.Execute.PushItem.keep]),
          (``ISA.RV64.EngineWitness.KeyHash.Compared.ready,
            [``ISA.RV64.Execute.unequalNil, ``ISA.RV64.EngineWitness.KeyHash.Compared.one]),
          (``ISA.RV64.EngineWitness.KeyHash.Compared.one, [``ISA.RV64.Execute.equalObject,
            ``ISA.RV64.EngineWitness.KeyHash.trueRuntime, ``ISA.TrueInfo.rv64,
            ``ISA.RV64.Execute.equalByte]),
          (``ISA.RV64.EngineWitness.KeyHash.ReadyEqual.place, [``ISA.RV64.Execute.equalRoom,
            ``ISA.RV64.Execute.storeEqual, ``ISA.RV64.Execute.leaveEqual,
            ``ISA.RV64.EngineWitness.KeyHash.Compared.saved])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.RV64.Execute.memEqual, ``ISA.RV64.Execute.PushReady.equalVerify,
          ``ISA.RV64.EngineWitness.KeyHash.trueReply, ``ISA.RV64.EngineWitness.KeyHash.trueSpace,
          ``ISA.SpendImages.btcdRV64TrueType, ``ISA.SpendImages.btcdRV64ByteType,
          ``ISA.SpendImages.btcdRV64NewObjectTrampoline, ``ISA.SpendImages.btcdRV64OpcodeEqual,
          ``ISA.RV64.checked_of_decodeAt, ``ISA.DigestEqual.agrees] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.RV64.EngineWitness.KeyHash.equalCompared then
      for (caller, parts) in [
          (n, [``ISA.RV64.EngineWitness.KeyHash.equalComparedIn,
            ``ISA.RV64.EngineWitness.KeyHash.stock]),
          (``ISA.RV64.EngineWitness.KeyHash.equalComparedIn,
            [``ISA.RV64.EngineWitness.KeyHash.equalLoadedIn,
            ``ISA.RV64.EngineWitness.KeyHash.EqualThroughIn.continueWith,
            ``ISA.RV64.EngineWitness.KeyHash.EqualCall.commitment,
            ``ISA.RV64.EngineWitness.KeyHash.CommitmentRemoved.digest,
            ``ISA.RV64.EngineWitness.KeyHash.DigestRemoved.compare]),
          (``ISA.RV64.EngineWitness.KeyHash.EqualCall.commitment,
            [``ISA.RV64.Execute.enterEqualVerify, ``ISA.RV64.Execute.enterEqual,
            ``ISA.RV64.EngineWitness.KeyHash.operandPop]),
          (``ISA.RV64.EngineWitness.KeyHash.CommitmentRemoved.digest,
            [``ISA.RV64.Execute.secondNip, ``ISA.RV64.EngineWitness.KeyHash.operandPop,
            ``ISA.RV64.EngineWitness.KeyHash.beforeDigestDepth]),
          (``ISA.RV64.EngineWitness.KeyHash.operandPop, [``ISA.RV64.Execute.nipTop]),
          (``ISA.RV64.EngineWitness.KeyHash.DigestRemoved.compare,
            [``ISA.RV64.Execute.callMemEqual, ``ISA.RV64.Execute.memEqual,
            ``ISA.RV64.EngineWitness.KeyHash.poppedAgreement])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.RV64.Execute.selectEqual, ``ISA.RV64.Execute.PushReady.equalVerify,
          ``ISA.SpendImages.btcdRV64MemEqual, ``ISA.SpendImages.btcdRV64MemEqualTrampoline,
          ``ISA.SpendImages.btcdRV64OpcodeEqualVerify, ``ISA.SpendImages.btcdRV64OpcodeEqual,
          ``ISA.SpendImages.btcdRV64NipN, ``ISA.RV64.EngineWitness.KeyHash.afterDigestRead,
          ``ISA.RV64.checked_of_decodeAt, ``ISA.DigestEqual.agrees] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.RV64.EngineWitness.KeyHash.equalLoaded then
      for (caller, parts) in [
          (n, [``ISA.RV64.EngineWitness.KeyHash.equalLoadedIn,
            ``ISA.RV64.EngineWitness.KeyHash.stock]),
          (``ISA.RV64.EngineWitness.KeyHash.equalLoadedIn,
            [``ISA.RV64.EngineWitness.KeyHash.equalDispatchIn,
            ``ISA.RV64.EngineWitness.KeyHash.HashThroughIn.continueWith,
            ``ISA.RV64.EngineWitness.KeyHash.equalCodeIn,
            ``ISA.RV64.EngineWitness.KeyHash.EqualCode.after,
            ``ISA.RV64.EngineWitness.DigestLayout.guardIn]),
          (``ISA.RV64.EngineWitness.KeyHash.equalCodeIn,
            [``ISA.RV64.EngineWitness.DigestLayout.codeIn,
            ``ISA.RV64.EngineWitness.Segment.Installed.mapped]),
          (``ISA.RV64.EngineWitness.KeyHash.EqualCode.after,
            [``ISA.RV64.NewEngine.Loaded.after])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.RV64.Execute.selectEqual, ``ISA.RV64.Execute.PushReady.equalVerify,
          ``ISA.SpendImages.btcdRV64MemEqual, ``ISA.SpendImages.btcdRV64MemEqualTrampoline,
          ``ISA.SpendImages.btcdRV64TrueType, ``ISA.SpendImages.btcdRV64OpcodeEqualVerify,
          ``ISA.SpendImages.btcdRV64OpcodeEqual, ``ISA.SpendImages.btcdRV64AbstractVerify,
          ``ISA.SpendImages.btcdRV64ConcatString2Trampoline,
            ``ISA.SpendImages.btcdRV64ConcatString2,
          ``ISA.SpendImages.btcdRV64VerifyFailed, ``ISA.SpendImages.btcdRV64EqualVerifyName,
          ``ISA.RV64.checked_of_decodeAt, ``ISA.DigestEqual.agrees] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.RV64.EngineWitness.KeyHash.equalDispatch then
      for (caller, parts) in [
          (n, [``ISA.RV64.EngineWitness.KeyHash.equalDispatchIn,
            ``ISA.RV64.EngineWitness.KeyHash.stock]),
          (``ISA.RV64.EngineWitness.KeyHash.equalDispatchIn,
            [``ISA.RV64.EngineWitness.KeyHash.keyHashPushedIn,
            ``ISA.RV64.EngineWitness.KeyHash.HashThroughIn.continueWith,
            ``ISA.RV64.EngineWitness.KeyHash.PushedHash.dispatch]),
          (``ISA.RV64.EngineWitness.KeyHash.PushedHash.dispatch,
            [``ISA.RV64.EngineWitness.KeyHash.PushedHash.dispatchHolding]),
          (``ISA.RV64.EngineWitness.KeyHash.PushedHash.dispatchHolding,
            [``ISA.RV64.Execute.PushAfter.nextStep, ``ISA.RV64.Execute.PushReady.equalVerify,
            ``ISA.RV64.EngineWitness.KeyHash.PushedHash.operands]),
          (``ISA.RV64.EngineWitness.KeyHash.PushedHash.operands,
            [``ISA.DigestEqual.agrees, ``ISA.RV64.EngineWitness.KeyHash.DigestAt.advance,
            ``ISA.RV64.EngineWitness.KeyHash.DigestAt.enterEqual,
            ``ISA.RV64.Execute.PushItem.keep]),
          (``ISA.RV64.EngineWitness.KeyHash.DigestAt.enterEqual,
            [``ISA.RV64.Execute.hashMemory_read, ``ISA.RV64.Execute.ReadEffects.keep]),
          (``ISA.RV64.Execute.PushReady.equalVerify, [``ISA.RV64.Execute.PushReady.readHandler,
            ``ISA.RV64.Execute.ReadPath.chargePassing,
            ``ISA.RV64.Execute.CountedDispatch.enterHandler,
            ``ISA.RV64.Execute.selectEqual, ``ISA.RV64.Execute.ReadPath.handlerFrame]),
          (``ISA.RV64.Execute.ReadPath.chargePassing, [``ISA.RV64.Execute.ReadCall.countedPassing]),
          (``ISA.RV64.Execute.ReadCall.countedPassing, [``ISA.RV64.Execute.middleOpcode,
            ``ISA.RV64.Execute.chargeAt, ``ISA.RV64.Execute.active]),
          (``ISA.RV64.Execute.selectEqual, [``ISA.RV64.checked_arrives_block])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.RV64.NewEngine.returns_unlessHash, ``ISA.RV64.Execute.executePairDupHolding,
          ``ISA.RV64.Execute.PushReady.hash, ``ISA.RV64.Execute.PushReady.pushEffects,
          ``ISA.RV64.Execute.readStepOfRead, ``ISA.RV64.Execute.dispatchEntry,
          ``ISA.SpendImages.btcdRV64OpcodeEqualVerifyBase, ``ISA.RV64.checked_of_decodeAt,
          ``ISA.ShaReply.digest, ``ISA.Ripemd.Buffered.digest, ``BtcLean.Hash160.hash160] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.RV64.EngineWitness.KeyHash.keyHashPushed then
      for (caller, parts) in [
          (n, [``ISA.RV64.EngineWitness.KeyHash.keyHashPushedIn,
            ``ISA.RV64.EngineWitness.KeyHash.stock]),
          (``ISA.RV64.EngineWitness.KeyHash.keyHashPushedIn,
            [``ISA.RV64.EngineWitness.KeyHash.hashReadyIn,
            ``ISA.RV64.EngineWitness.KeyHash.HashThroughIn.continueWith,
            ``ISA.RV64.EngineWitness.KeyHash.lockingContextIn,
            ``ISA.RV64.EngineWitness.KeyHash.ReadyHash.push]),
          (``ISA.RV64.EngineWitness.KeyHash.hashReadyIn,
            [``ISA.RV64.EngineWitness.KeyHash.hashStepIn,
            ``ISA.RV64.EngineWitness.KeyHash.HashThroughIn.continueWith,
            ``ISA.RV64.EngineWitness.KeyHash.AfterPublication.advance]),
          (``ISA.RV64.EngineWitness.KeyHash.AfterPublication.advance,
            [``ISA.RV64.EngineWitness.KeyHash.AfterPublication.advanceStore]),
          (``ISA.RV64.EngineWitness.KeyHash.AfterPublication.advanceStore,
            [``ISA.RV64.Execute.PushAfter.nextStep,
            ``ISA.RV64.EngineWitness.KeyHash.HashKept.control,
            ``ISA.RV64.EngineWitness.KeyHash.HashItems.keep,
            ``ISA.RV64.EngineWitness.KeyHash.DigestAt.advance,
            ``ISA.RV64.Execute.priorSlots_index]),
          (``ISA.RV64.EngineWitness.KeyHash.ReadyHash.push,
            [``ISA.RV64.EngineWitness.KeyHash.ReadyHash.pushHolding]),
          (``ISA.RV64.EngineWitness.KeyHash.ReadyHash.pushHolding,
            [``ISA.RV64.EngineWitness.KeyHash.expectedRead,
            ``ISA.RV64.Execute.PushReady.pushEffects,
            ``ISA.RV64.EngineWitness.KeyHash.HashItems.keep,
            ``ISA.RV64.EngineWitness.KeyHash.DigestAt.push]),
          (``ISA.RV64.EngineWitness.KeyHash.expectedRead,
            [``BtcLean.Script.Token.read_pushEncoding]),
          (``ISA.RV64.EngineWitness.KeyHash.DigestAt.push,
            [``ISA.RV64.Execute.ReadEffects.keep, ``ISA.RV64.Execute.afterPayload_read]),
          (``ISA.RV64.EngineWitness.KeyHash.HashItems.keep, [``ISA.RV64.Execute.PushItem.keep])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.RV64.NewEngine.returns_unlessHash, ``ISA.RV64.Execute.executePairDupHolding,
          ``ISA.RV64.Execute.invokeRipemd, ``ISA.RV64.Execute.invokeWrite,
            ``ISA.RV64.Execute.invokeSum, ``ISA.ShaReply.digest,
          ``ISA.Ripemd.Buffered.digest, ``ISA.RV64.Execute.storeHash,
            ``ISA.RV64.EngineWitness.KeyHash.PlacedHash.leave,
          ``ISA.RV64.Execute.stackLimitPush, ``ISA.RV64.Execute.storePush,
            ``ISA.RV64.checked_of_decodeAt,
          ``BtcLean.Hash160.hash160] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.RV64.EngineWitness.KeyHash.baseVerifierHolding then
      for (caller, parts) in [
          (n, [``ISA.RV64.EngineWitness.KeyHash.checkSigHolding,
            ``ISA.RV64.EngineWitness.KeyHash.CheckSigThroughIn.continueWith,
            ``ISA.RV64.EngineWitness.KeyHash.CheckSigCall.removeKey,
            ``ISA.RV64.EngineWitness.KeyHash.KeyRemoved.removeSignature,
            ``ISA.RV64.EngineWitness.KeyHash.CheckSigPopped.invoke,
            ``ISA.RV64.EngineWitness.KeyHash.BaseVerifier.fixed]),
          (``ISA.RV64.EngineWitness.KeyHash.BaseVerifier.fixed,
            [``ISA.RV64.EngineWitness.KeyHash.BaseVerifier.read, ``ISA.RV64.EngineWitness.KeyHash.FromConstructor.after,
            ``ISA.RV64.Execute.HandlerFrame.fields]),
          (``ISA.RV64.EngineWitness.KeyHash.checkSigHolding,
            [``ISA.RV64.EngineWitness.KeyHash.equalHolding, ``ISA.RV64.EngineWitness.KeyHash.EqualThroughIn.continueWith,
            ``ISA.RV64.EngineWitness.KeyHash.EqualCall.commitment,
            ``ISA.RV64.EngineWitness.KeyHash.CommitmentRemoved.digest,
            ``ISA.RV64.EngineWitness.KeyHash.DigestRemoved.compare,
            ``ISA.RV64.EngineWitness.KeyHash.Compared.place,
            ``ISA.RV64.EngineWitness.KeyHash.PlacedEqual.test,
            ``ISA.RV64.EngineWitness.KeyHash.TestedEqual.finish,
            ``ISA.RV64.EngineWitness.KeyHash.VerifiedEqual.leave,
            ``ISA.RV64.EngineWitness.KeyHash.VerifiedEqual.higher,
            ``ISA.RV64.EngineWitness.KeyHash.EqualReturns.advanceStore,
            ``ISA.RV64.EngineWitness.KeyHash.CheckReady.nextByte,
            ``ISA.RV64.EngineWitness.KeyHash.CheckReady.dispatch,
            ``ISA.RV64.EngineWitness.KeyHash.CheckSigCall.loadedIn,
            ``ISA.RV64.EngineWitness.KeyHash.FromConstructor.throughHash,
            ``ISA.RV64.EngineWitness.KeyHash.FromConstructor.index,
            ``ISA.RV64.EngineWitness.KeyHash.FromConstructor.checkSig]),
          (``ISA.RV64.EngineWitness.KeyHash.FromConstructor.checkSig,
            [``ISA.RV64.EngineWitness.KeyHash.FromConstructor.charge]),
          (``ISA.RV64.EngineWitness.KeyHash.equalHolding,
            [``ISA.RV64.EngineWitness.KeyHash.hashStepHolding,
            ``ISA.RV64.EngineWitness.KeyHash.HashThroughIn.continueWith,
            ``ISA.RV64.EngineWitness.KeyHash.AfterPublication.advanceStore,
            ``ISA.RV64.EngineWitness.KeyHash.ReadyHash.pushHolding,
            ``ISA.RV64.EngineWitness.KeyHash.PushedHash.dispatchHolding,
            ``ISA.RV64.EngineWitness.KeyHash.FromConstructor.index]),
          (``ISA.RV64.EngineWitness.KeyHash.FromConstructor.index, [``ISA.RV64.Execute.Locked.ordinalStore]),
          (``ISA.RV64.EngineWitness.KeyHash.ReadyHash.pushHolding,
            [``ISA.RV64.EngineWitness.KeyHash.FromConstructor.commitment]),
          (``ISA.RV64.EngineWitness.KeyHash.PushedHash.dispatchHolding,
            [``ISA.RV64.EngineWitness.KeyHash.FromConstructor.charge, ``ISA.RV64.EngineWitness.KeyHash.FromConstructor.index]),
          (``ISA.RV64.EngineWitness.KeyHash.FromConstructor.commitment,
            [``ISA.RV64.EngineWitness.KeyHash.FromConstructor.token, ``ISA.RV64.Execute.afterPayload_read,
            ``ISA.RV64.Execute.FixedRead.away, ``ISA.RV64.EngineWitness.KeyHash.fixedDispatch])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.RV64.NewEngine.returns_unlessHash,
          ``ISA.RV64.Execute.executePairDupHolding, ``ISA.RV64.Execute.PushReady.hash,
          ``ISA.RV64.Execute.PushReady.equalVerify, ``ISA.RV64.Execute.memEqual,
          ``ISA.RV64.Execute.PushReady.checkSig, ``ISA.RV64.Execute.callBaseVerifier,
          ``ISA.RV64.Execute.invokeSha, ``ISA.RV64.Execute.invokeRipemd,
          ``ISA.Ripemd.Buffered.digest, ``BtcLean.Hash160.hash160,
          ``ISA.RV64.Execute.storeHash, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.RV64.EngineWitness.KeyHash.hashStepHolding then
      for (caller, parts) in [
          (n, [``ISA.RV64.EngineWitness.KeyHash.shaHolding,
            ``ISA.RV64.EngineWitness.KeyHash.ShaRequest.serve, ``ISA.RV64.EngineWitness.KeyHash.ShaAt.finish,
            ``ISA.RV64.EngineWitness.KeyHash.AfterSha.arrive, ``ISA.RV64.EngineWitness.KeyHash.RipemdAt.toWrite,
            ``ISA.RV64.EngineWitness.KeyHash.WriteAt.finish, ``ISA.RV64.EngineWitness.KeyHash.AfterWrite.toSum,
            ``ISA.RV64.EngineWitness.KeyHash.SumAt.finish, ``ISA.RV64.EngineWitness.KeyHash.AfterSum.leave,
            ``ISA.RV64.EngineWitness.KeyHash.AfterRipemd.leave, ``ISA.RV64.EngineWitness.KeyHash.AfterHash.place,
            ``ISA.RV64.EngineWitness.KeyHash.PlacedHash.higher, ``ISA.RV64.EngineWitness.KeyHash.PlacedHash.toStep,
            ``ISA.RV64.EngineWitness.KeyHash.FromConstructor.throughHash]),
          (``ISA.RV64.EngineWitness.KeyHash.shaHolding,
            [``ISA.RV64.EngineWitness.KeyHash.hashHolding, ``ISA.RV64.EngineWitness.KeyHash.HashAt.shaFramed,
            ``ISA.RV64.EngineWitness.KeyHash.FromConstructor.throughHash]),
          (``ISA.RV64.EngineWitness.KeyHash.hashHolding,
            [``ISA.RV64.EngineWitness.KeyHash.FromConstructor.after, ``ISA.RV64.EngineWitness.KeyHash.DigestCall.keep,
            ``ISA.RV64.Execute.HashRequest.keep]),
          (``ISA.RV64.EngineWitness.KeyHash.reachDigestHolding,
            [``ISA.RV64.EngineWitness.KeyHash.FromConstructor.hash, ``ISA.RV64.EngineWitness.KeyHash.reachOnHolding, ``ISA.RV64.EngineWitness.KeyHash.toHashAt]),
          (``ISA.RV64.EngineWitness.KeyHash.FromConstructor.hash,
            [``ISA.RV64.EngineWitness.KeyHash.FromConstructor.charge]),
          (``ISA.RV64.EngineWitness.KeyHash.FromConstructor.charge,
            [``ISA.RV64.Execute.hashMemory_read, ``ISA.RV64.EngineWitness.KeyHash.FromConstructor.token,
            ``ISA.RV64.Execute.FixedRead.away, ``ISA.RV64.EngineWitness.KeyHash.FromConstructor.after]),
          (``ISA.RV64.EngineWitness.KeyHash.FromConstructor.token,
            [``ISA.RV64.Execute.ReadEffects.keep,
            ``ISA.RV64.Execute.FixedRead.away, ``ISA.RV64.EngineWitness.KeyHash.FromConstructor.after]),
          (``ISA.RV64.EngineWitness.KeyHash.FromConstructor.throughHash,
            [``ISA.RV64.EngineWitness.KeyHash.FromConstructor.after, ``ISA.RV64.EngineWitness.KeyHash.fixedSpan,
            ``ISA.RV64.Execute.FixedRead.away, ``ISA.RV64.Execute.FixedRead.apart]),
          (``ISA.RV64.EngineWitness.KeyHash.FromConstructor.after, [``ISA.RV64.Execute.Locked.after])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.RV64.NewEngine.returns_unlessHash,
          ``ISA.RV64.Execute.executePairDupHolding, ``ISA.RV64.Execute.PushReady.hash,
          ``ISA.RV64.Execute.invokeSha, ``ISA.RV64.Execute.invokeRipemd,
          ``ISA.RV64.Execute.invokeWrite, ``ISA.RV64.Execute.invokeSum,
          ``ISA.ShaReply.digest, ``ISA.Ripemd.Buffered.digest, ``BtcLean.Hash160.hash160,
          ``ISA.RV64.Execute.storeHash, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.RV64.EngineWitness.KeyHash.hashStep then
      for (caller, parts) in [
          (n, [``ISA.RV64.EngineWitness.KeyHash.hashStepIn,
            ``ISA.RV64.EngineWitness.KeyHash.stock]),
          (``ISA.RV64.EngineWitness.KeyHash.hashStepIn,
            [``ISA.RV64.EngineWitness.KeyHash.hashPublishedIn,
            ``ISA.RV64.EngineWitness.KeyHash.ShaAt.origin,
            ``ISA.RV64.EngineWitness.KeyHash.PlacedHash.higher,
            ``ISA.RV64.EngineWitness.KeyHash.PlacedHash.toStep]),
          (``ISA.RV64.EngineWitness.KeyHash.PlacedHash.toStep, [
            ``ISA.RV64.EngineWitness.KeyHash.PlacedHash.leave,
            ``ISA.RV64.EngineWitness.KeyHash.HashKept.step,
            ``ISA.RV64.EngineWitness.KeyHash.HashReturns.after,
            ``ISA.RV64.EngineWitness.DigestLayout.imageIn]),
          (``ISA.RV64.EngineWitness.KeyHash.ShaAt.origin,
            [``ISA.RV64.Execute.HashRequest.keep,
            ``ISA.RV64.EngineWitness.KeyHash.DigestCall.keep, ``ISA.RV64.Execute.shaStores_framed]),
          (``ISA.RV64.EngineWitness.KeyHash.PlacedHash.higher,
            [``ISA.RV64.EngineWitness.KeyHash.HashKept.stack,
            ``ISA.RV64.EngineWitness.KeyHash.HashKept.method,
            ``ISA.RV64.EngineWitness.KeyHash.AfterRipemd.frame,
            ``ISA.RV64.EngineWitness.KeyHash.AfterHash.frame,
            ``ISA.RV64.EngineWitness.KeyHash.HashUpdate.higher]),
          (``ISA.RV64.EngineWitness.KeyHash.HashUpdate.higher,
            [``ISA.RV64.EngineWitness.KeyHash.HashUpdate.keep]),
          (``ISA.RV64.EngineWitness.KeyHash.PlacedHash.leave,
            [``ISA.RV64.Execute.leaveHashHandler, ``ISA.RV64.Execute.leaveHashDispatch,
            ``ISA.RV64.Execute.leaveOpcode]),
          (``ISA.RV64.EngineWitness.KeyHash.HashKept.step,
            [``ISA.RV64.EngineWitness.KeyHash.HashKept.read, ``ISA.RV64.Execute.AtHash.links]),
          (``ISA.RV64.EngineWitness.KeyHash.HashReturns.after,
            [``ISA.RV64.EngineWitness.KeyHash.HashKept.read,
            ``ISA.RV64.Execute.AtHash.input, ``ISA.RV64.Execute.AtHash.current])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.RV64.NewEngine.returns_unlessHash, ``ISA.RV64.Execute.executePairDupHolding,
          ``ISA.RV64.Execute.invokeRipemd, ``ISA.RV64.Execute.invokeWrite,
            ``ISA.RV64.Execute.invokeSum, ``ISA.ShaReply.digest,
          ``ISA.Ripemd.Buffered.digest, ``ISA.RV64.Execute.storeHash,
            ``ISA.RV64.checked_of_decodeAt,
          ``BtcLean.Hash160.hash160] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.RV64.EngineWitness.KeyHash.hashPublished then
      for (caller, parts) in [
          (n, [``ISA.RV64.EngineWitness.KeyHash.hashPublishedIn,
            ``ISA.RV64.EngineWitness.KeyHash.stock]),
          (``ISA.RV64.EngineWitness.KeyHash.hashPublishedIn,
            [``ISA.RV64.EngineWitness.KeyHash.hashReturnedIn,
            ``ISA.RV64.EngineWitness.KeyHash.AfterHash.place,
            ``ISA.RV64.EngineWitness.KeyHash.HashUpdate.stack,
            ``ISA.RV64.EngineWitness.DigestLayout.setupIn]),
          (``ISA.RV64.EngineWitness.KeyHash.AfterHash.place,
            [``ISA.RV64.Execute.fillHashObject, ``ISA.RV64.Execute.hashRoom,
            ``ISA.RV64.Execute.storeHash,
            ``ISA.RV64.EngineWitness.KeyHash.AfterHash.head]),
          (``ISA.RV64.EngineWitness.KeyHash.HashUpdate.stack,
            [``ISA.RV64.EngineWitness.KeyHash.HashUpdate.fields,
            ``ISA.RV64.EngineWitness.KeyHash.HashUpdate.digest,
            ``ISA.RV64.EngineWitness.KeyHash.HashUpdate.slots,
            ``ISA.RV64.EngineWitness.KeyHash.HashUpdate.kept, ``ISA.RV64.Execute.PushItem.keep]),
          (``ISA.RV64.EngineWitness.KeyHash.HashUpdate.keep, [``ISA.StackPush.read]),
          (``ISA.RV64.EngineWitness.KeyHash.HashUpdate.slots, [``ISA.StackPush.previous]),
          (``ISA.RV64.EngineWitness.KeyHash.HashUpdate.fields, [``ISA.StackPush.fields]),
          (``ISA.RV64.EngineWitness.KeyHash.HashUpdate.digest, [``ISA.StackPush.framed,
            ``BtcLean.Hash160.hash160_length]),
          (``ISA.RV64.Execute.storeHash, [``ISA.RV64.Execute.slotAddress,
            ``ISA.StackPush.write])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      unless (deps ``ISA.RV64.Execute.fillHashObject).contains ``ISA.RV64.Execute.transferByte do
        throwError "{n} omits the linked digest transfer"
      for part in [``ISA.RV64.NewEngine.returns_unlessHash, ``ISA.RV64.Execute.executePairDupHolding,
          ``ISA.RV64.Execute.invokeRipemd, ``ISA.RV64.Execute.invokeWrite,
            ``ISA.RV64.Execute.invokeSum, ``ISA.ShaReply.digest,
          ``ISA.Ripemd.Buffered.digest, ``ISA.SpendImages.btcdRV64OpcodeHash160,
          ``ISA.RV64.checked_of_decodeAt, ``BtcLean.Hash160.hash160] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.RV64.EngineWitness.KeyHash.hashReturned then
      for (caller, parts) in [
          (n, [``ISA.RV64.EngineWitness.KeyHash.hashReturnedIn,
            ``ISA.RV64.EngineWitness.KeyHash.stock]),
          (``ISA.RV64.EngineWitness.KeyHash.hashReturnedIn,
            [``ISA.RV64.EngineWitness.KeyHash.ripemdSumReplyIn,
            ``ISA.RV64.EngineWitness.KeyHash.AfterSum.links,
            ``ISA.RV64.EngineWitness.KeyHash.AfterSum.leave,
            ``ISA.RV64.EngineWitness.KeyHash.AfterRipemd.leave,
            ``ISA.RV64.EngineWitness.DigestLayout.codeIn]),
          (``ISA.RV64.EngineWitness.KeyHash.AfterSum.links,
            [``ISA.RV64.EngineWitness.KeyHash.ShaAt.links,
            ``ISA.RV64.EngineWitness.KeyHash.HashLinks.below]),
          (``ISA.RV64.EngineWitness.KeyHash.ShaAt.links,
            [``ISA.RV64.EngineWitness.KeyHash.HashAt.links]),
          (``ISA.RV64.EngineWitness.KeyHash.HashAt.links,
            [``ISA.RV64.Execute.HashRequest.saved,
            ``ISA.RV64.EngineWitness.KeyHash.zeroDigest_outside]),
          (``ISA.RV64.EngineWitness.KeyHash.AfterSum.leave,
            [``ISA.RV64.Execute.returnRipemd,
            ``ISA.RV64.EngineWitness.KeyHash.HashLive.afterStack]),
          (``ISA.RV64.EngineWitness.KeyHash.AfterRipemd.leave, [``ISA.RV64.Execute.returnHash,
            ``ISA.RV64.EngineWitness.KeyHash.HashLinks.after, ``BtcLean.Hash160.hash160_length]),
          (``ISA.RV64.Execute.returnRipemd, [``ISA.RV64.Execute.ripemdCopy,
            ``ISA.RV64.Execute.ripemdLeave]),
          (``ISA.RV64.Execute.returnHash, [``ISA.RV64.Execute.hashCopies,
            ``ISA.RV64.Execute.hashLeave]),
          (``ISA.RV64.Execute.hashCopies, [``ISA.RV64.Execute.hashLocalCopy,
            ``ISA.RV64.Execute.hashReturnCopy]),
          (``ISA.RV64.Execute.transferByte, [``ISA.RV64.Execute.signedStore,
            ``ISA.Core.Copy.Prefix.advance])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for copy in [``ISA.RV64.Execute.ripemdEight, ``ISA.RV64.Execute.ripemdCopy,
          ``ISA.RV64.Execute.hashLocalCopy, ``ISA.RV64.Execute.hashReturnCopy] do
        unless (deps copy).contains ``ISA.RV64.Execute.transferByte do
          throwError "{copy} omits the checked byte transfer"
      for part in [``ISA.RV64.NewEngine.returns_unlessHash, ``ISA.RV64.Execute.executePairDupHolding,
          ``ISA.RV64.Execute.invokeRipemd, ``ISA.RV64.Execute.invokeWrite,
          ``ISA.RV64.Execute.invokeSum, ``ISA.ShaReply.digest, ``ISA.Ripemd.Buffered.digest,
          ``ISA.RV64.checked_of_decodeAt, ``BtcLean.Hash160.hash160] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.RV64.EngineWitness.KeyHash.ripemdSumReply then
      for (caller, parts) in [
          (n, [``ISA.RV64.EngineWitness.KeyHash.ripemdSumReplyIn,
            ``ISA.RV64.EngineWitness.KeyHash.stock]),
          (``ISA.RV64.EngineWitness.KeyHash.ripemdSumReplyIn,
            [``ISA.RV64.EngineWitness.KeyHash.ripemdSumEntryIn,
            ``ISA.RV64.EngineWitness.KeyHash.SumAt.finish]),
          (``ISA.RV64.EngineWitness.KeyHash.ripemdSumEntryIn,
            [``ISA.RV64.EngineWitness.KeyHash.ripemdWriteReplyIn,
            ``ISA.RV64.EngineWitness.KeyHash.AfterWrite.toSum]),
          (``ISA.RV64.EngineWitness.KeyHash.AfterWrite.toSum,
            [``ISA.RV64.EngineWitness.KeyHash.AfterWrite.invoke,
            ``ISA.RV64.EngineWitness.KeyHash.RipemdLive.after,
            ``ISA.RV64.EngineWitness.KeyHash.SumCall.request]),
          (``ISA.RV64.EngineWitness.KeyHash.AfterWrite.invoke,
            [``ISA.RV64.Execute.invokeSum, ``ISA.RV64.Execute.shaClearBytes_framed,
              ``ISA.Ripemd.Buffered.after]),
          (``ISA.RV64.EngineWitness.KeyHash.SumAt.finish,
            [``ISA.RV64.EngineWitness.KeyHash.SumCall.reply,
            ``ISA.RV64.EngineWitness.KeyHash.SumCall.frame,
            ``ISA.RV64.EngineWitness.KeyHash.SumCall.linkAfter,
            ``ISA.RV64.EngineWitness.KeyHash.SumCall.spills,
            ``ISA.RV64.EngineWitness.KeyHash.SumCall.digest,
            ``ISA.RV64.EngineWitness.KeyHash.methodReturn_abi,
            ``ISA.RV64.EngineWitness.KeyHash.RipemdLive.after]),
          (``ISA.RV64.EngineWitness.KeyHash.SumCall.digest, [``ISA.Ripemd.Buffered.digest,
            ``ISA.RV64.EngineWitness.KeyHash.methodHeap_frame]),
          (``ISA.RV64.EngineWitness.KeyHash.SumCall.linkAfter,
            [``ISA.RV64.EngineWitness.KeyHash.methodHeap_keep, ``ISA.Ripemd.sum_framed]),
          (``ISA.RV64.EngineWitness.KeyHash.SumCall.spills,
            [``ISA.RV64.EngineWitness.KeyHash.methodHeap_spills]),
          (``ISA.RV64.EngineWitness.KeyHash.sumReply,
            [``ISA.RV64.EngineWitness.KeyHash.sumEffect,
            ``ISA.RV64.EngineWitness.KeyHash.methodReturn]),
          (``ISA.RV64.EngineWitness.KeyHash.sumEffect, [``ISA.Ripemd.sum,
            ``ISA.RV64.EngineWitness.KeyHash.methodHeap])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.RV64.NewEngine.returns_unlessHash, ``ISA.RV64.Execute.executePairDupHolding,
          ``ISA.RV64.Execute.invokeRipemd, ``ISA.RV64.Execute.invokeWrite,
          ``ISA.ShaReply.digest, ``ISA.SpendImages.btcdRV64RipemdSum,
          ``ISA.RV64.checked_of_decodeAt, ``BtcLean.Ripemd160.ripemd160] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.RV64.EngineWitness.KeyHash.ripemdWriteReply then
      for (caller, parts) in [
          (n, [``ISA.RV64.EngineWitness.KeyHash.ripemdWriteReplyIn,
            ``ISA.RV64.EngineWitness.KeyHash.stock]),
          (``ISA.RV64.EngineWitness.KeyHash.ripemdWriteReplyIn,
            [``ISA.RV64.EngineWitness.KeyHash.ripemdWriteEntryIn,
            ``ISA.RV64.EngineWitness.KeyHash.WriteAt.finish]),
          (``ISA.RV64.EngineWitness.KeyHash.WriteAt.finish,
            [``ISA.RV64.EngineWitness.KeyHash.WriteAt.request,
            ``ISA.RV64.EngineWitness.KeyHash.WriteCall.reply,
            ``ISA.RV64.EngineWitness.KeyHash.WriteCall.frame,
            ``ISA.RV64.EngineWitness.KeyHash.WriteCall.linkAfter,
            ``ISA.RV64.EngineWitness.KeyHash.WriteCall.spills,
            ``ISA.RV64.EngineWitness.KeyHash.WriteCall.buffered,
            ``ISA.RV64.EngineWitness.KeyHash.methodReturn_abi,
            ``ISA.RV64.EngineWitness.KeyHash.WriteAt.savedState,
            ``ISA.RV64.EngineWitness.KeyHash.RipemdLive.after]),
          (``ISA.RV64.EngineWitness.KeyHash.WriteCall.buffered, [``ISA.Ripemd.Initial.write,
            ``ISA.Ripemd.Buffered.after, ``ISA.RV64.EngineWitness.KeyHash.methodHeap_frame]),
          (``ISA.RV64.EngineWitness.KeyHash.WriteCall.linkAfter,
            [``ISA.RV64.EngineWitness.KeyHash.methodHeap_keep, ``ISA.Ripemd.write_framed]),
          (``ISA.RV64.EngineWitness.KeyHash.WriteCall.spills,
            [``ISA.RV64.EngineWitness.KeyHash.methodHeap_spills]),
          (``ISA.RV64.EngineWitness.KeyHash.RipemdLive.after,
            [``ISA.RV64.EngineWitness.KeyHash.HashLive.afterStack,
            ``ISA.RV64.EngineWitness.KeyHash.RipemdCode.after]),
          (``ISA.RV64.EngineWitness.KeyHash.writeReply,
            [``ISA.RV64.EngineWitness.KeyHash.writeEffect,
            ``ISA.RV64.EngineWitness.KeyHash.methodReturn]),
          (``ISA.RV64.EngineWitness.KeyHash.writeEffect, [``ISA.Ripemd.write,
            ``ISA.RV64.EngineWitness.KeyHash.methodHeap])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.RV64.NewEngine.returns_unlessHash, ``ISA.RV64.Execute.executePairDupHolding,
          ``ISA.RV64.Execute.invokeRipemd, ``ISA.RV64.Execute.invokeWrite,
          ``ISA.ShaReply.digest, ``ISA.SpendImages.btcdRV64RipemdWrite,
          ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.RV64.EngineWitness.KeyHash.ripemdWriteEntry then
      for (caller, parts) in [
          (n, [``ISA.RV64.EngineWitness.KeyHash.ripemdWriteEntryIn,
            ``ISA.RV64.EngineWitness.KeyHash.stock]),
          (``ISA.RV64.EngineWitness.KeyHash.ripemdWriteEntryIn,
            [``ISA.RV64.EngineWitness.KeyHash.ripemdIn,
            ``ISA.RV64.EngineWitness.KeyHash.RipemdAt.toWrite]),
          (``ISA.RV64.EngineWitness.KeyHash.RipemdAt.toWrite,
            [``ISA.RV64.EngineWitness.KeyHash.RipemdAt.invoke,
              ``ISA.RV64.EngineWitness.KeyHash.HashLive.afterStack,
              ``ISA.RV64.EngineWitness.KeyHash.RipemdCode.after]),
          (``ISA.RV64.EngineWitness.KeyHash.RipemdAt.invoke, [``ISA.RV64.Execute.invokeWrite,
            ``ISA.RV64.Execute.beforeWrite_saved, ``ISA.RV64.Execute.beforeWrite_framed]),
          (``ISA.RV64.Execute.invokeWrite, [``ISA.RV64.Execute.ripemdEnter,
            ``ISA.RV64.Execute.ripemdClear, ``ISA.RV64.Execute.ripemdBuffer,
            ``ISA.RV64.Execute.ripemdWrite, ``ISA.RV64.Execute.ripemdInitial]),
          (``ISA.RV64.EngineWitness.KeyHash.WriteCall.words,
            [``ISA.Ripemd.StateAt.words, ``BtcLean.Ripemd160.initialHash])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.RV64.NewEngine.returns_unlessHash, ``ISA.RV64.Execute.executePairDupHolding,
          ``ISA.RV64.Execute.invokeRipemd, ``ISA.ShaReply.digest, ``ISA.RV64.Execute.ripemdStore,
          ``ISA.RV64.Execute.ripemdSpills_framed, ``ISA.RV64.Execute.clearReceiver_framed,
          ``ISA.RV64.Execute.ripemdInit_framed, ``ISA.SpendImages.btcdRV64Ripemd160,
          ``ISA.SpendImages.btcdRV64RipemdWrite, ``ISA.Ripemd.Initial,
          ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.RV64.EngineWitness.KeyHash.ripemd then
      for (caller, parts) in [
          (n, [``ISA.RV64.EngineWitness.KeyHash.ripemdIn,
            ``ISA.RV64.EngineWitness.KeyHash.stock]),
          (``ISA.RV64.EngineWitness.KeyHash.ripemdIn,
            [``ISA.RV64.EngineWitness.KeyHash.sha256ReplyIn,
            ``ISA.RV64.EngineWitness.KeyHash.ripemdCodeIn,
            ``ISA.RV64.EngineWitness.KeyHash.AfterSha.arrive,
            ``ISA.RV64.EngineWitness.DigestLayout.guardIn]),
          (``ISA.RV64.EngineWitness.KeyHash.AfterSha.arrive,
            [``ISA.RV64.EngineWitness.KeyHash.AfterSha.invoke,
              ``ISA.RV64.EngineWitness.KeyHash.HashLive.afterStack,
              ``ISA.RV64.EngineWitness.KeyHash.RipemdCode.after]),
          (``ISA.RV64.EngineWitness.KeyHash.AfterSha.invoke, [``ISA.RV64.Execute.invokeRipemd]),
          (``ISA.RV64.Execute.invokeRipemd, [``ISA.RV64.Execute.ripemdLoop]),
          (``ISA.RV64.Execute.ripemdLoop,
            [``ISA.Core.Copy.run, ``ISA.RV64.Execute.CopyPoint.advance]),
          (``ISA.RV64.Execute.CopyPoint.advance, [``ISA.RV64.Execute.ripemdEight,
            ``ISA.RV64.Execute.appendEight, ``ISA.RV64.Execute.ripemdNext])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.RV64.NewEngine.returns_unlessHash, ``ISA.RV64.Execute.executePairDupHolding,
          ``ISA.RV64.Execute.invokeSha, ``ISA.ShaReply.digest, ``ISA.RV64.Execute.signedStore,
          ``ISA.Core.Copy.Prefix.advance, ``ISA.SpendImages.btcdRV64Hash160,
          ``ISA.SpendImages.btcdRV64Ripemd160, ``ISA.SpendImages.btcdRV64RipemdWrite,
          ``ISA.SpendImages.btcdRV64RipemdSum, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.RV64.EngineWitness.KeyHash.sha256Reply then
      for (caller, parts) in [
          (n, [``ISA.RV64.EngineWitness.KeyHash.sha256ReplyIn,
            ``ISA.RV64.EngineWitness.KeyHash.stock]),
          (``ISA.RV64.EngineWitness.KeyHash.sha256ReplyIn,
            [``ISA.RV64.EngineWitness.KeyHash.sha256In,
            ``ISA.RV64.EngineWitness.KeyHash.ShaAt.request,
            ``ISA.RV64.EngineWitness.KeyHash.ShaRequest.serve,
            ``ISA.RV64.EngineWitness.KeyHash.ShaAt.finish]),
          (``ISA.RV64.EngineWitness.KeyHash.ShaAt.finish,
            [``ISA.RV64.EngineWitness.KeyHash.ShaAt.answer,
              ``ISA.RV64.EngineWitness.KeyHash.HashLive.afterStack]),
          (``ISA.RV64.EngineWitness.KeyHash.ShaAt.answer,
            [``ISA.RV64.EngineWitness.KeyHash.ShaReturned.keep,
              ``ISA.RV64.EngineWitness.KeyHash.ShaReturned.frame,
              ``ISA.RV64.EngineWitness.KeyHash.ShaAt.digest]),
          (``ISA.RV64.EngineWitness.KeyHash.ShaAt.digest, [``ISA.ShaReply.digest]),
          (``ISA.RV64.EngineWitness.KeyHash.ShaRequest.serve,
            [``ISA.RV64.EngineWitness.KeyHash.ShaRequest.reply,
              ``ISA.RV64.EngineWitness.KeyHash.shaMemory_scratch,
              ``ISA.RV64.EngineWitness.KeyHash.shaArgs_framed]),
          (``ISA.RV64.EngineWitness.KeyHash.shaReply,
            [``ISA.RV64.EngineWitness.KeyHash.shaMemory, ``ISA.RV64.EngineWitness.resume]),
          (``ISA.RV64.EngineWitness.KeyHash.shaOutput, [``ISA.ShaReply.write])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.RV64.EngineWitness.KeyHash.shaArgs, ``ISA.ShaReply.framed,
          ``ISA.ShaReply.reads, ``ISA.ShaReply.argument, ``BtcLean.Sha256.sha256,
          ``ISA.RV64.Execute.invokeSha, ``ISA.RV64.Execute.hashInvoke,
          ``ISA.RV64.Execute.shaJump, ``ISA.SpendImages.btcdRV64Sha256,
          ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.RV64.EngineWitness.KeyHash.sha256 then
      for (caller, parts) in [
          (n, [``ISA.RV64.EngineWitness.KeyHash.sha256In,
            ``ISA.RV64.EngineWitness.KeyHash.stock]),
          (``ISA.RV64.EngineWitness.KeyHash.sha256In,
            [``ISA.RV64.EngineWitness.KeyHash.hashIn, ``ISA.RV64.EngineWitness.KeyHash.HashAt.sha,
            ``ISA.RV64.EngineWitness.DigestLayout.guardIn,
            ``ISA.RV64.EngineWitness.DigestLayout.codeIn]),
          (``ISA.RV64.EngineWitness.KeyHash.HashAt.sha,
            [``ISA.RV64.EngineWitness.KeyHash.HashAt.shaFramed]),
          (``ISA.RV64.EngineWitness.KeyHash.HashAt.shaFramed,
            [``ISA.RV64.EngineWitness.KeyHash.HashAt.toSha,
              ``ISA.RV64.EngineWitness.KeyHash.HashAt.views,
              ``ISA.RV64.EngineWitness.KeyHash.HashLive.after, ``ISA.RV64.Execute.shaStores_framed,
              ``ISA.RV64.NewEngine.Loaded.after]),
          (``ISA.RV64.EngineWitness.KeyHash.HashAt.toSha,
            [``ISA.RV64.Execute.invokeSha, ``ISA.RV64.Execute.shaStores_saved,
              ``ISA.RV64.Execute.shaStores_zero]),
          (``ISA.RV64.EngineWitness.KeyHash.HashLive.after,
            [``ISA.RV64.EngineWitness.KeyHash.HashLive.afterStack]),
          (``ISA.RV64.EngineWitness.KeyHash.HashLive.afterStack,
            [``ISA.RV64.Execute.PushItem.keep, ``ISA.RV64.NewEngine.Loaded.after]),
          (``ISA.RV64.Execute.invokeSha, [``ISA.RV64.Execute.shaEnter,
            ``ISA.RV64.Execute.shaClear, ``ISA.RV64.Execute.shaJump,
            ``ISA.RV64.CheckedTrace.mapped]),
          (``ISA.RV64.Execute.shaStores_framed,
            [``ISA.RV64.Execute.shaSpills_framed, ``ISA.RV64.Execute.shaClearBytes_framed])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.RV64.NewEngine.returns_unlessHash, ``ISA.RV64.Execute.executePairDupHolding,
          ``ISA.RV64.Execute.hashPop, ``ISA.RV64.Execute.hashAllocate, ``ISA.DigestInfo.rv64,
          ``ISA.RV64.EngineWitness.KeyHash.digestReply, ``ISA.RV64.Execute.hashInvoke,
          ``ISA.SpendImages.btcdRV64Hash160, ``ISA.SpendImages.btcdRV64Sha256,
          ``ISA.SpendImages.btcdRV64Sha256Trampoline,
          ``ISA.RV64.checked_arrives_block, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.RV64.EngineWitness.KeyHash.hash then
      for (caller, parts) in [
          (n, [``ISA.RV64.EngineWitness.KeyHash.hashIn,
            ``ISA.RV64.EngineWitness.KeyHash.stock]),
          (``ISA.RV64.EngineWitness.KeyHash.stock,
            [``ISA.RV64.EngineWitness.DigestLayout.ordered,
            ``ISA.RV64.EngineWitness.Segment.Installed.stock]),
          (``ISA.RV64.EngineWitness.DigestLayout.ordered,
            [``ISA.RV64.EngineWitness.DigestLayout.fits]),
          (``ISA.RV64.EngineWitness.DigestLayout.entryIn, [``ISA.Spend.SplitFixture.entryIn]),
          (``ISA.RV64.EngineWitness.KeyHash.hashIn,
            [``ISA.RV64.EngineWitness.KeyHash.hashHolding]),
          (``ISA.RV64.EngineWitness.KeyHash.hashHolding,
            [``ISA.RV64.EngineWitness.KeyHash.reachDigestHolding,
            ``ISA.RV64.EngineWitness.DigestLayout.digestIn,
            ``ISA.RV64.EngineWitness.DigestLayout.codeIn,
            ``ISA.RV64.EngineWitness.KeyHash.AtRequest.typed,
            ``ISA.RV64.EngineWitness.KeyHash.AtRequest.invokeHash,
            ``ISA.RV64.EngineWitness.KeyHash.AtRequest.keeps,
            ``ISA.RV64.EngineWitness.KeyHash.AtRequest.priorSlots,
            ``ISA.RV64.EngineWitness.KeyHash.DigestCall.kept,
            ``ISA.RV64.EngineWitness.KeyHash.DigestCall.slots,
            ``ISA.RV64.EngineWitness.KeyHash.DigestCall.saved,
            ``ISA.RV64.EngineWitness.KeyHash.DigestCall.zeroed,
            ``ISA.RV64.EngineWitness.KeyHash.DigestCall.engine,
            ``ISA.RV64.Execute.HashRequest.head, ``ISA.RV64.Execute.PushItem.keep]),
          (``ISA.RV64.EngineWitness.KeyHash.reachDigestIn,
            [``ISA.RV64.EngineWitness.KeyHash.reachDigestHolding]),
          (``ISA.RV64.EngineWitness.KeyHash.reachDigestHolding,
            [``ISA.RV64.EngineWitness.DigestLayout.entryIn,
              ``ISA.RV64.EngineWitness.DigestLayout.setupIn,
              ``ISA.RV64.EngineWitness.KeyHash.reachOnHolding, ``ISA.RV64.EngineWitness.KeyHash.toHashAt,
              ``ISA.RV64.EngineWitness.KeyHash.HashRunAt.request]),
          (``ISA.RV64.EngineWitness.KeyHash.AtRequest.typed, [``ISA.DigestInfo.rv64]),
          (``ISA.RV64.EngineWitness.KeyHash.AtRequest.invokeHash,
            [``ISA.RV64.EngineWitness.KeyHash.digestRuntime, ``ISA.RV64.Execute.HashRequest.saved,
              ``ISA.RV64.Execute.hashInvoke]),
          (``ISA.RV64.EngineWitness.KeyHash.digestRuntime,
            [``ISA.RV64.EngineWitness.KeyHash.digestResumes,
              ``ISA.RV64.EngineWitness.KeyHash.digestSpace]),
          (``ISA.RV64.EngineWitness.KeyHash.DigestCall.zeroed,
            [``ISA.RV64.EngineWitness.KeyHash.zeroDigest_at])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.Spend.SplitFixture.entryIn, ``ISA.Spend.SplitFixture.unlockingIn,
          ``ISA.Spend.SplitFixture.lockingIn, ``ISA.RV64.NewEngine.returns_unlessHash,
          ``ISA.RV64.Execute.executePairDupHolding, ``ISA.RV64.Execute.PushReady.hash,
          ``ISA.RV64.Execute.hashEnter, ``ISA.RV64.Execute.nipTop, ``ISA.RV64.Execute.hashAllocate,
          ``ISA.RV64.EngineWitness.KeyHash.digestReply, ``ISA.RV64.EngineWitness.KeyHash.zeroDigest,
          ``ISA.SpendImages.btcdRV64DigestType, ``ISA.SpendImages.btcdRV64ByteType,
          ``ISA.SpendImages.btcdRV64Hash160, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} omits {part}"
      for part in [``ISA.RV64.EngineWitness.KeyHash.request,
          ``ISA.RV64.EngineWitness.KeyHash.mapped] do
        if used.contains part then throwError "{n} reused the caller without the hash helper"
    if n == ``ISA.RV64.EngineWitness.KeyHash.request then
      for (caller, parts) in [
          (n, [``ISA.RV64.EngineWitness.KeyHash.mapped,
            ``ISA.RV64.EngineWitness.HashLayout.setup, ``ISA.RV64.EngineWitness.HashLayout.reload,
            ``ISA.RV64.EngineWitness.HashLayout.handler, ``ISA.RV64.EngineWitness.HashLayout.guard,
            ``ISA.RV64.EngineWitness.KeyHash.HashRunAt.request,
            ``ISA.RV64.EngineWitness.KeyHash.AtRequest.keeps,
            ``ISA.RV64.EngineWitness.KeyHash.AtRequest.priorSlots,
            ``ISA.RV64.Execute.HashRequest.trace, ``ISA.RV64.Execute.HashRequest.head,
            ``ISA.RV64.Execute.HashRequest.saved, ``ISA.RV64.Execute.HashRequest.keep,
            ``ISA.RV64.Execute.PushItem.keep, ``ISA.RV64.NewEngine.Loaded.after,
            ``ISA.Spend.PushSequence.bounds]),
          (``ISA.RV64.EngineWitness.KeyHash.HashRunAt.request,
            [``ISA.RV64.EngineWitness.KeyHash.hashFrame, ``ISA.RV64.NewEngine.Loaded.after,
              ``ISA.RV64.Execute.hashPop, ``ISA.RV64.Execute.hashRequest]),
          (``ISA.RV64.EngineWitness.KeyHash.AtRequest.keeps, [``ISA.RV64.Execute.HashRequest.keep]),
          (``ISA.RV64.EngineWitness.KeyHash.AtRequest.priorSlots,
            [``ISA.RV64.Execute.HashRequest.slots]),
          (``ISA.RV64.Execute.hashRequest, [``ISA.RV64.Execute.hashAllocate]),
          (``ISA.RV64.Execute.hashPop, [``ISA.RV64.Execute.hashEnter,
            ``ISA.RV64.Execute.hashSpills_framed, ``ISA.RV64.Execute.nipTop]),
          (``ISA.RV64.Execute.nipTop, [``ISA.RV64.Execute.nipEntry, ``ISA.RV64.Execute.nipIndexAt,
            ``ISA.RV64.Execute.nipLoadAt, ``ISA.RV64.Execute.leaveNip])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.RV64.NewEngine.returns_unlessHash, ``ISA.RV64.Execute.executePairDupHolding,
          ``ISA.RV64.Execute.PushReady.hash, ``ISA.RV64.Execute.selectHash,
          ``ISA.SpendImages.btcdRV64OpcodeHash160, ``ISA.SpendImages.btcdRV64NipN,
          ``ISA.SpendImages.btcdRV64NewObjectTrampoline, ``ISA.SpendImages.btcdRV64NewObject,
          ``ISA.RV64.checked_arrives_block, ``ISA.RV64.returns_block,
          ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.RV64.EngineWitness.KeyHash.mapped then
      for (caller, parts) in [
          (n, [``ISA.RV64.EngineWitness.HashLayout.ordered,
            ``ISA.RV64.EngineWitness.HashLayout.entry, ``ISA.RV64.EngineWitness.HashLayout.setup,
            ``ISA.RV64.EngineWitness.HashLayout.guard, ``ISA.RV64.EngineWitness.HashLayout.image,
            ``ISA.RV64.EngineWitness.HashLayout.reload, ``ISA.RV64.EngineWitness.HashLayout.handler,
            ``ISA.RV64.EngineWitness.DupLayout.helper, ``ISA.RV64.EngineWitness.Split.parsed,
            ``ISA.Spend.SplitFixture.unlocking, ``ISA.Spend.SplitFixture.locking,
            ``ISA.Spend.PushSequence.pairLength, ``ISA.Spend.keyHashEncoding,
            ``ISA.Spend.keyHashLength, ``ISA.Spend.keyHashParses,
            ``ISA.RV64.EngineWitness.KeyHash.reachOn, ``ISA.RV64.EngineWitness.KeyHash.toHash,
            ``ISA.RV64.EngineWitness.KeyHash.HashRunAt.handler]),
          (``ISA.RV64.EngineWitness.HashLayout.handler, [``ISA.RV64.EngineWitness.Segment.mapped]),
          (``ISA.RV64.EngineWitness.KeyHash.HashRunAt.handler,
            [``ISA.RV64.NewEngine.Loaded.after])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.Spend.SplitFixture.entry, ``ISA.RV64.NewEngine.returns_unlessHash,
          ``ISA.RV64.Execute.executePairDupHolding, ``ISA.RV64.Execute.PushReady.hash,
          ``ISA.RV64.Next.checked_readSlice, ``ISA.RV64.Execute.upperOpcode,
          ``ISA.RV64.Execute.selectHash, ``ISA.SpendImages.btcdRV64OpcodeHash160,
          ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} omits {part}"
      for part in [``ISA.RV64.EngineWitness.KeyHash.dispatch,
          ``ISA.RV64.EngineWitness.KeyHash.reach] do
        if used.contains part then throwError "{n} unexpectedly uses {part}"
    if n == ``ISA.RV64.EngineWitness.KeyHash.dispatch then
      for (caller, parts) in [
          (n, [``ISA.RV64.EngineWitness.KeyHash.reach, ``ISA.RV64.EngineWitness.KeyHash.toHash,
            ``ISA.RV64.EngineWitness.DupLayout.setup, ``ISA.RV64.EngineWitness.DupLayout.image,
            ``ISA.RV64.EngineWitness.DupLayout.reload, ``ISA.Spend.SplitFixture.locking]),
          (``ISA.RV64.EngineWitness.KeyHash.toHash,
            [``ISA.RV64.EngineWitness.KeyHash.toHashAt]),
          (``ISA.RV64.EngineWitness.KeyHash.toHashAt, [``ISA.RV64.Execute.PushReady.hash,
            ``ISA.RV64.Execute.PushItem.keep, ``ISA.RV64.Execute.PushControl.trans]),
          (``ISA.RV64.Execute.PushReady.readHandler, [``ISA.RV64.Execute.readStepOfRead]),
          (``ISA.RV64.Execute.PushReady.hash, [``ISA.RV64.Execute.PushReady.readHandler,
            ``ISA.RV64.Execute.ReadPath.hash, ``ISA.RV64.Execute.ReadPath.atHash]),
          (``ISA.RV64.Execute.ReadPath.hash,
            [``ISA.RV64.Execute.ReadPath.charge, ``ISA.RV64.Execute.CountedDispatch.hash]),
          (``ISA.RV64.Execute.CountedDispatch.hash, [``ISA.RV64.Execute.selectHash,
            ``ISA.RV64.Execute.CountedDispatch.enterHandler]),
          (``ISA.RV64.Execute.CountedDispatch.enterHandler, [``ISA.RV64.Execute.dispatchEntry,
            ``ISA.RV64.Execute.dispatchStores_framed]),
          (``ISA.RV64.Execute.ReadPath.atHash, [``ISA.RV64.Execute.ReadPath.handlerFrame]),
          (``ISA.RV64.Execute.ReadPath.handlerFrame, [``ISA.RV64.Execute.hashMemory_links,
            ``ISA.RV64.Execute.hashMemory_count, ``ISA.RV64.Execute.hashMemory_saved,
            ``ISA.RV64.Execute.hashMemory_slots, ``ISA.RV64.Execute.hashMemory_live,
            ``ISA.RV64.Execute.ReadEffects.keepSlots])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.RV64.NewEngine.returns_unlessHash, ``ISA.RV64.Execute.executePairDupHolding,
          ``ISA.RV64.Execute.dupOne, ``ISA.RV64.Next.checked_readSlice,
          ``ISA.RV64.Execute.ReadCall.countedInRange, ``ISA.RV64.Execute.upperOpcode,
          ``ISA.RV64.Execute.chargeAt, ``ISA.SpendImages.btcdRV64OpcodeHash160Base,
          ``ISA.RV64.checked_arrives_block, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.RV64.EngineWitness.KeyHash.selected then
      let selected := ``ISA.RV64.EngineWitness.KeyHash.selectedBytes
      let reach := ``ISA.RV64.EngineWitness.KeyHash.reach
      for (caller, parts) in [(n, [selected]),
          (selected, [reach, ``ISA.Spend.SplitFixture.unlocking, ``ISA.Spend.SplitFixture.locking]),
          (reach, [``ISA.Spend.PushSequence.pairLength, ``ISA.Spend.keyHashEncoding,
            ``ISA.Spend.keyHashLength, ``ISA.Spend.keyHashParses,
            ``ISA.RV64.EngineWitness.DupLayout.entry, ``ISA.RV64.EngineWitness.DupLayout.setup,
            ``ISA.RV64.EngineWitness.DupLayout.image, ``ISA.RV64.EngineWitness.DupLayout.helper,
            ``ISA.RV64.EngineWitness.Split.parsed, ``ISA.RV64.EngineWitness.KeyHash.reachOn]),
          (``ISA.RV64.EngineWitness.KeyHash.reachOn,
            [``ISA.RV64.EngineWitness.KeyHash.reachOnHolding]),
          (``ISA.RV64.EngineWitness.KeyHash.reachOnHolding, [``ISA.RV64.EngineWitness.returnedPtrs,
            ``ISA.RV64.EngineWitness.conversion, ``ISA.RV64.NewEngine.returns_unlessHash,
            ``ISA.RV64.Execute.executePairDupHolding])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.Spend.SplitFixture.entry, ``ISA.Spend.SplitFixture.ordered,
          ``ISA.RV64.EngineWitness.objects, ``ISA.RV64.EngineWitness.stackAllocations,
          ``ISA.RV64.Execute.executeSwitchHolding, ``ISA.RV64.Execute.executeSwitchDupHolding,
          ``ISA.RV64.Execute.convert, ``ISA.RV64.Execute.selectLocking,
          ``ISA.RV64.Execute.PushReady.dupHolding, ``ISA.RV64.Execute.dupOne,
          ``ISA.SpendImages.btcdRV64DupN,
          ``ISA.RV64.Execute.PushAfter.resumeEffect, ``ISA.RV64.checked_of_decodeAt,
          ``ISA.RV64.returns_block] do
        unless used.contains part do throwError "{n} omits {part}"
      for part in [``ISA.RV64.EngineWitness.Dup.agrees, ``ISA.RV64.Execute.returns_dup,
          ``ISA.RV64.Execute.FirstPush.switch, ``ISA.RV64.Execute.toPopTop] do
        if used.contains part then throwError "{n} unexpectedly uses {part}"
    if n == ``ISA.RV64.EngineWitness.Dup.agrees then
      let machine := ``ISA.RV64.EngineWitness.Dup.machine
      let run := ``ISA.RV64.Execute.returns_dup
      for (caller, parts) in [(n, [machine, run, ``ISA.RV64.EngineWitness.Dup.ordered]),
          (machine, [``ISA.RV64.EngineWitness.Dup.setup, ``ISA.RV64.EngineWitness.Dup.image,
            ``ISA.RV64.EngineWitness.Dup.helper, ``ISA.RV64.EngineWitness.Dup.frame,
            ``ISA.RV64.EngineWitness.Split.callsAt, ``ISA.RV64.EngineWitness.Split.parsed,
            ``ISA.Spend.SplitFixture.unlocking, ``ISA.Spend.SplitFixture.locking]),
          (run, [``ISA.RV64.NewEngine.returns_unlessHash, ``ISA.Spend.scriptCheck_dup,
            ``ISA.RV64.Execute.executeDup]),
          (``ISA.RV64.Execute.executeDup,
            [``ISA.RV64.Execute.firstPush, ``ISA.RV64.Execute.FirstPush.switch,
             ``ISA.RV64.Execute.PushReady.dup, ``ISA.RV64.Execute.PushAfter.splitStackAt,
             ``ISA.RV64.Execute.SplitStack.returnsDup]),
          (``ISA.RV64.Execute.SplitStack.returnsDup,
            [``ISA.RV64.Execute.PushAfter.drop, ``ISA.RV64.Execute.DropAt.run,
             ``ISA.RV64.Execute.SplitStack.dropped, ``ISA.RV64.Execute.SplitStack.checkAt,
             ``ISA.RV64.Execute.SplitCondition.observeAt,
             ``ISA.RV64.Execute.PoppedStack.finish])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      let supplied := deps machine
      for part in [``ISA.Spend.SplitFixture.entry, ``ISA.Spend.SplitFixture.ordered,
          ``ISA.RV64.EngineWitness.objects, ``ISA.RV64.EngineWitness.stackAllocations,
          ``ISA.RV64.EngineWitness.returnedPtrs, ``ISA.RV64.EngineWitness.conversion,
          ``ISA.SpendImages.btcdRV64DupN] do
        unless supplied.contains part do throwError "{machine} omits {part}"
      for part in [``ISA.Spend.eval_dup, ``ISA.Spend.PushSequence.singleRead,
          ``ISA.RV64.Execute.dupOne, ``ISA.RV64.Execute.SplitStack.finished,
          ``ISA.RV64.Execute.resumeStep, ``ISA.RV64.Execute.toPopTop,
          ``ISA.RV64.checked_of_decodeAt, ``ISA.RV64.returns_block] do
        unless used.contains part do throwError "{n} omits {part}"
      for part in [``ISA.RV64.Execute.returns_splitPush, ``ISA.RV64.Execute.PushReady.splitPush,
          ``ISA.RV64.Execute.returns_pushSequence, ``ISA.RV64.EngineWitness.Split.machine] do
        if used.contains part then throwError "{n} unexpectedly uses {part}"
    if n == ``ISA.RV64.EngineWitness.Split.agrees then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      let machine := ``ISA.RV64.EngineWitness.Split.machine
      for part in [machine, ``ISA.RV64.Execute.returns_splitPush] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      let setup := (env.find? machine).get!.getUsedConstantsAsSet
      for part in [``ISA.RV64.EngineWitness.Split.calls, ``ISA.RV64.EngineWitness.Split.setup,
          ``ISA.RV64.EngineWitness.Split.image, ``ISA.RV64.EngineWitness.Split.unlocking,
          ``ISA.RV64.EngineWitness.Split.locking] do
        unless setup.contains part do throwError "{machine} missing direct edge to {part}"
      let supplied := deps machine
      for part in [``ISA.Spend.SplitFixture.entry, ``ISA.Spend.SplitFixture.unlocking,
          ``ISA.Spend.SplitFixture.locking, ``ISA.Spend.SplitFixture.ordered,
          ``ISA.RV64.EngineWitness.objects, ``ISA.RV64.EngineWitness.stackAllocations,
          ``ISA.RV64.EngineWitness.conversion, ``ISA.RV64.EngineWitness.returnedPtrs] do
        unless supplied.contains part do throwError "{machine} omits {part}"
      for part in [``ISA.Spend.scriptCheck_splitPush, ``ISA.Spend.PushSequence.singleRead,
          ``ISA.RV64.checked_of_decodeAt, ``ISA.RV64.Execute.firstPush,
          ``ISA.RV64.Execute.FirstPush.switch, ``ISA.RV64.Execute.PushReady.splitPush,
          ``ISA.RV64.Execute.SplitStack.returns, ``ISA.RV64.Execute.SplitStack.check,
          ``ISA.RV64.Execute.SplitCondition.observe, ``ISA.RV64.Execute.PoppedStack.finish] do
        unless used.contains part do throwError "{n} omits {part}"
      for part in [``ISA.RV64.Execute.returns_pushSequence,
          ``ISA.RV64.EngineWitness.Sequence.agrees] do
        if used.contains part then throwError "{n} unexpectedly uses {part}"
    if n == ``ISA.RV64.EngineWitness.Sequence.agrees then
      for part in [``ISA.RV64.EngineWitness.Sequence.machine,
          ``ISA.RV64.EngineWitness.Sequence.ordered, ``ISA.RV64.EngineWitness.Sequence.locking,
          ``ISA.RV64.EngineWitness.Sequence.calls, ``ISA.Spend.SequenceFixture.entry,
          ``ISA.Spend.SequenceFixture.script, ``ISA.Spend.SequenceFixture.slot,
          ``ISA.RV64.EngineWitness.conversion, ``ISA.RV64.checked_of_decodeAt,
          ``ISA.RV64.Execute.returns_pushSequence, ``ISA.RV64.Execute.executePushSequenceControl] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.EngineWitness.Sequence.agreesLimit then
      for part in [``ISA.RV64.EngineWitness.Sequence.machine,
          ``ISA.RV64.EngineWitness.Sequence.ordered, ``ISA.RV64.EngineWitness.Sequence.locking,
          ``ISA.RV64.EngineWitness.Sequence.calls, ``ISA.Spend.SequenceFixture.entry,
          ``ISA.Spend.SequenceFixture.script, ``ISA.Spend.SequenceFixture.slot,
          ``ISA.RV64.EngineWitness.conversion, ``ISA.RV64.checked_of_decodeAt,
          ``ISA.RV64.Execute.PushSequenceEntry.toLimit,
          ``ISA.RV64.EngineWitness.Sequence.limitMachine,
          ``ISA.RV64.Execute.returns_pushSequenceOverLimit,
          ``ISA.RV64.Execute.executePushOverLimit] do
        unless used.contains part do throwError "{n} does not include {part}"
      for part in [``ISA.RV64.Execute.returns_pushSequence,
          ``ISA.RV64.EngineWitness.Sequence.agrees] do
        if used.contains part then throwError "{n} unexpectedly uses {part}"
    if n == ``ISA.RV64.EngineWitness.Push.slots then
      for part in [``ISA.RV64.EngineWitness.Push.accepted,
          ``ISA.RV64.Execute.executePushSequence] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.EngineWitness.SequenceWit.agrees ||
        n == ``ISA.X86.EngineWitness.SequenceWit.agreesLimit then
      for part in [``ISA.X86.EngineWitness.SequenceWit.machineAbsent,
          ``ISA.X86.EngineWitness.SequenceWit.machineUnexpected,
          ``ISA.X86.EngineWitness.SequenceWit.box, ``ISA.X86.EngineWitness.SequenceWit.observed,
          ``ISA.X86.NewEngine.returns_witnessAbsent, ``ISA.X86.NewEngine.returns_unexpected,
          ``ISA.X86.BuildWitness.returns_absent, ``ISA.X86.BuildWitness.returns_unexpected,
          ``ISA.Spend.SequenceWitnessFields.observed, ``ISA.Spend.SequenceWitnessFields.script] do
        unless used.contains part do throwError "{n} omits {part}"
      for part in [``ISA.X86.Execute.returns_pushSequence,
          ``ISA.X86.Execute.returns_pushSequenceOverLimit] do
        if used.contains part then throwError "{n} unexpectedly uses {part}"
    if n == ``ISA.X86.EngineWitness.SequenceWit.agrees then
      for part in [``ISA.X86.Execute.returns_pushSequenceAbsent,
          ``ISA.X86.Execute.returns_pushSequenceUnexpected] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.EngineWitness.SequenceWit.agreesLimit then
      for part in [``ISA.X86.Execute.returns_pushLimitAbsent,
          ``ISA.X86.Execute.returns_pushLimitUnexpected] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.EngineWitness.KeyHash.hash then
      for (caller, parts) in [
          (n, [``ISA.X86.EngineWitness.DigestLayout.start,
            ``ISA.X86.EngineWitness.DigestLayout.hashes,
            ``ISA.X86.EngineWitness.KeyHash.RequestAt.invoke,
            ``ISA.X86.EngineWitness.KeyHash.RequestAt.enteredHash]),
          (``ISA.X86.EngineWitness.KeyHash.RequestAt.enteredHash,
            [``ISA.X86.EngineWitness.KeyHash.DigestCall.preserved,
            ``ISA.X86.EngineWitness.KeyHash.DigestCall.item,
            ``ISA.X86.EngineWitness.KeyHash.DigestCall.engine,
            ``ISA.X86.EngineWitness.KeyHash.zeroDigest_at]),
          (``ISA.X86.EngineWitness.DigestLayout.start, [``ISA.X86.EngineWitness.DigestLayout.entry,
            ``ISA.X86.EngineWitness.KeyHash.mappedOn,
            ``ISA.X86.EngineWitness.KeyHash.HashRunAt.allocateOn,
            ``ISA.X86.EngineWitness.KeyHash.HashRunAt.requestAt]),
          (``ISA.X86.EngineWitness.KeyHash.RequestAt.invoke,
            [``ISA.X86.EngineWitness.KeyHash.RequestAt.respondToHash,
              ``ISA.X86.EngineWitness.KeyHash.RequestAt.invokeWith]),
          (``ISA.X86.EngineWitness.KeyHash.RequestAt.invokeWith,
            [``ISA.X86.Execute.invokeHash, ``ISA.X86.Execute.HashBeforeNew.saved]),
          (``ISA.X86.EngineWitness.KeyHash.RequestAt.respondToHash,
            [``ISA.X86.EngineWitness.DigestLayout.types,
              ``ISA.X86.EngineWitness.KeyHash.RequestAt.respondWith]),
          (``ISA.X86.EngineWitness.KeyHash.RequestAt.respondWith,
            [``ISA.DigestInfo.amd64,
              ``ISA.X86.EngineWitness.KeyHash.digestResumes,
              ``ISA.X86.EngineWitness.KeyHash.digestSpace]),
          (``ISA.X86.EngineWitness.KeyHash.DigestCall.item,
            [``ISA.X86.Execute.PushItem.keep, ``ISA.X86.EngineWitness.KeyHash.DigestCall.keep]),
          (``ISA.X86.EngineWitness.KeyHash.DigestCall.keep,
            [``ISA.X86.EngineWitness.KeyHash.DigestCall.writes])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.Spend.SplitFixture.entry, ``ISA.Spend.SplitFixture.unlocking,
          ``ISA.Spend.SplitFixture.lockingIn, ``ISA.X86.NewEngine.returns_unlessHash,
          ``ISA.X86.Execute.executePairDupHolding, ``ISA.X86.Execute.callHash160,
          ``ISA.X86.Execute.hashPop,
          ``ISA.X86.Execute.nipTopAt, ``ISA.X86.Execute.hashAllocate,
          ``ISA.X86.EngineWitness.resume,
          ``ISA.X86.EngineWitness.KeyHash.digestReply, ``ISA.X86.EngineWitness.KeyHash.zeroDigest,
          ``ISA.SpendImages.btcdAMD64DigestType, ``ISA.SpendImages.btcdAMD64ByteType,
          ``ISA.SpendImages.btcdAMD64Hash160, ``ISA.SpendImages.btcdAMD64Sha256,
          ``ISA.X86.checked_of_decodeAt, ``ISA.X86.returns_block] do
        unless used.contains part do throwError "{n} omits {part}"
      if used.contains ``ISA.X86.EngineWitness.KeyHash.request then
        throwError "{n} reused the caller without the hash images"
    if n == ``ISA.X86.EngineWitness.KeyHash.request then
      for (caller, parts) in [
          (n, [``ISA.X86.EngineWitness.KeyHash.mapped,
            ``ISA.X86.EngineWitness.KeyHash.HashRunAt.allocate,
            ``ISA.X86.EngineWitness.KeyHash.HashRunAt.requestAt,
            ``ISA.Spend.SplitFixture.unlocking]),
          (``ISA.X86.EngineWitness.KeyHash.HashRunAt.requestAt,
            [``ISA.X86.EngineWitness.KeyHash.AtRequest.keeps,
            ``ISA.X86.EngineWitness.KeyHash.AtRequest.item,
            ``ISA.X86.Execute.HashBeforeNew.saved, ``ISA.X86.Execute.HashBeforeNew.keep,
            ``ISA.RV64.NewEngine.Loaded.after]),
          (``ISA.X86.EngineWitness.KeyHash.AtRequest.item, [``ISA.X86.Execute.PushItem.keep]),
          (``ISA.X86.EngineWitness.KeyHash.HashRunAt.allocate,
            [``ISA.X86.EngineWitness.HashLayout.reload,
              ``ISA.X86.EngineWitness.KeyHash.HashRunAt.allocateOn]),
          (``ISA.X86.EngineWitness.KeyHash.HashRunAt.allocateOn,
            [``ISA.RV64.NewEngine.Loaded.after,
              ``ISA.X86.Execute.hashPop, ``ISA.X86.Execute.HashPopped.allocate,
              ``ISA.X86.Execute.HashBeforeNew.head]),
          (``ISA.X86.Execute.HashPopped.allocate, [``ISA.X86.Execute.HashPopped.trace,
            ``ISA.X86.Execute.hashAllocate]),
          (``ISA.X86.Execute.hashPop, [``ISA.X86.Execute.hashNip,
            ``ISA.X86.Execute.hashStores_framed, ``ISA.X86.Execute.nipEntryWith,
            ``ISA.X86.Execute.leaveNipWith, ``ISA.X86.Execute.nipWith]),
          (``ISA.X86.Execute.nipWith, [``ISA.X86.Execute.nipTopAt]),
          (``ISA.X86.Execute.nipAt, [``ISA.X86.Execute.nipEntryAt, ``ISA.X86.Execute.leaveNip,
            ``ISA.X86.Execute.nipWith]),
          (``ISA.X86.Execute.nipEntryAt, [``ISA.X86.Execute.nipEntryWith]),
          (``ISA.X86.Execute.leaveNip, [``ISA.X86.Execute.leaveNipWith])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.X86.EngineWitness.KeyHash.AtRequest.keeps,
          ``ISA.X86.EngineWitness.KeyHash.AtRequest.item, ``ISA.X86.Execute.HashBeforeNew.saved,
          ``ISA.X86.Execute.HashBeforeNew.keep, ``ISA.RV64.NewEngine.Loaded.after,
          ``ISA.X86.Execute.hashPop, ``ISA.X86.Execute.HashPopped.allocate,
          ``ISA.X86.Execute.HashBeforeNew.head, ``ISA.Spend.SplitFixture.entry,
          ``ISA.X86.NewEngine.returns_unlessHash,
          ``ISA.X86.Execute.executePairDupHolding, ``ISA.X86.Execute.PushReady.hash160,
          ``ISA.X86.Execute.callHash160, ``ISA.X86.Execute.nipTopAt,
          ``ISA.SpendImages.btcdAMD64OpcodeHash160, ``ISA.SpendImages.btcdAMD64NipN,
          ``ISA.SpendImages.btcdAMD64NewObject, ``ISA.X86.checked_of_decodeAt,
          ``ISA.X86.returns_block] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.EngineWitness.KeyHash.mapped then
      for (caller, parts) in [
          (n, [``ISA.X86.EngineWitness.HashLayout.ordered,
            ``ISA.X86.EngineWitness.HashLayout.entry, ``ISA.X86.EngineWitness.HashLayout.setup,
            ``ISA.X86.EngineWitness.HashLayout.stackSetup, ``ISA.X86.EngineWitness.HashLayout.parser,
            ``ISA.X86.EngineWitness.HashLayout.executeCode,
            ``ISA.X86.EngineWitness.HashLayout.dispatchCode,
            ``ISA.X86.EngineWitness.HashLayout.dropCode, ``ISA.X86.EngineWitness.HashLayout.reload,
            ``ISA.X86.EngineWitness.HashLayout.handler, ``ISA.X86.EngineWitness.KeyHash.mappedOn]),
          (``ISA.X86.EngineWitness.KeyHash.mappedOn, [``ISA.X86.EngineWitness.KeyHash.mappedOnIn]),
          (``ISA.X86.EngineWitness.KeyHash.mappedOnIn,
            [``ISA.X86.NewEngine.returns_unlessHash, ``ISA.X86.Execute.executePairDupHolding,
            ``ISA.X86.EngineWitness.KeyHash.toHashFrom,
            ``ISA.X86.EngineWitness.KeyHash.HashRunAt.handler]),
          (``ISA.X86.EngineWitness.HashLayout.handler, [``ISA.RV64.EngineWitness.Segment.mapped]),
          (``ISA.X86.EngineWitness.KeyHash.HashRunAt.handler, [``ISA.RV64.NewEngine.Loaded.after])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.X86.NewEngine.returns_unlessHash, ``ISA.X86.Execute.executePairDupHolding,
          ``ISA.X86.EngineWitness.KeyHash.toHashFrom,
            ``ISA.X86.EngineWitness.KeyHash.HashRunAt.handler,
          ``ISA.Spend.SplitFixture.entry, ``ISA.Spend.SplitFixture.unlockingIn,
          ``ISA.Spend.SplitFixture.lockingIn, ``ISA.X86.Execute.PushReady.hash160,
          ``ISA.X86.Execute.callHash160, ``ISA.SpendImages.btcdAMD64OpcodeHash160,
          ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} omits {part}"
      if used.contains ``ISA.X86.EngineWitness.KeyHash.dispatch then
        throwError "{n} reused the unextended caller"
    if n == ``ISA.X86.EngineWitness.KeyHash.sha256Reply then
      for (caller, parts) in [
          (n, [``ISA.X86.EngineWitness.KeyHash.sha256,
            ``ISA.X86.EngineWitness.KeyHash.ShaAt.request,
            ``ISA.X86.EngineWitness.KeyHash.ShaAt.accept,
            ``ISA.X86.EngineWitness.KeyHash.ShaAt.finish]),
          (``ISA.X86.EngineWitness.KeyHash.ShaAt.finish,
            [``ISA.X86.EngineWitness.KeyHash.HashLive.afterStack,
              ``ISA.X86.EngineWitness.KeyHash.ShaAt.answer]),
          (``ISA.X86.EngineWitness.KeyHash.ShaAt.answer,
            [``ISA.X86.EngineWitness.KeyHash.ShaCall.abi,
            ``ISA.X86.EngineWitness.KeyHash.ShaCall.effect,
            ``ISA.X86.EngineWitness.KeyHash.ShaCall.arguments,
            ``ISA.X86.EngineWitness.KeyHash.ShaAt.digest]),
          (``ISA.X86.EngineWitness.KeyHash.ShaCall.effect,
            [``ISA.X86.EngineWitness.KeyHash.clobber_frame,
            ``ISA.X86.Execute.shaResult_frame]),
          (``ISA.X86.EngineWitness.KeyHash.ShaCall.arguments, [``ISA.X86.Execute.shaResult_spills]),
          (``ISA.X86.EngineWitness.KeyHash.ShaAt.digest,
            [``ISA.X86.EngineWitness.KeyHash.ShaCall.outside, ``ISA.X86.Execute.shaResult_digest]),
          (``ISA.X86.Execute.shaResult_digest, [``ISA.ShaReply.digest]),
          (``ISA.X86.Execute.shaResult_frame, [``ISA.ShaReply.framed])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.X86.EngineWitness.KeyHash.shaReply,
          ``ISA.X86.EngineWitness.KeyHash.shaEffect, ``ISA.X86.EngineWitness.KeyHash.clobber,
          ``ISA.X86.Execute.shaWords, ``ISA.ShaReply.reads, ``ISA.ShaReply.write,
          ``BtcLean.Sha256.sha256,
          ``ISA.X86.Execute.invokeSha, ``ISA.X86.Execute.invokeHash,
          ``ISA.SpendImages.btcdAMD64Sha256, ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.EngineWitness.KeyHash.sha256 then
      for (caller, parts) in [
          (n, [``ISA.X86.EngineWitness.KeyHash.hash, ``ISA.X86.EngineWitness.KeyHash.HashAt.toSha,
            ``ISA.X86.EngineWitness.KeyHash.HashAt.enteredSha,
            ``ISA.Spend.SplitFixture.unlocking, ``ISA.RV64.EngineWitness.Segment.readField]),
          (``ISA.X86.EngineWitness.KeyHash.HashAt.enteredSha,
            [``ISA.X86.EngineWitness.KeyHash.HashAt.views,
              ``ISA.X86.EngineWitness.KeyHash.HashLive.after, ``ISA.X86.Execute.shaStores_framed]),
          (``ISA.X86.EngineWitness.KeyHash.HashAt.toSha, [``ISA.X86.Execute.invokeSha,
            ``ISA.X86.Execute.shaStores_zero, ``ISA.X86.Execute.shaStores_saved]),
          (``ISA.X86.EngineWitness.KeyHash.HashLive.after,
            [``ISA.X86.EngineWitness.KeyHash.HashLive.afterStack]),
          (``ISA.X86.EngineWitness.KeyHash.HashLive.afterStack,
            [``ISA.X86.Execute.PushItem.keep, ``ISA.RV64.NewEngine.Loaded.after])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.X86.Execute.PushItem.keep, ``ISA.RV64.NewEngine.Loaded.after,
          ``ISA.X86.NewEngine.returns_unlessHash, ``ISA.X86.Execute.executePairDupHolding,
          ``ISA.X86.Execute.hashPop, ``ISA.X86.Execute.hashAllocate, ``ISA.DigestInfo.amd64,
          ``ISA.X86.EngineWitness.KeyHash.digestReply, ``ISA.X86.Execute.invokeHash,
          ``ISA.SpendImages.btcdAMD64Hash160, ``ISA.SpendImages.btcdAMD64Sha256,
          ``ISA.X86.checked_of_decodeAt, ``ISA.X86.returns_block] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.EngineWitness.KeyHash.ripemd then
      for (caller, parts) in [
          (n, [``ISA.X86.EngineWitness.KeyHash.sha256Reply,
            ``ISA.X86.EngineWitness.KeyHash.AfterSha.arrive,
            ``ISA.X86.EngineWitness.KeyHash.ripemdCode, ``ISA.Spend.SplitFixture.unlocking,
            ``ISA.X86.EngineWitness.DigestLayout.parser, ``ISA.RV64.EngineWitness.Segment.readField]),
          (``ISA.X86.EngineWitness.KeyHash.AfterSha.arrive,
            [``ISA.X86.EngineWitness.KeyHash.AfterSha.invoke,
              ``ISA.X86.EngineWitness.KeyHash.HashLive.after,
              ``ISA.X86.EngineWitness.KeyHash.RipemdCode.after, ``ISA.X86.Execute.ripemdStores_framed]),
          (``ISA.X86.EngineWitness.KeyHash.AfterSha.invoke, [``ISA.X86.Execute.invokeRipemd,
            ``ISA.X86.Execute.ripemdStores_byte, ``ISA.X86.Execute.ripemdStores_saved]),
          (``ISA.X86.EngineWitness.KeyHash.ripemdCode, [``ISA.X86.EngineWitness.DigestLayout.code]),
          (``ISA.X86.EngineWitness.KeyHash.RipemdCode.after,
            [``ISA.RV64.NewEngine.Loaded.after])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.X86.NewEngine.returns_unlessHash, ``ISA.X86.Execute.executePairDupHolding,
          ``ISA.X86.Execute.hashPop, ``ISA.X86.Execute.hashAllocate, ``ISA.DigestInfo.amd64,
          ``ISA.X86.Execute.invokeHash, ``ISA.X86.Execute.invokeSha, ``ISA.ShaReply.digest,
          ``ISA.X86.EngineWitness.KeyHash.shaReply, ``BtcLean.Sha256.sha256,
          ``ISA.SpendImages.btcdAMD64Hash160, ``ISA.SpendImages.btcdAMD64Ripemd160,
          ``ISA.SpendImages.btcdAMD64RipemdWrite, ``ISA.SpendImages.btcdAMD64RipemdSum,
          ``ISA.X86.checked_of_decodeAt, ``ISA.X86.returns_block] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.EngineWitness.KeyHash.ripemdWriteEntry then
      for (caller, parts) in [
          (n, [``ISA.X86.EngineWitness.KeyHash.ripemd,
            ``ISA.X86.EngineWitness.KeyHash.RipemdAt.toWrite, ``ISA.Spend.SplitFixture.unlocking]),
          (``ISA.X86.EngineWitness.KeyHash.RipemdAt.toWrite,
            [``ISA.X86.EngineWitness.KeyHash.RipemdAt.invoke,
              ``ISA.X86.EngineWitness.KeyHash.HashLive.afterStack,
              ``ISA.X86.EngineWitness.KeyHash.RipemdCode.after]),
          (``ISA.X86.EngineWitness.KeyHash.RipemdAt.invoke, [``ISA.X86.Execute.invokeWrite,
            ``ISA.X86.Execute.beforeWrite_saved, ``ISA.X86.Execute.beforeWrite_framed]),
          (``ISA.X86.Execute.invokeWrite, [``ISA.X86.Execute.ripemdStart,
            ``ISA.X86.Execute.ripemdBuffer, ``ISA.X86.Execute.ripemdWrite,
            ``ISA.X86.Execute.ripemdInitial]),
          (``ISA.X86.EngineWitness.KeyHash.WriteCall.words,
            [``ISA.Ripemd.StateAt.words, ``BtcLean.Ripemd160.initialHash])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.X86.NewEngine.returns_unlessHash, ``ISA.X86.Execute.executePairDupHolding,
          ``ISA.X86.Execute.invokeRipemd, ``ISA.ShaReply.digest, ``ISA.X86.Execute.ripemdSave_framed,
          ``ISA.X86.Execute.ripemdClear_framed, ``ISA.X86.Execute.ripemdInit_framed,
          ``ISA.SpendImages.btcdAMD64Ripemd160, ``ISA.SpendImages.btcdAMD64RipemdWrite,
          ``ISA.Ripemd.Initial, ``ISA.X86.checked_of_decodeAt, ``ISA.X86.returns_block] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.EngineWitness.KeyHash.ripemdWriteReply then
      for (caller, parts) in [
          (n, [``ISA.X86.EngineWitness.KeyHash.ripemdWriteEntry,
            ``ISA.X86.EngineWitness.KeyHash.WriteAt.finish, ``ISA.Spend.SplitFixture.unlocking]),
          (``ISA.X86.EngineWitness.KeyHash.WriteAt.finish, [
            ``ISA.X86.EngineWitness.KeyHash.WriteAt.request,
            ``ISA.X86.EngineWitness.KeyHash.WriteCall.reply,
            ``ISA.X86.EngineWitness.KeyHash.WriteCall.frame,
            ``ISA.X86.EngineWitness.KeyHash.WriteCall.linkAfter,
            ``ISA.X86.EngineWitness.KeyHash.WriteCall.spills,
            ``ISA.X86.EngineWitness.KeyHash.WriteCall.buffered,
            ``ISA.X86.EngineWitness.KeyHash.WriteAt.savedState,
            ``ISA.X86.EngineWitness.KeyHash.RipemdLive.after,
            ``ISA.X86.EngineWitness.KeyHash.methodReturn_abi]),
          (``ISA.X86.EngineWitness.KeyHash.WriteCall.buffered, [``ISA.Ripemd.Initial.write,
            ``ISA.Ripemd.Buffered.after, ``ISA.X86.EngineWitness.KeyHash.methodHeap_frame]),
          (``ISA.X86.EngineWitness.KeyHash.WriteCall.frame, [``ISA.Ripemd.write_framed,
            ``ISA.X86.EngineWitness.KeyHash.methodHeap_frame]),
          (``ISA.X86.EngineWitness.KeyHash.WriteCall.linkAfter, [
            ``ISA.X86.EngineWitness.KeyHash.methodHeap_link]),
          (``ISA.X86.EngineWitness.KeyHash.WriteCall.spills, [
            ``ISA.X86.EngineWitness.KeyHash.methodHeap_spills]),
          (``ISA.X86.EngineWitness.KeyHash.RipemdLive.after, [
            ``ISA.X86.EngineWitness.KeyHash.HashLive.afterStack,
            ``ISA.X86.EngineWitness.KeyHash.RipemdCode.after]),
          (``ISA.X86.EngineWitness.KeyHash.writeReply, [
            ``ISA.X86.EngineWitness.KeyHash.writeEffect,
            ``ISA.X86.EngineWitness.KeyHash.methodReturn]),
          (``ISA.X86.EngineWitness.KeyHash.writeEffect, [``ISA.Ripemd.write,
            ``ISA.X86.EngineWitness.KeyHash.methodHeap])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.X86.Execute.executePairDupHolding, ``ISA.X86.Execute.invokeSha,
          ``ISA.X86.Execute.invokeRipemd, ``ISA.X86.Execute.invokeWrite, ``ISA.ShaReply.digest,
          ``ISA.SpendImages.btcdAMD64RipemdWrite, ``ISA.X86.checked_of_decodeAt,
          ``ISA.X86.returns_block] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.EngineWitness.KeyHash.ripemdSumReply then
      for (caller, parts) in [
          (n, [``ISA.X86.EngineWitness.KeyHash.ripemdSumEntry,
            ``ISA.X86.EngineWitness.KeyHash.SumAt.finish, ``ISA.Spend.SplitFixture.unlocking]),
          (``ISA.X86.EngineWitness.KeyHash.ripemdSumEntry, [
            ``ISA.X86.EngineWitness.KeyHash.ripemdWriteReply,
            ``ISA.X86.EngineWitness.KeyHash.AfterWrite.toSum, ``ISA.Spend.SplitFixture.unlocking]),
          (``ISA.X86.EngineWitness.KeyHash.AfterWrite.toSum, [
            ``ISA.X86.EngineWitness.KeyHash.AfterWrite.invoke,
            ``ISA.X86.EngineWitness.KeyHash.RipemdLive.after,
            ``ISA.X86.EngineWitness.KeyHash.SumCall.request]),
          (``ISA.X86.EngineWitness.KeyHash.AfterWrite.invoke, [``ISA.X86.Execute.invokeSum,
            ``ISA.X86.Execute.beforeSum_framed, ``ISA.Ripemd.Buffered.after]),
          (``ISA.X86.EngineWitness.KeyHash.SumAt.finish, [
            ``ISA.X86.EngineWitness.KeyHash.SumCall.reply,
            ``ISA.X86.EngineWitness.KeyHash.SumCall.frame,
            ``ISA.X86.EngineWitness.KeyHash.SumCall.linkAfter,
            ``ISA.X86.EngineWitness.KeyHash.SumCall.spills,
            ``ISA.X86.EngineWitness.KeyHash.SumCall.digest,
            ``ISA.X86.EngineWitness.KeyHash.RipemdLive.after,
            ``ISA.X86.EngineWitness.KeyHash.methodReturn_abi]),
          (``ISA.X86.EngineWitness.KeyHash.SumCall.frame, [``ISA.Ripemd.sum_framed,
            ``ISA.X86.EngineWitness.KeyHash.methodHeap_frame]),
          (``ISA.X86.EngineWitness.KeyHash.SumCall.digest, [``ISA.Ripemd.Buffered.digest,
            ``ISA.X86.EngineWitness.KeyHash.methodHeap_frame]),
          (``ISA.X86.EngineWitness.KeyHash.SumCall.linkAfter, [
            ``ISA.X86.EngineWitness.KeyHash.methodHeap_link]),
          (``ISA.X86.EngineWitness.KeyHash.SumCall.spills, [
            ``ISA.X86.EngineWitness.KeyHash.methodHeap_spills]),
          (``ISA.X86.EngineWitness.KeyHash.sumReply, [``ISA.X86.EngineWitness.KeyHash.sumEffect,
            ``ISA.X86.EngineWitness.KeyHash.methodReturn]),
          (``ISA.X86.EngineWitness.KeyHash.sumEffect, [``ISA.Ripemd.sum,
            ``ISA.X86.EngineWitness.KeyHash.methodHeap])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.X86.Execute.executePairDupHolding, ``ISA.X86.Execute.invokeSha,
          ``ISA.X86.Execute.invokeRipemd, ``ISA.X86.Execute.invokeWrite, ``ISA.ShaReply.digest,
          ``ISA.SpendImages.btcdAMD64RipemdSum, ``ISA.X86.checked_of_decodeAt,
          ``ISA.X86.returns_block, ``BtcLean.Ripemd160.ripemd160] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.EngineWitness.KeyHash.hashReturned then
      for (caller, parts) in [
          (n, [``ISA.X86.EngineWitness.KeyHash.ripemdSumReply,
            ``ISA.X86.EngineWitness.KeyHash.AfterSum.leave,
            ``ISA.X86.EngineWitness.KeyHash.AfterRipemd.leave,
            ``ISA.Spend.SplitFixture.unlocking]),
          (``ISA.X86.EngineWitness.KeyHash.AfterSum.leave, [``ISA.X86.Execute.leaveRipemd,
            ``ISA.X86.EngineWitness.KeyHash.AfterSum.localDigest,
            ``ISA.X86.EngineWitness.KeyHash.DigestAt.transfer,
            ``ISA.X86.EngineWitness.KeyHash.RipemdLive.move]),
          (``ISA.X86.EngineWitness.KeyHash.AfterRipemd.leave, [``ISA.X86.Execute.stageHash,
            ``ISA.X86.Execute.leaveHash, ``ISA.X86.EngineWitness.KeyHash.DigestAt.transfer,
            ``ISA.X86.EngineWitness.KeyHash.RipemdLive.move]),
          (``ISA.X86.EngineWitness.KeyHash.DigestAt.transfer, [
            ``ISA.X86.Execute.digestTransfer_byte, ``BtcLean.Hash160.hash160_length]),
          (``ISA.X86.EngineWitness.KeyHash.RipemdLive.move, [
            ``ISA.X86.Execute.digestTransfer_framed,
            ``ISA.X86.EngineWitness.KeyHash.HashLive.afterStack,
            ``ISA.X86.EngineWitness.KeyHash.RipemdCode.after]),
          (``ISA.X86.EngineWitness.KeyHash.DigestAt, [``BtcLean.Hash160.hash160]),
          (``ISA.X86.Execute.leaveRipemd, [``ISA.X86.returns_block,
            ``ISA.X86.Execute.digestTransfer]),
          (``ISA.X86.Execute.stageHash, [``ISA.X86.Execute.digestTransfer]),
          (``ISA.X86.Execute.leaveHash, [``ISA.X86.returns_block,
            ``ISA.X86.Execute.digestTransfer])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.X86.Execute.executePairDupHolding, ``ISA.X86.Execute.invokeSha,
          ``ISA.X86.Execute.invokeRipemd, ``ISA.X86.Execute.invokeWrite,
          ``ISA.X86.Execute.invokeSum, ``ISA.X86.Execute.byteOfWord, ``ISA.ShaReply.digest,
          ``ISA.Ripemd.Buffered.digest, ``ISA.SpendImages.btcdAMD64Hash160,
          ``ISA.X86.checked_of_decodeAt, ``ISA.X86.returns_block, ``BtcLean.Ripemd160.ripemd160] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.EngineWitness.KeyHash.hashPublished then
      for (caller, parts) in [
          (n, [``ISA.X86.EngineWitness.KeyHash.hashReturned,
            ``ISA.X86.EngineWitness.KeyHash.WriteAt.upper,
            ``ISA.X86.EngineWitness.KeyHash.RequestAt.links,
            ``ISA.X86.EngineWitness.KeyHash.HashLinks.afterHash,
            ``ISA.X86.EngineWitness.KeyHash.AfterHash.upper,
            ``ISA.X86.EngineWitness.KeyHash.AfterHash.place,
            ``ISA.X86.EngineWitness.KeyHash.HashLive.publish, ``ISA.Spend.SplitFixture.unlocking]),
          (``ISA.X86.EngineWitness.KeyHash.AfterHash.place, [``ISA.X86.Execute.installHash,
            ``ISA.X86.Execute.hashRoom, ``ISA.X86.Execute.hashStore,
            ``ISA.X86.EngineWitness.KeyHash.digestRead,
            ``ISA.X86.EngineWitness.KeyHash.installedHeader]),
          (``ISA.X86.EngineWitness.KeyHash.WriteAt.upper, [
            ``ISA.X86.EngineWitness.KeyHash.DigestCall.upper,
            ``ISA.X86.EngineWitness.KeyHash.ShaCall.upper,
            ``ISA.X86.EngineWitness.KeyHash.RipemdCall.upper,
            ``ISA.X86.EngineWitness.KeyHash.DigestKept.stack]),
          (``ISA.X86.EngineWitness.KeyHash.AfterHash.upper, [
            ``ISA.X86.EngineWitness.KeyHash.DigestKept.stack,
            ``ISA.X86.EngineWitness.KeyHash.DigestKept.service,
            ``ISA.X86.Execute.digestTransfer_framed]),
          (``ISA.X86.EngineWitness.KeyHash.HashLinks.afterHash, [
            ``ISA.X86.EngineWitness.KeyHash.HashLinks.keep]),
          (``ISA.X86.EngineWitness.KeyHash.HashLive.publish, [
            ``ISA.X86.EngineWitness.KeyHash.publishedHeader,
            ``ISA.X86.EngineWitness.KeyHash.DigestAt.published,
            ``ISA.X86.EngineWitness.KeyHash.publishedRead,
            ``ISA.X86.EngineWitness.KeyHash.publishedLower,
            ``ISA.X86.EngineWitness.KeyHash.HashLinks.keep, ``ISA.X86.Execute.PushItem.keep]),
          (``ISA.X86.EngineWitness.KeyHash.DigestAt.published, [
            ``ISA.X86.EngineWitness.KeyHash.DigestAt.transfer, ``ISA.StackPush.read]),
          (``ISA.X86.EngineWitness.KeyHash.publishedHeader, [``ISA.StackPush.fields,
            ``ISA.X86.EngineWitness.KeyHash.installedHeader]),
          (``ISA.X86.Execute.installHash, [``ISA.X86.checked_arrives_block,
            ``ISA.X86.Execute.digestTransfer]),
          (``ISA.X86.Execute.hashRoom, [``ISA.X86.checked_arrives_block]),
          (``ISA.X86.Execute.hashStore, [``ISA.X86.checked_arrives_block,
            ``ISA.StackPush.write])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.X86.Execute.executePairDupHolding, ``ISA.X86.Execute.invokeSha,
          ``ISA.X86.Execute.invokeRipemd, ``ISA.X86.Execute.invokeWrite,
          ``ISA.X86.Execute.invokeSum, ``ISA.ShaReply.digest, ``ISA.Ripemd.Buffered.digest,
          ``ISA.SpendImages.btcdAMD64OpcodeHash160, ``ISA.X86.checked_of_decodeAt,
          ``ISA.X86.returns_block, ``BtcLean.Hash160.hash160] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.EngineWitness.KeyHash.hashStep then
      for (caller, parts) in [
          (n, [``ISA.X86.EngineWitness.KeyHash.hashPublished,
            ``ISA.X86.EngineWitness.KeyHash.HashThrough.continueWith,
            ``ISA.X86.EngineWitness.KeyHash.PlacedHash.leave,
            ``ISA.X86.EngineWitness.DigestLayout.dispatchCode]),
          (``ISA.X86.EngineWitness.KeyHash.PlacedHash.leave, [``ISA.X86.Execute.leaveHashOpcode,
            ``ISA.X86.Execute.leaveHashDispatch, ``ISA.X86.Execute.leaveOpcode,
            ``ISA.X86.EngineWitness.KeyHash.HashLinks.step,
            ``ISA.X86.EngineWitness.KeyHash.HashLinks.opcode,
            ``ISA.X86.EngineWitness.KeyHash.HashLinks.link]),
          (``ISA.X86.Execute.leaveHashOpcode, [``ISA.X86.returns_block]),
          (``ISA.X86.Execute.leaveHashDispatch, [``ISA.X86.returns_block]),
          (``ISA.X86.Execute.leaveOpcode, [``ISA.X86.returns_block])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.X86.Execute.executePairDupHolding, ``ISA.X86.Execute.invokeSha,
          ``ISA.X86.Execute.invokeRipemd, ``ISA.X86.Execute.invokeWrite,
          ``ISA.X86.Execute.invokeSum, ``ISA.ShaReply.digest, ``ISA.Ripemd.Buffered.digest,
          ``ISA.X86.Execute.installHash, ``ISA.X86.Execute.hashRoom, ``ISA.X86.Execute.hashStore,
          ``ISA.X86.EngineWitness.KeyHash.DigestAt.published,
          ``ISA.SpendImages.btcdAMD64OpcodeHash160, ``ISA.X86.checked_of_decodeAt,
          ``ISA.X86.returns_block, ``BtcLean.Hash160.hash160] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.EngineWitness.KeyHash.hashReady then
      for (caller, parts) in [
          (n, [``ISA.X86.EngineWitness.KeyHash.hashStep,
            ``ISA.X86.EngineWitness.KeyHash.HashThrough.origin,
            ``ISA.X86.EngineWitness.KeyHash.HashOrigin.restore,
            ``ISA.X86.EngineWitness.KeyHash.HashBack.again,
            ``ISA.X86.EngineWitness.KeyHash.HashThrough.continueWith]),
          (``ISA.X86.EngineWitness.KeyHash.HashThrough.origin, [
            ``ISA.X86.EngineWitness.KeyHash.RequestAt.origin,
            ``ISA.X86.EngineWitness.KeyHash.AfterHash.upper]),
          (``ISA.X86.EngineWitness.KeyHash.RequestAt.origin, [
            ``ISA.X86.EngineWitness.KeyHash.publishedRead]),
          (``ISA.X86.EngineWitness.KeyHash.HashOrigin.restore, [
            ``ISA.X86.Execute.StepAccess.ofParseInput, ``ISA.X86.Execute.PushSpace.ofReturned,
            ``ISA.X86.Execute.AtCounted.next]),
          (``ISA.X86.EngineWitness.KeyHash.HashBack.again, [
            ``ISA.X86.EngineWitness.KeyHash.HashBack.againFramed]),
          (``ISA.X86.EngineWitness.KeyHash.HashBack.againFramed, [``ISA.X86.Execute.repeatAfter,
            ``ISA.X86.Execute.AtRepeat.restore,
            ``ISA.X86.EngineWitness.KeyHash.PublishedStack.items,
            ``ISA.X86.EngineWitness.KeyHash.HashItems.keep, ``ISA.X86.Execute.PushFrame.again,
            ``ISA.X86.EngineWitness.KeyHash.afterHashParses]),
          (``ISA.X86.EngineWitness.KeyHash.HashItems.keep,
            [``ISA.X86.EngineWitness.KeyHash.HashItems.transfer]),
          (``ISA.X86.EngineWitness.KeyHash.HashItems.transfer, [``ISA.X86.Execute.PushItem.keep]),
          (``ISA.X86.EngineWitness.KeyHash.afterHashParses, [
            ``ISA.X86.EngineWitness.KeyHash.readHash]),
          (``ISA.X86.EngineWitness.KeyHash.readHash, [
            ``BtcLean.Script.Token.read_pushEncoding])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.X86.Execute.executePairDupHolding, ``ISA.X86.Execute.invokeSha,
          ``ISA.X86.Execute.invokeRipemd, ``ISA.X86.Execute.invokeWrite,
          ``ISA.X86.Execute.invokeSum, ``ISA.ShaReply.digest, ``ISA.Ripemd.Buffered.digest,
          ``ISA.X86.Execute.hashStore, ``ISA.X86.EngineWitness.KeyHash.PlacedHash.leave,
          ``ISA.X86.checked_of_decodeAt, ``ISA.X86.returns_block, ``BtcLean.Hash160.hash160] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.EngineWitness.KeyHash.keyHashPushed then
      for (caller, parts) in [
          (n, [``ISA.X86.EngineWitness.KeyHash.hashReady,
            ``ISA.X86.EngineWitness.KeyHash.HashOrigin.push,
            ``ISA.X86.EngineWitness.KeyHash.HashThrough.continueWith,
            ``ISA.X86.EngineWitness.DigestLayout.dispatchCode]),
          (``ISA.X86.EngineWitness.KeyHash.HashOrigin.push, [``ISA.X86.Execute.PushReady.push,
            ``ISA.X86.Execute.PushedSlice.fields, ``ISA.X86.Execute.PushedSlice.frame,
            ``ISA.X86.EngineWitness.KeyHash.HashItems.keep,
            ``ISA.X86.EngineWitness.KeyHash.HashItems.operands,
            ``ISA.X86.EngineWitness.KeyHash.readHash]),
          (``ISA.X86.EngineWitness.KeyHash.HashItems.operands, [``ISA.DigestEqual.agrees]),
          (``ISA.X86.Execute.PushReady.push, [``ISA.X86.Execute.PushReady.dispatch,
            ``ISA.X86.Execute.ReadOpcode.suffix, ``ISA.X86.Execute.PushedSlice.item])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.X86.Execute.executePairDupHolding, ``ISA.X86.Execute.invokeSha,
          ``ISA.X86.Execute.invokeRipemd, ``ISA.X86.Execute.invokeWrite,
          ``ISA.X86.Execute.invokeSum, ``ISA.ShaReply.digest, ``ISA.Ripemd.Buffered.digest,
          ``ISA.X86.Execute.hashStore, ``ISA.X86.EngineWitness.KeyHash.PlacedHash.leave,
          ``ISA.X86.Execute.repeatAfter, ``ISA.X86.Execute.HandlerWith.push,
          ``ISA.X86.checked_of_decodeAt, ``ISA.X86.returns_block, ``BtcLean.Hash160.hash160] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.Execute.PushReady.enterEqualVerify then
      for (caller, parts) in [
          (n, [``ISA.X86.Execute.PushReady.enterCountedUsing,
            ``ISA.X86.Execute.enabledEqualVerify]),
          (``ISA.X86.Execute.enabledEqualVerify, [``ISA.X86.Execute.switchEntry]),
          (``ISA.X86.Execute.switchEntry, [``ISA.X86.Execute.switchRead,
            ``ISA.X86.checked_arrives_block]),
          (``ISA.X86.Execute.switchRead, [``ISA.X86.Execute.switchTargets,
            ``Btcd.RiscV.Text.readText]),
          (``ISA.X86.Execute.switchTarget, [``ISA.X86.Execute.passesSwitch]),
          (``ISA.X86.Execute.PushReady.enterCountedUsing, [``ISA.X86.Execute.PushReady.readOne,
            ``ISA.X86.Execute.ReadOpcode.oneCall, ``ISA.X86.Execute.ReadOpcode.readContext,
            ``ISA.X86.Execute.countEnabled, ``ISA.X86.Execute.OpcodeCall.countedUsing,
            ``ISA.X86.Execute.Handler.countedFields]),
          (``ISA.X86.Execute.OpcodeCall.countedUsing, [
            ``ISA.X86.Execute.OpcodeCall.inspectCounted, ``ISA.X86.Execute.dispatchEntry,
            ``ISA.X86.Execute.AtJump.run]),
          (``ISA.X86.Execute.AtJump.run, [``ISA.X86.Execute.AtJumpWith.run]),
          (``ISA.X86.Execute.countEnabled, [``ISA.X86.checked_arrives_block])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.SpendImages.btcdAMD64ExecuteTargets,
          ``ISA.SpendImages.btcdAMD64OpcodeTargets, ``ISA.X86.Execute.switchTarget,
          ``ISA.X86.Execute.passesSwitch, ``ISA.X86.Opcode.jump, ``ISA.X86.checked_of_decodeAt,
          ``ISA.X86.checked_arrives_block] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.Execute.memEqual then
      for (caller, parts) in [
          (n, [``ISA.X86.Execute.beginEqual, ``ISA.X86.Execute.compareTwenty]),
          (``ISA.X86.Execute.beginEqual, [``ISA.X86.checked_arrives_block]),
          (``ISA.X86.Execute.compareTwenty, [``ISA.X86.returns_block])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.SpendImages.btcdAMD64MemEqual, ``ISA.SpendImages.btcdAMD64MemEqualBody,
          ``ISA.X86.Execute.equalWords, ``ISA.X86.Execute.byteOfWord,
          ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.EngineWitness.KeyHash.equalReady then
      for (caller, parts) in [
          (n, [``ISA.X86.EngineWitness.KeyHash.keyHashPushed,
            ``ISA.X86.EngineWitness.KeyHash.HashThrough.continueWith,
            ``ISA.X86.EngineWitness.KeyHash.HashOrigin.equalReady,
            ``ISA.X86.EngineWitness.KeyHash.EqualCode.after,
            ``ISA.X86.EngineWitness.KeyHash.equalCode,
            ``ISA.X86.EngineWitness.DigestLayout.ordered]),
          (``ISA.X86.EngineWitness.KeyHash.equalCode, [
            ``ISA.X86.EngineWitness.KeyHash.equalCodeIn]),
          (``ISA.X86.EngineWitness.KeyHash.equalCodeIn, [
            ``ISA.X86.EngineWitness.DigestLayout.codeIn,
            ``ISA.RV64.EngineWitness.Segment.Installed.mapped]),
          (``ISA.X86.EngineWitness.KeyHash.HashOrigin.equalReady, [
            ``ISA.X86.EngineWitness.KeyHash.HashOrigin.equalReadyFramed]),
          (``ISA.X86.EngineWitness.KeyHash.HashOrigin.equalReadyFramed, [
            ``ISA.X86.Execute.PushedSlice.nextStepFramed,
            ``ISA.X86.EngineWitness.KeyHash.afterPushParses,
            ``ISA.X86.EngineWitness.KeyHash.HashItems.keep,
            ``ISA.X86.EngineWitness.KeyHash.HashItems.operands, ``ISA.X86.Execute.PushItem.keep,
            ``ISA.X86.Execute.PushFrame.again])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.X86.Execute.repeatAfter, ``ISA.DigestEqual.agrees,
          ``ISA.SpendImages.btcdAMD64OpcodeEqualVerify, ``ISA.SpendImages.btcdAMD64MemEqual,
          ``ISA.SpendImages.btcdAMD64MemEqualBody, ``ISA.SpendImages.btcdAMD64ExecuteTargets,
          ``ISA.SpendImages.btcdAMD64TrueType, ``ISA.X86.checked_of_decodeAt,
          ``ISA.X86.returns_block] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.EngineWitness.KeyHash.equalDispatch then
      for (caller, parts) in [
          (n, [``ISA.X86.EngineWitness.KeyHash.equalReady,
            ``ISA.X86.EngineWitness.KeyHash.HashThrough.continueWith,
            ``ISA.X86.EngineWitness.KeyHash.HashOrigin.enterEqual,
            ``ISA.X86.EngineWitness.KeyHash.equalCode]),
          (``ISA.X86.EngineWitness.KeyHash.HashOrigin.enterEqual, [
            ``ISA.X86.Execute.PushReady.equalVerify,
            ``ISA.X86.EngineWitness.KeyHash.HashOperands.transfer,
            ``ISA.X86.EngineWitness.KeyHash.retainedDigest,
            ``ISA.X86.EngineWitness.KeyHash.EqualCode.after]),
          (``ISA.X86.EngineWitness.KeyHash.HashOperands.transfer, [
            ``ISA.X86.EngineWitness.KeyHash.HashItems.transfer, ``ISA.DigestEqual.agrees]),
          (``ISA.X86.EngineWitness.KeyHash.retainedDigest, [``ISA.X86.Execute.EqualPath.keeps]),
          (``ISA.X86.Execute.EqualPath.keeps, [``ISA.X86.Execute.nopOutputAt_read,
            ``ISA.X86.Execute.ReadOpcode.kept]),
          (``ISA.X86.Execute.PushReady.equalVerify, [``ISA.X86.Execute.PushReady.enterEqualVerify,
            ``ISA.X86.Execute.AtCounted.enterHandler, ``ISA.X86.Execute.equalVerifyTarget,
            ``ISA.X86.Execute.callEqualVerify]),
          (``ISA.X86.Execute.AtCounted.hash160, [``ISA.X86.Execute.AtCounted.enterHandler,
            ``ISA.X86.Execute.callHash160, ``ISA.X86.Execute.hash160Target]),
          (``ISA.X86.Execute.callEqualVerify, [``ISA.X86.checked_arrives_block])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.X86.Execute.executePairDupHolding, ``ISA.X86.Execute.callHash160,
          ``ISA.X86.Execute.enabledEqualVerify, ``ISA.X86.Execute.switchRead,
          ``ISA.X86.Execute.PushItem.keep, ``ISA.SpendImages.btcdAMD64OpcodeEqualVerify,
          ``ISA.SpendImages.btcdAMD64ExecuteTargets, ``ISA.ShaReply.digest,
          ``ISA.Ripemd.Buffered.digest, ``BtcLean.Hash160.hash160,
          ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.EngineWitness.KeyHash.equalCompared then
      for (caller, parts) in [
          (n, [``ISA.X86.EngineWitness.KeyHash.equalDispatch,
            ``ISA.X86.EngineWitness.KeyHash.HashThrough.continueWith,
            ``ISA.X86.EngineWitness.KeyHash.EqualCall.both,
            ``ISA.X86.EngineWitness.KeyHash.BothTaken.compare,
            ``ISA.X86.EngineWitness.KeyHash.Compared.main,
            ``ISA.X86.EngineWitness.KeyHash.Compared.readback]),
          (``ISA.X86.EngineWitness.KeyHash.EqualCall.first, [``ISA.X86.Execute.enterEqual,
            ``ISA.X86.Execute.equalFirst, ``ISA.X86.EngineWitness.KeyHash.equalTake,
            ``ISA.X86.EngineWitness.KeyHash.beforeFirst_framed]),
          (``ISA.X86.EngineWitness.KeyHash.EqualCall.both, [
            ``ISA.X86.EngineWitness.KeyHash.EqualCall.first, ``ISA.X86.Execute.equalNext,
            ``ISA.X86.EngineWitness.KeyHash.equalTake,
            ``ISA.X86.EngineWitness.KeyHash.beforeSecond_keep]),
          (``ISA.X86.EngineWitness.KeyHash.equalTake, [``ISA.X86.Execute.equalNip]),
          (``ISA.X86.Execute.equalNip, [``ISA.X86.Execute.nipEntryWith, ``ISA.X86.Execute.nipWith,
            ``ISA.X86.Execute.leaveNipWith]),
          (``ISA.X86.EngineWitness.KeyHash.BothTaken.compare, [
            ``ISA.X86.EngineWitness.KeyHash.BothTaken.saved, ``ISA.X86.Execute.compareCall,
            ``ISA.X86.Execute.memEqual, ``ISA.X86.EngineWitness.KeyHash.EqualTake.trace]),
          (``ISA.X86.EngineWitness.KeyHash.Compared.readback, [
            ``ISA.X86.EngineWitness.KeyHash.HashOperands.transfer,
            ``ISA.X86.EngineWitness.KeyHash.Compared.kept,
            ``ISA.X86.EngineWitness.KeyHash.Compared.keep]),
          (``ISA.X86.EngineWitness.KeyHash.Compared.main, [
            ``ISA.X86.EngineWitness.KeyHash.Compared.keep])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.X86.checked_of_decodeAt, ``ISA.X86.checked_arrives_block,
          ``ISA.X86.returns_block, ``ISA.X86.Execute.compareTwenty,
          ``ISA.X86.Execute.PushReady.equalVerify, ``ISA.SpendImages.btcdAMD64OpcodeEqualVerify,
          ``ISA.SpendImages.btcdAMD64OpcodeEqual, ``ISA.SpendImages.btcdAMD64NipN,
          ``ISA.SpendImages.btcdAMD64MemEqual, ``ISA.SpendImages.btcdAMD64MemEqualBody,
          ``ISA.DigestEqual.agrees, ``BtcLean.Hash160.hash160] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.EngineWitness.KeyHash.equalPlaced then
      for (caller, parts) in [
          (n, [``ISA.X86.EngineWitness.KeyHash.equalCompared,
            ``ISA.X86.EngineWitness.KeyHash.HashThrough.continueWith,
            ``ISA.X86.EngineWitness.KeyHash.ComparisonAt.place]),
          (``ISA.X86.EngineWitness.KeyHash.ComparisonAt.place, [
            ``ISA.X86.EngineWitness.KeyHash.ComparisonAt.placeIn]),
          (``ISA.X86.EngineWitness.KeyHash.ComparisonAt.placeIn, [
            ``ISA.X86.EngineWitness.KeyHash.ComparisonAt.encodeIn,
            ``ISA.X86.EngineWitness.KeyHash.Encoded.place,
            ``ISA.X86.EngineWitness.KeyHash.PlacedEqual.stack,
            ``ISA.X86.EngineWitness.KeyHash.PlacedEqual.leave,
            ``ISA.X86.EngineWitness.KeyHash.PlacedEqual.links]),
          (``ISA.X86.EngineWitness.KeyHash.ComparisonAt.encode, [
            ``ISA.X86.EngineWitness.KeyHash.ComparisonAt.encodeIn]),
          (``ISA.X86.EngineWitness.KeyHash.ComparisonAt.encodeIn, [
            ``ISA.X86.EngineWitness.KeyHash.Compared.empty,
            ``ISA.X86.EngineWitness.KeyHash.Compared.oneIn]),
          (``ISA.X86.EngineWitness.KeyHash.Compared.empty, [``ISA.X86.Execute.equalFalse]),
          (``ISA.X86.EngineWitness.KeyHash.Compared.one, [
            ``ISA.X86.EngineWitness.KeyHash.Compared.oneIn]),
          (``ISA.X86.EngineWitness.KeyHash.Compared.oneIn, [``ISA.X86.Execute.equalTrue,
            ``ISA.X86.Execute.equalByte,
            ``ISA.X86.EngineWitness.KeyHash.trueSpace, ``ISA.X86.EngineWitness.KeyHash.trueResumes,
            ``ISA.TrueInfo.amd64]),
          (``ISA.X86.EngineWitness.KeyHash.Encoded.place, [``ISA.X86.Execute.equalRoom,
            ``ISA.X86.Execute.equalStore, ``ISA.X86.EngineWitness.KeyHash.Encoded.engine,
            ``ISA.X86.EngineWitness.KeyHash.Encoded.header]),
          (``ISA.X86.EngineWitness.KeyHash.PlacedEqual.leave, [``ISA.X86.Execute.leaveEqual]),
          (``ISA.X86.EngineWitness.KeyHash.PlacedEqual.stack, [``ISA.StackPush.fields,
            ``ISA.X86.Execute.PushItem.keep])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.X86.EngineWitness.KeyHash.trueReply,
          ``ISA.X86.Execute.memEqual, ``ISA.X86.Execute.nipWith,
          ``ISA.SpendImages.btcdAMD64TrueType, ``ISA.DigestEqual.agrees,
          ``ISA.X86.checked_of_decodeAt, ``ISA.X86.returns_block, ``BtcLean.Hash160.hash160] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.EngineWitness.KeyHash.equalTested then
      for (caller, parts) in [
          (n, [``ISA.X86.EngineWitness.KeyHash.equalPlaced,
            ``ISA.X86.EngineWitness.KeyHash.HashThrough.continueWith,
            ``ISA.X86.EngineWitness.KeyHash.EqualityResult.test]),
          (``ISA.X86.EngineWitness.KeyHash.EqualityResult.test, [
            ``ISA.X86.EngineWitness.KeyHash.EqualityResult.testIn]),
          (``ISA.X86.EngineWitness.KeyHash.EqualityResult.testIn, [
            ``ISA.X86.EngineWitness.KeyHash.EqualBack.check,
            ``ISA.X86.EngineWitness.KeyHash.Checking.nip,
            ``ISA.X86.EngineWitness.KeyHash.Checking.remove,
            ``ISA.X86.EngineWitness.KeyHash.RemovedBit.scan,
            ``ISA.X86.EngineWitness.KeyHash.CheckedBit.saved,
            ``ISA.X86.EngineWitness.KeyHash.CheckedBit.stack]),
          (``ISA.X86.EngineWitness.KeyHash.EqualBack.check, [``ISA.X86.Execute.callVerify,
            ``ISA.X86.Execute.verifyPop]),
          (``ISA.X86.EngineWitness.KeyHash.Checking.nip, [``ISA.X86.Execute.callNipAt]),
          (``ISA.X86.EngineWitness.KeyHash.Checking.remove, [``ISA.X86.Execute.nipAt]),
          (``ISA.X86.EngineWitness.KeyHash.RemovedBit.scan, [``ISA.X86.Execute.leavePopPositiveAt,
            ``ISA.X86.Execute.leavePopEmptyAt]),
          (``ISA.X86.EngineWitness.KeyHash.CheckedBit.stack, [``ISA.X86.Execute.PushItem.keep,
            ``ISA.X86.EngineWitness.KeyHash.verifiedMemory_read]),
          (``ISA.X86.Execute.callNip, [``ISA.X86.Execute.callNipAt]),
          (``ISA.X86.Execute.leavePopEmpty, [``ISA.X86.Execute.leavePopEmptyAt]),
          (``ISA.X86.Execute.leavePopPositive, [``ISA.X86.Execute.leavePopPositiveAt])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.X86.Execute.memEqual, ``ISA.X86.Execute.nipWith,
          ``ISA.SpendImages.btcdAMD64AbstractVerify, ``ISA.SpendImages.btcdAMD64PopBool,
          ``ISA.DigestEqual.agrees, ``ISA.X86.checked_of_decodeAt, ``ISA.X86.returns_block,
          ``BtcLean.Hash160.hash160] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.EngineWitness.KeyHash.equalDecision then
      for (caller, parts) in [
          (n, [``ISA.X86.EngineWitness.KeyHash.equalTested,
            ``ISA.X86.EngineWitness.KeyHash.HashThrough.continueWith,
            ``ISA.X86.EngineWitness.KeyHash.TestedEqual.branch,
            ``ISA.X86.EngineWitness.KeyHash.verifyFields,
            ``ISA.X86.EngineWitness.KeyHash.equalCode]),
          (``ISA.X86.EngineWitness.KeyHash.TestedEqual.branch, [
            ``ISA.X86.EngineWitness.KeyHash.TestedEqual.success,
            ``ISA.X86.EngineWitness.KeyHash.TestedEqual.concat,
            ``ISA.X86.EngineWitness.KeyHash.VerifyFields.after]),
          (``ISA.X86.EngineWitness.KeyHash.TestedEqual.success, [``ISA.X86.Execute.verifyMatch,
            ``ISA.X86.EngineWitness.KeyHash.verifyExit]),
          (``ISA.X86.EngineWitness.KeyHash.verifyExit, [``ISA.X86.Execute.leaveVerify]),
          (``ISA.X86.EngineWitness.KeyHash.TestedEqual.concat, [``ISA.X86.Execute.verifyMismatch,
            ``ISA.VerifyMessage.amd64]),
          (``ISA.X86.EngineWitness.KeyHash.verifyFields, [
            ``ISA.X86.EngineWitness.KeyHash.verifyFieldsIn]),
          (``ISA.X86.EngineWitness.KeyHash.verifyFieldsIn, [``ISA.Tokenizer.RecordsMapped.read,
            ``ISA.RV64.EngineWitness.Segment.Installed.records])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.X86.Execute.memEqual, ``ISA.X86.Execute.nipAt,
          ``ISA.SpendImages.btcdAMD64AbstractVerify, ``ISA.SpendImages.btcdAMD64ConcatString2,
          ``ISA.SpendImages.btcdAMD64VerifyFailed, ``ISA.SpendImages.btcdAMD64EqualVerifyName,
          ``ISA.DigestEqual.agrees, ``ISA.X86.checked_of_decodeAt, ``ISA.X86.returns_block,
          ``BtcLean.Hash160.hash160] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.EngineWitness.KeyHash.equalVerified then
      for (caller, parts) in [
          (n, [``ISA.X86.EngineWitness.KeyHash.equalDecision,
            ``ISA.X86.EngineWitness.KeyHash.EqualThrough.continueWith,
            ``ISA.X86.EngineWitness.KeyHash.TestedEqual.resume,
            ``ISA.X86.EngineWitness.KeyHash.TestedEqual.finish,
            ``ISA.X86.EngineWitness.DigestLayout.dropCode]),
          (``ISA.X86.EngineWitness.KeyHash.TestedEqual.finish, [
            ``ISA.X86.EngineWitness.KeyHash.VerifyResult.writes,
            ``ISA.X86.EngineWitness.KeyHash.VerifyWrites.kept, ``ISA.X86.Execute.PushItem.keep]),
          (``ISA.X86.EngineWitness.KeyHash.TestedEqual.resume, [
            ``ISA.X86.EngineWitness.KeyHash.VerifyConcat.reply,
            ``ISA.X86.EngineWitness.KeyHash.StringReturned.box,
            ``ISA.X86.EngineWitness.KeyHash.VerifyBox.reply,
            ``ISA.X86.EngineWitness.KeyHash.ErrorReply.reject]),
          (``ISA.X86.EngineWitness.KeyHash.VerifyConcat.reply, [
            ``ISA.X86.EngineWitness.KeyHash.VerifyConcat.made, ``ISA.VerifyMessage.framed,
            ``ISA.X86.EngineWitness.KeyHash.stringEffect_frame]),
          (``ISA.X86.EngineWitness.KeyHash.VerifyConcat.made, [``ISA.VerifyMessage.made,
            ``ISA.Tokenizer.stringBytes_framed]),
          (``ISA.X86.EngineWitness.KeyHash.StringReturned.box, [``ISA.X86.Execute.verifyBox,
            ``ISA.X86.EngineWitness.KeyHash.verifyError_read,
            ``ISA.X86.EngineWitness.KeyHash.verifyError_framed]),
          (``ISA.X86.EngineWitness.KeyHash.VerifyBox.reply, [
            ``ISA.X86.EngineWitness.KeyHash.VerifyBox.data,
            ``ISA.X86.EngineWitness.KeyHash.copyVerify_framed,
            ``ISA.X86.EngineWitness.KeyHash.boxEffect_frame, ``ISA.Spend.Copies.fields]),
          (``ISA.X86.EngineWitness.KeyHash.VerifyBox.data, [``ISA.RV64.EngineWitness.copyRead,
            ``ISA.X86.EngineWitness.KeyHash.boxEffect_frame]),
          (``ISA.X86.EngineWitness.KeyHash.boxEffect_frame, [
            ``ISA.X86.EngineWitness.KeyHash.verifyScratch]),
          (``ISA.X86.EngineWitness.KeyHash.ErrorReply.reject, [``ISA.X86.Execute.verifyReject,
            ``ISA.X86.EngineWitness.KeyHash.verifyExit,
            ``ISA.X86.EngineWitness.KeyHash.VerifyWrites.saved])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.X86.Execute.memEqual, ``ISA.X86.Execute.nipAt,
          ``ISA.X86.Execute.verifyMatch, ``ISA.X86.Execute.verifyMismatch,
          ``ISA.X86.Execute.leaveVerify, ``ISA.VerifyMessage.amd64, ``ISA.VerifyMessage.write,
          ``ISA.TokenizerImages.btcdAMD64ConvT, ``ISA.X86.EngineWitness.respond,
          ``ISA.DigestEqual.agrees, ``ISA.X86.checked_of_decodeAt, ``ISA.X86.returns_block,
          ``BtcLean.Hash160.hash160] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.EngineWitness.KeyHash.equalFinished then
      for (caller, parts) in [
          (n, [``ISA.X86.EngineWitness.KeyHash.equalVerified,
            ``ISA.X86.EngineWitness.KeyHash.HashThrough.continueWith,
            ``ISA.X86.EngineWitness.KeyHash.VerifiedEqual.leave,
            ``ISA.X86.EngineWitness.KeyHash.EqualReturns.endpoint]),
          (``ISA.X86.EngineWitness.KeyHash.VerifiedEqual.leave, [
            ``ISA.X86.EngineWitness.KeyHash.VerifiedEqual.links,
            ``ISA.X86.EngineWitness.KeyHash.VerifyResult.returned,
            ``ISA.X86.Execute.leaveEqualDispatch, ``ISA.X86.Execute.leaveOpcode]),
          (``ISA.X86.EngineWitness.KeyHash.VerifiedEqual.links, [
            ``ISA.X86.EngineWitness.KeyHash.VerifiedEqual.higher,
            ``ISA.X86.EngineWitness.KeyHash.VerifiedEqual.tls,
            ``ISA.X86.Execute.AtCounted.links, ``ISA.X86.EngineWitness.KeyHash.EqualKept.caller,
            ``ISA.X86.Execute.SavedCalls.keep]),
          (``ISA.X86.EngineWitness.KeyHash.VerifiedEqual.higher, [
            ``ISA.X86.EngineWitness.KeyHash.VerifyResult.writes,
            ``ISA.X86.EngineWitness.KeyHash.verifiedMemory_read,
            ``ISA.X86.EngineWitness.KeyHash.PlacedEqual.readAt,
            ``ISA.X86.EngineWitness.KeyHash.Compared.keep]),
          (``ISA.X86.EngineWitness.KeyHash.EqualReturns.endpoint, [
            ``ISA.X86.EngineWitness.KeyHash.EqualReturns.input,
            ``ISA.X86.EngineWitness.KeyHash.EqualReturns.advance,
            ``ISA.X86.EngineWitness.KeyHash.CheckReady.nextByte,
            ``ISA.X86.EngineWitness.KeyHash.EqualReturns.reject]),
          (``ISA.X86.EngineWitness.KeyHash.EqualReturns.input, [
            ``ISA.X86.EngineWitness.KeyHash.VerifiedEqual.higher,
            ``ISA.X86.EngineWitness.KeyHash.EqualKept.engine]),
          (``ISA.X86.EngineWitness.KeyHash.EqualReturns.advance, [
            ``ISA.X86.EngineWitness.KeyHash.EqualReturns.advanceFramed]),
          (``ISA.X86.EngineWitness.KeyHash.EqualReturns.advanceFramed, [
            ``ISA.X86.EngineWitness.KeyHash.VerifyResult.returned, ``ISA.X86.Execute.repeatAfter,
            ``ISA.X86.Execute.AtRepeat.restore, ``ISA.X86.Execute.PushItem.keep]),
          (``ISA.X86.EngineWitness.KeyHash.EqualReturns.reject, [
            ``ISA.X86.EngineWitness.KeyHash.VerifyResult.returned,
            ``ISA.X86.Execute.leaveFailedStep, ``ISA.X86.Execute.leaveFailedLoop,
            ``ISA.X86.Execute.leaveWrapper])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.X86.Execute.memEqual, ``ISA.X86.Execute.verifyReject,
          ``ISA.X86.Execute.verifyMatch, ``ISA.X86.Execute.leaveVerify, ``ISA.DigestEqual.agrees,
          ``ISA.X86.returns_block, ``ISA.X86.checked_of_decodeAt, ``BtcLean.Hash160.hash160,
          ``ISA.Spend.keyHashEncoding, ``ISA.VerifyMessage.amd64] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.EngineWitness.KeyHash.checkSigDispatch then
      for (caller, parts) in [
          (n, [``ISA.X86.EngineWitness.KeyHash.equalFinished,
            ``ISA.X86.EngineWitness.KeyHash.HashThrough.continueWith,
            ``ISA.X86.EngineWitness.KeyHash.CheckReady.dispatch]),
          (``ISA.X86.EngineWitness.KeyHash.CheckReady.dispatch, [
            ``ISA.X86.Execute.PushReady.checkSig, ``ISA.X86.Execute.PushItem.keep]),
          (``ISA.X86.Execute.PushReady.checkSig, [``ISA.X86.Execute.PushReady.enterCounted,
            ``ISA.X86.Execute.AtCounted.enterHandler, ``ISA.X86.Execute.checkSigTarget,
            ``ISA.X86.Execute.callCheckSig]),
          (``ISA.X86.Execute.callCheckSig, [``ISA.X86.checked_arrives_block])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.X86.Execute.memEqual, ``ISA.X86.Execute.verifyMatch,
          ``ISA.X86.EngineWitness.KeyHash.EqualReturns.advance,
          ``ISA.X86.EngineWitness.KeyHash.CheckReady.nextByte,
          ``ISA.SpendImages.btcdAMD64OpcodeCheckSigBase, ``ISA.X86.checked_of_decodeAt,
          ``BtcLean.Hash160.hash160] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.EngineWitness.KeyHash.checkSigLoaded then
      for (caller, parts) in [
          (n, [``ISA.X86.EngineWitness.KeyHash.checkSigDispatch,
            ``ISA.X86.EngineWitness.KeyHash.EqualThrough.continueWith,
            ``ISA.X86.EngineWitness.KeyHash.CheckSigCall.loaded]),
          (``ISA.X86.EngineWitness.KeyHash.CheckSigCall.loaded, [
            ``ISA.X86.EngineWitness.KeyHash.CheckSigCall.loadedIn]),
          (``ISA.X86.EngineWitness.KeyHash.CheckSigCall.loadedIn, [
            ``ISA.X86.EngineWitness.KeyHash.CheckSigCode.ofImage]),
          (``ISA.X86.EngineWitness.KeyHash.CheckSigCode.ofImage, [
            ``ISA.X86.EngineWitness.DigestLayout.codeIn,
            ``ISA.X86.EngineWitness.DigestLayout.parserIn,
            ``ISA.RV64.NewEngine.Loaded.after, ``ISA.RV64.EngineWitness.Segment.Installed.readField]),
          (``ISA.X86.EngineWitness.DigestLayout.images, [
            ``ISA.SpendImages.btcdAMD64OpcodeCheckSig,
            ``ISA.SpendImages.btcdAMD64CheckPubKeyEncoding,
            ``ISA.SpendImages.btcdAMD64NewBaseSigVerifier,
            ``ISA.SpendImages.btcdAMD64SigVerifierVerify])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.X86.Execute.callCheckSig, ``ISA.X86.Execute.PushReady.checkSig,
          ``ISA.X86.checked_of_decodeAt, ``ISA.SpendImages.btcdAMD64NipN,
          ``ISA.SpendImages.btcdAMD64OpcodeCheckSig] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.EngineWitness.KeyHash.checkSigPopped then
      for (caller, parts) in [
          (n, [``ISA.X86.EngineWitness.KeyHash.checkSigLoaded,
            ``ISA.X86.EngineWitness.KeyHash.CheckSigThrough.continueWith,
            ``ISA.X86.EngineWitness.KeyHash.CheckSigCall.popped]),
          (``ISA.X86.EngineWitness.KeyHash.CheckSigCall.popped, [
            ``ISA.X86.EngineWitness.KeyHash.CheckSigCall.takeBoth,
            ``ISA.X86.EngineWitness.KeyHash.CheckTaken.items,
            ``ISA.X86.EngineWitness.KeyHash.CheckTaken.saved]),
          (``ISA.X86.EngineWitness.KeyHash.CheckSigCall.takeBoth, [
            ``ISA.X86.EngineWitness.KeyHash.CheckSigCall.takeKey,
            ``ISA.X86.EngineWitness.KeyHash.CheckTake.trace, ``ISA.X86.Execute.checkSecond,
            ``ISA.X86.EngineWitness.KeyHash.checkTake,
            ``ISA.X86.EngineWitness.KeyHash.beforeSignature_keep]),
          (``ISA.X86.EngineWitness.KeyHash.CheckSigCall.takeKey, [``ISA.X86.Execute.checkFirst,
            ``ISA.X86.EngineWitness.KeyHash.checkTake,
            ``ISA.X86.EngineWitness.KeyHash.checkSaved_frame]),
          (``ISA.X86.EngineWitness.KeyHash.checkTake, [``ISA.X86.Execute.nipEntryWith,
            ``ISA.X86.Execute.nipWith, ``ISA.X86.Execute.leaveNipWith]),
          (``ISA.X86.EngineWitness.KeyHash.CheckTaken.items, [``ISA.X86.Execute.PushItem.keep,
            ``ISA.X86.EngineWitness.KeyHash.CheckTaken.keep]),
          (``ISA.X86.Execute.checkFirst, [``ISA.X86.checked_arrives_block]),
          (``ISA.X86.Execute.checkSecond, [``ISA.X86.checked_arrives_block])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.X86.Execute.callCheckSig, ``ISA.X86.Execute.PushReady.checkSig,
          ``ISA.X86.checked_of_decodeAt, ``ISA.X86.returns_block, ``ISA.SpendImages.btcdAMD64NipN,
          ``ISA.SpendImages.btcdAMD64OpcodeCheckSig] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.EngineWitness.KeyHash.installedRequest then
      for (caller, parts) in [
          (n, [``ISA.Spend.SplitFixture.entryIn, ``ISA.Spend.SplitFixture.unlockingIn,
            ``ISA.X86.EngineWitness.KeyHash.mappedOnIn,
            ``ISA.X86.EngineWitness.KeyHash.HashRunAt.allocateOn,
            ``ISA.X86.EngineWitness.KeyHash.HashRunAt.requestAt,
            ``ISA.X86.EngineWitness.DigestLayout.setupIn,
            ``ISA.X86.EngineWitness.DigestLayout.stackSetupIn,
            ``ISA.X86.EngineWitness.DigestLayout.parserIn,
            ``ISA.X86.EngineWitness.DigestLayout.executeCodeIn,
            ``ISA.X86.EngineWitness.DigestLayout.dispatchCodeIn,
            ``ISA.X86.EngineWitness.DigestLayout.dropCodeIn,
            ``ISA.X86.EngineWitness.DigestLayout.codeIn]),
          (``ISA.X86.EngineWitness.KeyHash.FromConstructor.hash, [
            ``ISA.X86.EngineWitness.KeyHash.FromConstructor.after,
            ``ISA.X86.EngineWitness.KeyHash.FixedRead.counted]),
          (``ISA.X86.EngineWitness.KeyHash.FixedRead.counted, [``ISA.X86.Execute.nopOutputAt_read,
            ``ISA.X86.Execute.ReadOpcode.kept, ``ISA.X86.EngineWitness.KeyHash.FixedRead.dup]),
          (``ISA.X86.EngineWitness.KeyHash.FixedRead.dup, [
            ``ISA.X86.EngineWitness.KeyHash.FixedRead.apart]),
          (``ISA.X86.EngineWitness.KeyHash.mappedOnIn, [``ISA.Spend.SplitFixture.lockingIn,
            ``ISA.Spend.SplitFixture.unlockingIn, ``ISA.X86.Execute.executePairDupHolding,
            ``ISA.X86.EngineWitness.KeyHash.toHashFrom,
            ``ISA.X86.EngineWitness.KeyHash.FromConstructor.hash,
            ``ISA.X86.EngineWitness.KeyHash.FromConstructor.after,
            ``ISA.X86.EngineWitness.KeyHash.FixedRead.dup]),
          (``ISA.X86.EngineWitness.KeyHash.stock, [
            ``ISA.RV64.EngineWitness.Segment.Installed.stock,
            ``ISA.X86.EngineWitness.DigestLayout.ordered]),
          (``ISA.X86.EngineWitness.DigestLayout.reload, [
            ``ISA.X86.EngineWitness.DigestLayout.reloadIn]),
          (``ISA.X86.EngineWitness.DigestLayout.code, [
            ``ISA.X86.EngineWitness.DigestLayout.codeIn]),
          (``ISA.X86.EngineWitness.DigestLayout.types, [
            ``ISA.X86.EngineWitness.DigestLayout.typesIn]),
          (``ISA.X86.EngineWitness.DigestLayout.hashes, [
            ``ISA.X86.EngineWitness.DigestLayout.hashesIn]),
          (``ISA.X86.EngineWitness.DigestLayout.setup, [
            ``ISA.X86.EngineWitness.DigestLayout.setupIn]),
          (``ISA.X86.EngineWitness.DigestLayout.stackSetup, [
            ``ISA.X86.EngineWitness.DigestLayout.stackSetupIn]),
          (``ISA.X86.EngineWitness.DigestLayout.parser, [
            ``ISA.X86.EngineWitness.DigestLayout.parserIn]),
          (``ISA.X86.EngineWitness.DigestLayout.executeCode, [
            ``ISA.X86.EngineWitness.DigestLayout.executeCodeIn]),
          (``ISA.X86.EngineWitness.DigestLayout.dispatchCode, [
            ``ISA.X86.EngineWitness.DigestLayout.dispatchCodeIn]),
          (``ISA.X86.EngineWitness.DigestLayout.dropCode, [
            ``ISA.X86.EngineWitness.DigestLayout.dropCodeIn]),
          (``ISA.X86.EngineWitness.DigestLayout.codeIn, [
            ``ISA.RV64.EngineWitness.Segment.Installed.mapped]),
          (``ISA.X86.EngineWitness.DigestLayout.parserIn, [
            ``ISA.RV64.EngineWitness.Segment.Installed.records,
            ``ISA.RV64.EngineWitness.Segment.Installed.readField])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.X86.NewEngine.returns_unlessHash, ``ISA.X86.Execute.PushReady.hash160,
          ``ISA.X86.Execute.Hash160Path.item, ``ISA.X86.Execute.dupOne,
          ``ISA.X86.Execute.callHash160, ``ISA.X86.Execute.hashPop, ``ISA.X86.Execute.nipTopAt,
          ``ISA.X86.Execute.hashAllocate, ``ISA.X86.checked_of_decodeAt, ``ISA.X86.returns_block,
          ``ISA.RV64.EngineWitness.Segment.Installed.installed,
          ``ISA.Spend.SplitFixture.entryWith] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.EngineWitness.KeyHash.installedHash then
      for (caller, parts) in [
          (n, [``ISA.X86.EngineWitness.KeyHash.installedSha, ``ISA.Spend.SplitFixture.unlockingIn,
            ``ISA.X86.EngineWitness.KeyHash.ShaAt.request,
            ``ISA.X86.EngineWitness.KeyHash.ShaAt.accept,
            ``ISA.X86.EngineWitness.KeyHash.ShaAt.finish,
            ``ISA.X86.EngineWitness.KeyHash.AfterSha.arrive,
            ``ISA.X86.EngineWitness.KeyHash.ripemdCodeIn,
            ``ISA.X86.EngineWitness.KeyHash.RipemdAt.toWrite,
            ``ISA.X86.EngineWitness.KeyHash.WriteAt.finish,
            ``ISA.X86.EngineWitness.KeyHash.AfterWrite.toSum,
            ``ISA.X86.EngineWitness.KeyHash.SumAt.finish,
            ``ISA.X86.EngineWitness.KeyHash.AfterSum.leave,
            ``ISA.X86.EngineWitness.KeyHash.AfterRipemd.leave,
            ``ISA.X86.EngineWitness.KeyHash.WriteAt.preserve,
            ``ISA.X86.EngineWitness.KeyHash.AfterHash.upper,
            ``ISA.X86.EngineWitness.KeyHash.AfterHash.place,
            ``ISA.X86.EngineWitness.KeyHash.HashLive.publish,
            ``ISA.X86.EngineWitness.KeyHash.RequestAt.origin,
            ``ISA.X86.EngineWitness.KeyHash.FromConstructor.publish]),
          (``ISA.X86.EngineWitness.KeyHash.installedSha, [
            ``ISA.X86.EngineWitness.KeyHash.installedRequest,
            ``ISA.X86.EngineWitness.KeyHash.RequestAt.respondWith,
            ``ISA.X86.EngineWitness.KeyHash.RequestAt.invokeWith,
            ``ISA.X86.EngineWitness.KeyHash.RequestAt.enteredHash,
            ``ISA.X86.EngineWitness.KeyHash.HashAt.toSha,
            ``ISA.X86.EngineWitness.KeyHash.HashAt.enteredSha,
            ``ISA.X86.EngineWitness.KeyHash.DigestCall.upper,
            ``ISA.X86.EngineWitness.KeyHash.ShaCall.upper,
            ``ISA.X86.EngineWitness.DigestLayout.hashesIn,
            ``ISA.X86.EngineWitness.DigestLayout.typesIn]),
          (``ISA.X86.EngineWitness.KeyHash.HashThrough.continueWith, [
            ``ISA.X86.EngineWitness.KeyHash.HashThroughIn.continueWith]),
          (``ISA.X86.EngineWitness.KeyHash.FromConstructor.publish, [
            ``ISA.X86.EngineWitness.KeyHash.FromConstructor.after,
            ``ISA.X86.EngineWitness.KeyHash.publishedRead,
            ``ISA.X86.EngineWitness.KeyHash.FixedRead.held,
            ``ISA.X86.EngineWitness.KeyHash.FixedRead.apart,
            ``ISA.X86.EngineWitness.KeyHash.FixedRead.dup]),
          (``ISA.X86.EngineWitness.KeyHash.ripemdCodeIn, [
            ``ISA.X86.EngineWitness.DigestLayout.codeIn])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.X86.NewEngine.returns_unlessHash, ``ISA.X86.Execute.executePairDupHolding,
          ``ISA.X86.Execute.callHash160, ``ISA.X86.Execute.hashPop, ``ISA.X86.Execute.hashAllocate,
          ``ISA.X86.EngineWitness.KeyHash.digestReply, ``ISA.DigestInfo.amd64,
          ``ISA.X86.Execute.invokeHash, ``ISA.X86.Execute.invokeSha,
          ``ISA.X86.EngineWitness.KeyHash.shaReply, ``ISA.X86.EngineWitness.KeyHash.writeReply,
          ``ISA.X86.EngineWitness.KeyHash.sumReply, ``BtcLean.Sha256.sha256,
          ``BtcLean.Ripemd160.ripemd160, ``ISA.X86.checked_of_decodeAt, ``ISA.X86.returns_block] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.Execute.enterBase then
      for (caller, parts) in [
          (n, [``ISA.X86.Execute.saveSignature_framed, ``ISA.X86.Execute.saveCheckSig,
            ``ISA.X86.Execute.selectLegacy, ``ISA.X86.Execute.prepareObjects,
            ``ISA.X86.Execute.callBaseVerifier]),
          (``ISA.X86.Execute.prepareObjects, [``ISA.X86.Execute.clearObject,
            ``ISA.X86.Execute.nextVerifier, ``ISA.X86.Execute.SignatureRegs.trans,
            ``ISA.X86.Eval.preserve]),
          (``ISA.X86.Execute.clearObject, [``ISA.X86.Execute.verifierCode_eq, ``ISA.region_mapped,
            ``ISA.X86.Execute.clearVerifierLoop]),
          (``ISA.X86.Execute.clearVerifierLoop, [
            ``ISA.X86.Execute.clearEnd, ``ISA.Core.Copy.run])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.X86.Execute.clearVerifierGroup, ``ISA.X86.checked_of_decodeAt,
          ``ISA.X86.checked_arrives_block, ``ISA.SpendImages.btcdAMD64OpcodeCheckSig,
          ``ISA.SpendImages.btcdAMD64NewBaseSigVerifierBase] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.EngineWitness.KeyHash.installedEqual then
      for (caller, parts) in [
          (n, [``ISA.X86.EngineWitness.KeyHash.installedReady,
            ``ISA.X86.EngineWitness.KeyHash.installedInputs,
            ``ISA.X86.EngineWitness.KeyHash.HashOrigin.enterEqual,
            ``ISA.X86.EngineWitness.KeyHash.FromConstructor.handler,
            ``ISA.X86.EngineWitness.KeyHash.EqualCall.both,
            ``ISA.X86.EngineWitness.KeyHash.BothTaken.compare,
            ``ISA.X86.EngineWitness.KeyHash.ComparisonAt.placeIn,
            ``ISA.X86.EngineWitness.KeyHash.EqualityResult.testIn,
            ``ISA.X86.EngineWitness.KeyHash.TestedEqual.branch,
            ``ISA.X86.EngineWitness.KeyHash.verifyFieldsIn]),
          (``ISA.X86.EngineWitness.KeyHash.installedReady, [
            ``ISA.X86.EngineWitness.KeyHash.installedHash,
            ``ISA.X86.EngineWitness.KeyHash.HashThroughIn.continueWith,
            ``ISA.X86.EngineWitness.KeyHash.HashBack.againFramed,
            ``ISA.X86.EngineWitness.KeyHash.HashOrigin.equalReadyFramed,
            ``ISA.X86.EngineWitness.KeyHash.FromConstructor.push,
            ``ISA.X86.EngineWitness.KeyHash.HashOrigin.push,
            ``ISA.X86.EngineWitness.KeyHash.equalCodeIn]),
          (``ISA.X86.EngineWitness.KeyHash.installedInputs, [``ISA.Spend.SplitFixture.unlockingIn,
            ``ISA.Spend.SplitFixture.lockingIn]),
          (``ISA.X86.EngineWitness.KeyHash.FromConstructor.handler, [
            ``ISA.X86.EngineWitness.KeyHash.FromConstructor.after,
            ``ISA.X86.EngineWitness.KeyHash.FixedRead.counted]),
          (``ISA.X86.EngineWitness.KeyHash.FromConstructor.push, [
            ``ISA.X86.EngineWitness.KeyHash.FromConstructor.after,
            ``ISA.X86.EngineWitness.KeyHash.FixedRead.dup]),
          (``ISA.X86.EngineWitness.KeyHash.EqualThroughIn.continueWith, [
            ``ISA.X86.EngineWitness.KeyHash.HashThroughIn.continueWith])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.X86.NewEngine.returns_unlessHash, ``ISA.X86.Execute.executePairDupHolding,
          ``ISA.X86.Execute.invokeHash, ``ISA.X86.EngineWitness.KeyHash.shaReply,
          ``ISA.X86.EngineWitness.KeyHash.writeReply, ``ISA.X86.EngineWitness.KeyHash.sumReply,
          ``ISA.X86.Execute.memEqual, ``ISA.X86.Execute.equalByte, ``ISA.X86.Execute.verifyPop,
          ``ISA.X86.checked_of_decodeAt, ``ISA.X86.returns_block] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.EngineWitness.KeyHash.baseVerifier then
      for (caller, parts) in [
          (n, [``ISA.X86.EngineWitness.KeyHash.baseVerifierIn,
            ``ISA.RV64.EngineWitness.Segment.Installed.stock]),
          (``ISA.X86.EngineWitness.KeyHash.baseVerifierIn, [
            ``ISA.X86.EngineWitness.KeyHash.CheckSigThroughIn.continueWith,
            ``ISA.X86.EngineWitness.KeyHash.installedCheckSig,
            ``ISA.X86.EngineWitness.KeyHash.CheckSigCall.verifier]),
          (``ISA.X86.EngineWitness.KeyHash.CheckSigCall.verifier, [
            ``ISA.X86.EngineWitness.KeyHash.CheckSigCall.popped,
            ``ISA.X86.EngineWitness.KeyHash.CheckSigPopped.base,
            ``ISA.X86.EngineWitness.KeyHash.baseFrame,
            ``ISA.X86.EngineWitness.KeyHash.CheckSigCode.ofImage, ``ISA.Scan.Framed.byte]),
          (``ISA.X86.EngineWitness.KeyHash.CheckSigPopped.base, [
            ``ISA.X86.EngineWitness.KeyHash.FromConstructor.taken,
            ``ISA.X86.EngineWitness.KeyHash.FromConstructor.legacy, ``ISA.X86.Execute.enterBase,
            ``ISA.X86.EngineWitness.KeyHash.CheckTaken.trace]),
          (``ISA.X86.EngineWitness.KeyHash.FromConstructor.legacy, [
            ``ISA.X86.EngineWitness.KeyHash.FromConstructor.engine,
            ``ISA.X86.NewEngine.completed_noWitness, ``ISA.X86.NewEngine.stacksModel_flags]),
          (``ISA.X86.EngineWitness.KeyHash.FromConstructor.engine, [
            ``ISA.X86.Execute.returnedFrame, ``ISA.RV64.NewEngine.EngineBytes.read]),
          (``ISA.X86.EngineWitness.KeyHash.FromConstructor.taken, [
            ``ISA.X86.EngineWitness.KeyHash.FromConstructor.after,
            ``ISA.X86.EngineWitness.KeyHash.CheckTaken.keep]),
          (``ISA.X86.EngineWitness.KeyHash.baseFrame, [``ISA.X86.Execute.saveSignature_framed]),
          (``ISA.X86.EngineWitness.KeyHash.installedCheckSig, [
            ``ISA.X86.EngineWitness.KeyHash.installedEqual,
            ``ISA.X86.EngineWitness.KeyHash.EqualThroughIn.continueWith,
            ``ISA.X86.EngineWitness.KeyHash.TestedEqual.resume,
            ``ISA.X86.EngineWitness.KeyHash.TestedEqual.finish,
            ``ISA.X86.EngineWitness.KeyHash.VerifiedEqual.leave,
            ``ISA.X86.EngineWitness.KeyHash.EqualReturns.advanceFramed,
            ``ISA.X86.EngineWitness.KeyHash.CheckReady.dispatch,
            ``ISA.X86.EngineWitness.KeyHash.CheckSigCall.loadedIn,
            ``ISA.X86.EngineWitness.KeyHash.FromConstructor.compared,
            ``ISA.X86.EngineWitness.KeyHash.FromConstructor.handler]),
          (``ISA.X86.EngineWitness.KeyHash.FromConstructor.compared, [
            ``ISA.X86.EngineWitness.KeyHash.FromConstructor.after,
            ``ISA.X86.EngineWitness.KeyHash.VerifiedEqual.higher])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.X86.NewEngine.returns_unlessHash, ``ISA.X86.Execute.executePairDupHolding,
          ``ISA.X86.Execute.memEqual, ``ISA.X86.Execute.verifyPop,
          ``ISA.X86.Execute.PushReady.checkSig, ``ISA.X86.Execute.checkFirst,
          ``ISA.X86.Execute.checkSecond, ``ISA.X86.Execute.selectLegacy,
          ``ISA.X86.Execute.prepareObjects, ``ISA.X86.Execute.callBaseVerifier,
          ``ISA.X86.checked_of_decodeAt, ``ISA.X86.returns_block] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.EngineWitness.KeyHash.verifierTransaction_of_weight then
      for (caller, parts) in [
          (n, [``ISA.X86.EngineWitness.KeyHash.verifierTransaction,
            ``ISA.Spend.TxLimits.of_weight]),
          (``ISA.X86.EngineWitness.KeyHash.verifierTransaction, [
            ``ISA.X86.EngineWitness.KeyHash.baseVerifierIn,
            ``ISA.X86.EngineWitness.KeyHash.CheckSigThroughIn.continueWith,
            ``ISA.X86.EngineWitness.KeyHash.verifierInstalled,
            ``ISA.X86.EngineWitness.KeyHash.verifierCode,
            ``ISA.X86.EngineWitness.KeyHash.transactionKept, ``ISA.Spend.TxFixture.bodyAt,
            ``ISA.Spend.SplitFixture.lockingIn,
            ``ISA.X86.EngineWitness.KeyHash.FromConstructor.moved,
            ``ISA.X86.EngineWitness.KeyHash.FromConstructor.transaction,
            ``ISA.X86.EngineWitness.KeyHash.BaseVerifier.index,
            ``ISA.X86.EngineWitness.KeyHash.FromConstructor.scripts,
            ``ISA.X86.EngineWitness.KeyHash.FromConstructor.caches]),
          (``ISA.X86.EngineWitness.KeyHash.verifierInstalled, [
            ``ISA.X86.EngineWitness.KeyHash.verifierFits,
            ``ISA.RV64.EngineWitness.Segment.Installed.overlay,
            ``ISA.RV64.EngineWitness.Segment.Installed.subset,
            ``ISA.Spend.SplitFixture.parts_subset]),
          (``ISA.X86.EngineWitness.KeyHash.FromConstructor.moved, [
            ``ISA.X86.EngineWitness.KeyHash.FromConstructor.transaction,
            ``ISA.Spend.TxFixture.BodyAt.moved, ``ISA.Spend.TxFixture.Kept.read]),
          (``ISA.X86.EngineWitness.KeyHash.FromConstructor.transaction, [
            ``ISA.X86.EngineWitness.KeyHash.FromConstructor.prefix,
            ``ISA.X86.NewEngine.completed_input, ``ISA.X86.EngineWitness.KeyHash.completedWord]),
          (``ISA.X86.EngineWitness.KeyHash.FromConstructor.prefix, [
            ``ISA.X86.EngineWitness.KeyHash.FromConstructor.engine]),
          (``ISA.X86.EngineWitness.KeyHash.BaseVerifier.index, [
            ``ISA.X86.EngineWitness.KeyHash.baseFrame,
            ``ISA.X86.EngineWitness.KeyHash.CheckTaken.keep]),
          (``ISA.X86.EngineWitness.KeyHash.FromConstructor.scripts, [
            ``ISA.X86.Execute.returnedFrame, ``ISA.X86.NewEngine.Success.headers]),
          (``ISA.X86.EngineWitness.KeyHash.verifierCode, [
            ``ISA.RV64.EngineWitness.Segment.Installed.mapped])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.X86.NewEngine.returns_unlessHash, ``ISA.X86.Execute.executePairDupHolding,
          ``ISA.X86.Execute.memEqual, ``ISA.X86.Execute.verifyPop,
          ``ISA.X86.Execute.PushReady.checkSig, ``ISA.X86.Execute.checkFirst,
          ``ISA.X86.Execute.checkSecond, ``ISA.X86.Execute.selectLegacy,
          ``ISA.X86.Execute.prepareObjects, ``ISA.X86.Execute.callBaseVerifier,
          ``ISA.Spend.TxRecord.inputsAt, ``ISA.Spend.TxRecord.outputsAt,
          ``ISA.X86.checked_of_decodeAt, ``ISA.X86.returns_block] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.Execute.enterValueParser then
      for (caller, parts) in [
          (n, [``ISA.X86.Execute.callBaseParser, ``ISA.X86.Execute.callValueParser,
            ``ISA.X86.Execute.BaseParserCall.frame, ``ISA.X86.Execute.ValueParserCall.frame,
            ``ISA.X86.Execute.ParserArgs.trans, ``ISA.X86.Eval.preserve]),
          (``ISA.X86.Execute.callBaseParser, [``ISA.X86.Execute.baseStart,
            ``ISA.X86.Execute.prepareBase, ``ISA.X86.Execute.invokeBaseParser,
            ``ISA.X86.Execute.VerifierRegs.arguments, ``ISA.X86.Execute.ParserArgs.trans]),
          (``ISA.X86.Execute.prepareBase, [``ISA.X86.Execute.clearVerifierLoop,
            ``ISA.X86.Execute.baseLoop_eq, ``ISA.X86.Execute.selectBaseRecord,
            ``ISA.X86.Execute.clearParserAt, ``ISA.X86.Execute.recordCode_eq,
            ``ISA.region_mapped]),
          (``ISA.X86.Execute.callValueParser, [``ISA.X86.Execute.parserStart,
            ``ISA.X86.Execute.selectParserRecord, ``ISA.X86.Execute.clearParserAt,
            ``ISA.X86.Execute.recordCode_eq, ``ISA.X86.Execute.invokeByteParser,
            ``ISA.X86.Execute.VerifierRegs.arguments]),
          (``ISA.X86.Execute.clearParserAt, [``ISA.X86.Execute.clearRecord, ``ISA.region_mapped]),
          (``ISA.X86.Execute.clearVerifierLoop, [``ISA.X86.Execute.clearEnd, ``ISA.Core.Copy.run]),
          (``ISA.X86.Execute.clearGroup, [``ISA.X86.Execute.clearVerifierGroup]),
          (``ISA.X86.Execute.BaseParserCall.frame, [``ISA.X86.Execute.baseSaved,
            ``ISA.Scan.Framed.write]),
          (``ISA.X86.Execute.ValueParserCall.frame, [``ISA.X86.Execute.parserSaved,
            ``ISA.Scan.Framed.write])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.X86.Execute.clearVerifierGroup, ``ISA.X86.Execute.VerifierRegs.trans,
          ``ISA.SpendImages.btcdAMD64NewBaseSigVerifier,
          ``ISA.SpendImages.btcdAMD64ParseBaseSigVerifier,
          ``ISA.SpendImages.btcdAMD64ParseBaseSigAndPubkeyBase, ``ISA.X86.checked_of_decodeAt,
          ``ISA.X86.checked_arrives_block] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.EngineWitness.KeyHash.verifierParser_of_weight then
      for (caller, parts) in [
          (n, [``ISA.X86.EngineWitness.KeyHash.verifierParser, ``ISA.Spend.TxLimits.of_weight]),
          (``ISA.X86.EngineWitness.KeyHash.verifierParser, [
            ``ISA.X86.EngineWitness.KeyHash.verifierTransaction,
            ``ISA.X86.EngineWitness.KeyHash.CheckSigThroughIn.continueWith,
            ``ISA.X86.EngineWitness.KeyHash.VerifierContext.invoke,
            ``ISA.X86.EngineWitness.KeyHash.ParserPath.inputs,
            ``ISA.X86.EngineWitness.KeyHash.ParserPath.kept,
            ``ISA.X86.EngineWitness.KeyHash.ParserPath.fixed,
            ``ISA.X86.EngineWitness.KeyHash.transactionKept, ``ISA.Spend.TxFixture.bodyAt,
            ``ISA.X86.EngineWitness.KeyHash.FromConstructor.moved,
            ``ISA.X86.EngineWitness.KeyHash.FromConstructor.legacy]),
          (``ISA.X86.EngineWitness.KeyHash.VerifierContext.invoke, [
            ``ISA.X86.Execute.enterValueParser, ``ISA.X86.EngineWitness.KeyHash.CheckSigCode.base,
            ``ISA.X86.EngineWitness.KeyHash.CheckSigCode.guard,
            ``ISA.X86.EngineWitness.KeyHash.VerifierContext.code]),
          (``ISA.X86.EngineWitness.KeyHash.ParserPath.inputs, [``ISA.X86.Execute.PushItem.source,
            ``ISA.X86.Execute.PushItem.readable, ``ISA.Spend.PushSequence.bounds,
            ``ISA.Spend.PushSequence.pairLength, ``ISA.Scan.Framed.byte]),
          (``ISA.X86.EngineWitness.KeyHash.ParserPath.fixed, [
            ``ISA.X86.EngineWitness.KeyHash.FromConstructor.after,
            ``ISA.X86.EngineWitness.KeyHash.FixedRead.apart]),
          (``ISA.X86.EngineWitness.KeyHash.ParserPath.links, [``ISA.Scan.read_eight,
            ``ISA.X86.Execute.baseSaved, ``ISA.X86.Execute.parserSaved]),
          (``ISA.X86.EngineWitness.KeyHash.ParserPath.saved, [``ISA.Scan.read_eight,
            ``ISA.X86.Execute.parserSaved])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.X86.NewEngine.returns_unlessHash, ``ISA.X86.Execute.executePairDupHolding,
          ``ISA.X86.Execute.memEqual, ``ISA.X86.Execute.verifyPop,
          ``ISA.X86.Execute.PushReady.checkSig, ``ISA.X86.Execute.checkFirst,
          ``ISA.X86.Execute.checkSecond, ``ISA.X86.Execute.enterBase,
          ``ISA.X86.Execute.prepareBase, ``ISA.X86.Execute.callBaseParser,
          ``ISA.X86.Execute.callValueParser, ``ISA.X86.Execute.clearRecord,
          ``ISA.X86.Execute.clearVerifierGroup, ``ISA.X86.checked_arrives_block,
          ``ISA.X86.checked_of_decodeAt, ``ISA.Spend.TxRecord.inputsAt,
          ``ISA.Spend.TxRecord.outputsAt] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.EngineWitness.KeyHash.verifierEncoding_of_weight then
      for (caller, parts) in [
          (n, [``ISA.X86.EngineWitness.KeyHash.verifierEncoding, ``ISA.Spend.TxLimits.of_weight]),
          (``ISA.X86.EngineWitness.KeyHash.verifierEncoding, [
            ``ISA.X86.EngineWitness.KeyHash.verifierParser,
            ``ISA.X86.EngineWitness.KeyHash.CheckSigThroughIn.continueWith,
            ``ISA.X86.EngineWitness.KeyHash.ParserEntry.encoding,
            ``ISA.X86.EngineWitness.KeyHash.ParserEntry.separated,
            ``ISA.X86.EngineWitness.KeyHash.ParserSlice.kept,
            ``ISA.X86.EngineWitness.KeyHash.ParserSlice.checkedPrefix,
            ``ISA.X86.Execute.EncodingCall.frame, ``ISA.Spend.TxFixture.bodyAt,
            ``ISA.X86.EngineWitness.KeyHash.FromConstructor.moved]),
          (``ISA.X86.EngineWitness.KeyHash.ParserEntry.encoding, [
            ``ISA.X86.EngineWitness.KeyHash.ParserSlice.last,
            ``ISA.X86.EngineWitness.KeyHash.ParserEntry.separated, ``ISA.X86.Execute.callEncoding,
            ``ISA.X86.EngineWitness.KeyHash.encodingSaved]),
          (``ISA.X86.EngineWitness.KeyHash.ParserSlice.last, [
            ``ISA.X86.EngineWitness.KeyHash.ParserSlice.prefix,
            ``BtcLean.Impl.Btcd.RiscV.readByte]),
          (``ISA.X86.Execute.callEncoding, [``ISA.X86.Execute.valueStart,
            ``ISA.X86.Execute.saveValues, ``ISA.X86.Execute.valueFields_framed,
            ``ISA.X86.Execute.readHashType, ``ISA.X86.Execute.invokeEncoding]),
          (``ISA.X86.Execute.valueStart, [``ISA.X86.Execute.lastOffset,
            ``ISA.X86.checked_arrives_block]),
          (``ISA.X86.Execute.saveValues, [``ISA.X86.checked_arrives_block]),
          (``ISA.X86.Execute.readHashType, [``ISA.region_mapped, ``ISA.X86.checked_arrives_block]),
          (``ISA.X86.Execute.invokeEncoding, [``ISA.region_mapped,
            ``ISA.X86.checked_arrives_block])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.X86.NewEngine.returns_unlessHash, ``ISA.X86.Execute.executePairDupHolding,
          ``ISA.X86.Execute.memEqual, ``ISA.X86.Execute.verifyPop,
          ``ISA.X86.Execute.PushReady.checkSig, ``ISA.X86.Execute.checkFirst,
          ``ISA.X86.Execute.checkSecond, ``ISA.X86.Execute.enterBase,
          ``ISA.X86.Execute.enterValueParser, ``ISA.X86.checked_arrives_block,
          ``ISA.X86.checked_of_decodeAt, ``ISA.Spend.TxRecord.inputsAt,
          ``ISA.Spend.TxRecord.outputsAt] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.EngineWitness.KeyHash.verifierKey_of_weight then
      for (caller, parts) in [
          (n, [``ISA.X86.EngineWitness.KeyHash.verifierKey, ``ISA.Spend.TxLimits.of_weight]),
          (``ISA.X86.EngineWitness.KeyHash.verifierKey, [
            ``ISA.X86.EngineWitness.KeyHash.verifierEncoding,
            ``ISA.X86.EngineWitness.KeyHash.CheckSigThroughIn.continueWith,
            ``ISA.X86.EngineWitness.KeyHash.EncodingEntry.parseKey,
            ``ISA.X86.EngineWitness.KeyHash.EncodingState.kept,
            ``ISA.X86.EngineWitness.KeyHash.ParserEntry.separated, ``ISA.Spend.TxFixture.bodyAt,
            ``ISA.X86.EngineWitness.KeyHash.FromConstructor.moved]),
          (``ISA.X86.EngineWitness.KeyHash.EncodingEntry.parseKey, [
            ``ISA.X86.EngineWitness.KeyHash.EncodingEntry.keyCall,
            ``ISA.X86.EngineWitness.KeyHash.EncodingState.check,
            ``ISA.X86.Execute.invokeKeyParsing,
            ``ISA.X86.EngineWitness.KeyHash.EncodingState.after]),
          (``ISA.X86.EngineWitness.KeyHash.EncodingEntry.keyCall, [
            ``ISA.X86.EngineWitness.KeyHash.EncodingEntry.state,
            ``ISA.X86.EngineWitness.KeyHash.EncodingState.check,
            ``ISA.X86.Execute.invokeKeyEncoding,
            ``ISA.X86.EngineWitness.KeyHash.EncodingState.after]),
          (``ISA.X86.EngineWitness.KeyHash.EncodingState.check, [
            ``ISA.X86.Execute.EncodingSite.checked,
            ``ISA.X86.EngineWitness.KeyHash.EncodingState.after,
            ``ISA.X86.Execute.EncodingReturned.frame]),
          (``ISA.X86.Execute.EncodingSite.checked, [``ISA.X86.Execute.EncodingSite.path,
            ``ISA.X86.Execute.EncodingSite.regions, ``ISA.X86.Execute.encodingReturn]),
          (``ISA.X86.Execute.EncodingSite.regions, [``ISA.X86.Execute.encodingCode_eq,
            ``ISA.X86.Execute.encodingTail_eq, ``ISA.region_mapped]),
          (``ISA.X86.Execute.EncodingSite.path, [``ISA.X86.Execute.EncodingSite.enter,
            ``ISA.X86.Execute.EncodingSite.regions, ``ISA.X86.Execute.encodingStart,
            ``ISA.X86.Execute.EncodingSite.clear]),
          (``ISA.X86.Execute.EncodingSite.enter, [``ISA.X86.checked_arrives_block]),
          (``ISA.X86.Execute.encodingStart, [``ISA.X86.checked_arrives_block]),
          (``ISA.X86.Execute.EncodingSite.clear, [``ISA.X86.checked_arrives_block]),
          (``ISA.X86.Execute.invokeKeyEncoding, [``ISA.region_mapped,
            ``ISA.X86.checked_arrives_block]),
          (``ISA.X86.Execute.invokeKeyParsing, [``ISA.region_mapped,
            ``ISA.X86.checked_arrives_block])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.X86.NewEngine.returns_unlessHash, ``ISA.X86.Execute.executePairDupHolding,
          ``ISA.X86.Execute.memEqual, ``ISA.X86.Execute.verifyPop,
          ``ISA.X86.Execute.PushReady.checkSig, ``ISA.X86.Execute.enterBase,
          ``ISA.X86.Execute.enterValueParser, ``ISA.X86.Execute.callEncoding,
          ``ISA.X86.Execute.readHashType, ``ISA.X86.Execute.encodingReturn,
          ``ISA.X86.checked_arrives_block, ``ISA.X86.checked_of_decodeAt,
          ``ISA.Spend.TxRecord.inputsAt, ``ISA.Spend.TxRecord.outputsAt] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.EngineWitness.KeyHash.verifierParsed_of_weight then
      for (caller, parts) in [
          (n, [``ISA.X86.EngineWitness.KeyHash.verifierParsed, ``ISA.Spend.TxLimits.of_weight]),
          (``ISA.X86.EngineWitness.KeyHash.verifierParsed, [
            ``ISA.X86.EngineWitness.KeyHash.verifierKey,
            ``ISA.X86.EngineWitness.KeyHash.CheckSigThroughIn.continueWith,
            ``ISA.X86.EngineWitness.KeyHash.KeyParserEntry.branch]),
          (``ISA.X86.EngineWitness.KeyHash.KeyParserEntry.branch, [
            ``ISA.X86.EngineWitness.KeyHash.KeyParserEntry.request,
            ``ISA.X86.EngineWitness.KeyHash.KeyParserEntry.answer,
            ``ISA.X86.EngineWitness.KeyHash.parseAnswer, ``ISA.X86.Execute.branchKey,
            ``ISA.X86.EngineWitness.KeyHash.ParseHeld.answer,
            ``ISA.X86.EngineWitness.KeyHash.ParseHeld.request,
            ``ISA.X86.EngineWitness.KeyHash.ParseHeld.parseSignature]),
          (``ISA.X86.EngineWitness.KeyHash.KeyParserEntry.request, [
            ``ISA.X86.EngineWitness.KeyHash.parseAccess]),
          (``ISA.X86.EngineWitness.KeyHash.KeyParserEntry.answer, [
            ``ISA.X86.EngineWitness.KeyHash.parseReply, ``ISA.ShaReply.reads]),
          (``ISA.X86.EngineWitness.KeyHash.ParseHeld.request, [
            ``ISA.X86.EngineWitness.KeyHash.ParseHeld.slices,
            ``ISA.X86.EngineWitness.KeyHash.parseAccess,
            ``ISA.X86.EngineWitness.KeyHash.ParserSlice.prefix]),
          (``ISA.X86.EngineWitness.KeyHash.ParseHeld.slices, [
            ``ISA.X86.EngineWitness.KeyHash.ParserEntry.separatedAt]),
          (``ISA.X86.EngineWitness.KeyHash.ParserEntry.separated, [
            ``ISA.X86.EngineWitness.KeyHash.ParserEntry.separatedAt]),
          (``ISA.X86.EngineWitness.KeyHash.ParseHeld.parseSignature, [
            ``ISA.X86.EngineWitness.KeyHash.parseAnswer,
            ``ISA.X86.EngineWitness.KeyHash.signatureAnswer,
            ``ISA.X86.EngineWitness.KeyHash.ParseHeld.answer]),
          (``ISA.X86.EngineWitness.KeyHash.signatureAnswer, [
            ``ISA.X86.EngineWitness.KeyHash.parseReply, ``ISA.ShaReply.reads]),
          (``ISA.X86.EngineWitness.KeyHash.parseReply, [``ISA.Spend.keyParses,
            ``ISA.Spend.signatureParses, ``ISA.ShaReply.argument,
            ``ISA.X86.EngineWitness.KeyHash.parseEffect]),
          (``ISA.Spend.keyParses, [``BtcLean.Secp256k1.parseSec1]),
          (``ISA.Spend.signatureParses, [``BtcLean.Secp256k1.Der.parseLax,
            ``BtcLean.Secp256k1.groupOrder]),
          (``ISA.X86.EngineWitness.KeyHash.parseAnswer, [
            ``ISA.X86.EngineWitness.KeyHash.parsePointer,
            ``ISA.X86.EngineWitness.KeyHash.parseKeep,
            ``ISA.X86.EngineWitness.KeyHash.parseFrame]),
          (``ISA.X86.Execute.branchKey, [``ISA.region_mapped, ``ISA.X86.checked_arrives_block])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.X86.NewEngine.returns_unlessHash, ``ISA.X86.Execute.executePairDupHolding,
          ``ISA.X86.Execute.memEqual, ``ISA.X86.Execute.verifyPop,
          ``ISA.X86.Execute.PushReady.checkSig, ``ISA.X86.Execute.enterBase,
          ``ISA.X86.Execute.enterValueParser, ``ISA.X86.Execute.callEncoding,
          ``ISA.X86.Execute.readHashType, ``ISA.X86.Execute.encodingReturn,
          ``ISA.X86.checked_arrives_block, ``ISA.X86.checked_of_decodeAt,
          ``ISA.Spend.TxRecord.inputsAt, ``ISA.Spend.TxRecord.outputsAt,
          ``ISA.X86.Execute.invokeKeyParsing, ``ISA.Spend.keyParses,
          ``ISA.Spend.signatureParses] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.EngineWitness.KeyHash.verifierReturned_of_weight then
      for (caller, parts) in [
          (n, [``ISA.X86.EngineWitness.KeyHash.verifierReturned, ``ISA.Spend.TxLimits.of_weight]),
          (``ISA.X86.EngineWitness.KeyHash.verifierReturned, [
            ``ISA.X86.EngineWitness.KeyHash.verifierParsed,
            ``ISA.X86.EngineWitness.KeyHash.verifierDataInstalled,
            ``ISA.X86.EngineWitness.KeyHash.CheckSigThroughIn.continueWith,
            ``ISA.X86.EngineWitness.KeyHash.Parsed.continueWith,
            ``ISA.X86.EngineWitness.KeyHash.ParseExit.returns]),
          (``ISA.X86.EngineWitness.KeyHash.verifierDataInstalled, [
            ``ISA.X86.EngineWitness.KeyHash.verifierFits, ``ISA.Spend.SplitFixture.ordered,
            ``ISA.RV64.EngineWitness.Segment.Installed.subset,
            ``ISA.RV64.EngineWitness.Segment.Installed.overlay]),
          (``ISA.X86.EngineWitness.KeyHash.verifierSegments, [
            ``ISA.X86.EngineWitness.KeyHash.verifierImages,
            ``ISA.X86.EngineWitness.KeyHash.verifierData]),
          (``ISA.X86.EngineWitness.KeyHash.verifierData, [
            ``ISA.SpendImages.btcdAMD64ErrECDSAParse, ``ISA.SpendImages.btcdAMD64ErrorStringITab,
            ``ISA.SpendImages.btcdAMD64ECDSAParseError,
            ``ISA.SpendImages.btcdAMD64ECDSAParseText]),
          (``ISA.X86.EngineWitness.KeyHash.ParseExit.returns, [
            ``ISA.X86.EngineWitness.KeyHash.parseIssue, ``ISA.X86.Execute.parseError,
            ``ISA.X86.Execute.parseResult, ``ISA.X86.EngineWitness.KeyHash.ParseHeld.kept]),
          (``ISA.X86.EngineWitness.KeyHash.parseIssue, [``ISA.Core.Heap.Preserved.mapped,
            ``ISA.RV64.EngineWitness.Segment.Installed.mapped, ``Btcd.RiscV.Text.readText]),
          (``ISA.X86.EngineWitness.KeyHash.ParseReturned.rejected, [
            ``ISA.X86.EngineWitness.KeyHash.ParseReturned.accepted,
            ``ISA.Spend.verifyEncoded_of_failed_parse]),
          (``ISA.X86.Execute.parseError, [``ISA.X86.returns_block]),
          (``ISA.X86.Execute.parseResult, [``ISA.X86.returns_block,
            ``ISA.X86.Execute.parseError])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.X86.NewEngine.returns_unlessHash, ``ISA.X86.Execute.executePairDupHolding,
          ``ISA.X86.Execute.memEqual, ``ISA.X86.Execute.verifyPop,
          ``ISA.X86.Execute.PushReady.checkSig, ``ISA.X86.Execute.enterBase,
          ``ISA.X86.Execute.enterValueParser, ``ISA.X86.Execute.callEncoding,
          ``ISA.X86.Execute.readHashType, ``ISA.X86.Execute.encodingReturn,
          ``ISA.X86.checked_arrives_block, ``ISA.X86.checked_of_decodeAt,
          ``ISA.Spend.TxRecord.inputsAt, ``ISA.Spend.TxRecord.outputsAt, ``ISA.X86.returns_block,
          ``ISA.X86.Execute.branchKey, ``ISA.Spend.keyParses, ``ISA.Spend.signatureParses,
          ``ISA.ShaReply.reads] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.EngineWitness.KeyHash.dispatch then
      for (caller, parts) in [
          (n, [``ISA.X86.EngineWitness.KeyHash.reach, ``ISA.X86.EngineWitness.KeyHash.toHash,
            ``ISA.X86.EngineWitness.DupLayout.dispatchCode]),
          (``ISA.X86.EngineWitness.KeyHash.toHash, [``ISA.X86.EngineWitness.KeyHash.toHashFrom]),
          (``ISA.X86.EngineWitness.KeyHash.toHashFrom, [``ISA.X86.Execute.PushReady.hash160,
            ``ISA.X86.Execute.Hash160Path.item]),
          (``ISA.X86.Execute.PushReady.hash160, [``ISA.X86.Execute.PushReady.enterCounted,
            ``ISA.X86.Execute.AtCounted.hash160]),
          (``ISA.X86.Execute.PushReady.enterCounted, [``ISA.X86.Execute.PushReady.enterCountedUsing,
            ``ISA.X86.Execute.enabledRange]),
          (``ISA.X86.Execute.PushReady.enterCountedUsing, [``ISA.X86.Execute.PushReady.readOne,
            ``ISA.X86.Execute.ReadOpcode.oneCall, ``ISA.X86.Execute.ReadOpcode.readContext,
            ``ISA.X86.Execute.countEnabled, ``ISA.X86.Execute.OpcodeCall.countedUsing,
            ``ISA.X86.Execute.Handler.countedFields]),
          (``ISA.X86.Execute.countedRange, [``ISA.X86.Execute.enabledRange,
            ``ISA.X86.Execute.countEnabled]),
          (``ISA.X86.Execute.OpcodeCall.countedWith, [``ISA.X86.Execute.OpcodeCall.countedUsing]),
          (``ISA.X86.Execute.AtCounted.hash160, [``ISA.X86.Execute.hash160Target,
            ``ISA.X86.Execute.callHash160]),
          (``ISA.X86.Execute.countedAt, [``ISA.X86.Execute.countedRange]),
          (``ISA.X86.Execute.PushReady.readDup, [``ISA.X86.Execute.PushReady.readOne]),
          (``ISA.X86.Execute.ReadOpcode.dupCall, [``ISA.X86.Execute.ReadOpcode.oneCall]),
          (``ISA.X86.Execute.ReadOpcode.dupContext, [``ISA.X86.Execute.ReadOpcode.readContext])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.X86.Execute.executePairDup, ``ISA.X86.Execute.dupOne,
          ``ISA.X86.Execute.AtJumpWith.run, ``ISA.X86.Execute.Hash160Entry.item,
          ``ISA.X86.Execute.countedRange, ``ISA.X86.Execute.OpcodeCall.countedWith,
          ``ISA.X86.Execute.PushItem.keep, ``ISA.SpendImages.btcdAMD64OpcodeHash160Base,
          ``ISA.SpendImages.btcdAMD64OpcodeTargets, ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.EngineWitness.KeyHash.selected then
      for (entry, parts) in [
          (n, [``ISA.X86.EngineWitness.KeyHash.selectedBytes]),
          (``ISA.X86.EngineWitness.KeyHash.selectedBytes, [``ISA.X86.EngineWitness.KeyHash.reach,
            ``ISA.Spend.SplitFixture.unlocking, ``ISA.Spend.SplitFixture.locking]),
          (``ISA.X86.EngineWitness.KeyHash.reach, [``ISA.X86.NewEngine.returns_unlessHash,
            ``ISA.X86.Execute.executePairDup, ``ISA.X86.EngineWitness.DupLayout.setup,
            ``ISA.X86.EngineWitness.DupLayout.stackSetup, ``ISA.X86.EngineWitness.DupLayout.entry,
            ``ISA.X86.EngineWitness.DupLayout.parser, ``ISA.X86.EngineWitness.DupLayout.helper,
            ``ISA.X86.EngineWitness.DupLayout.executeCode,
            ``ISA.X86.EngineWitness.DupLayout.dispatchCode,
            ``ISA.X86.EngineWitness.DupLayout.dropCode, ``ISA.X86.EngineWitness.returnedPtrs,
            ``ISA.X86.EngineWitness.objects, ``ISA.X86.EngineWitness.stackAllocations,
            ``ISA.X86.EngineWitness.conversion, ``ISA.Spend.PushSequence.pairLength,
            ``ISA.Spend.keyHashEncoding, ``ISA.Spend.keyHashLength, ``ISA.Spend.keyHashParses])] do
        let direct := (env.find? entry).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{entry} missing direct edge to {part}"
      for part in [``ISA.Spend.SplitFixture.entry, ``ISA.Spend.SplitFixture.ordered,
          ``ISA.X86.Execute.executeSwitchHolding, ``ISA.X86.Execute.executeSwitchDupHolding,
          ``ISA.X86.Execute.Handler.dup, ``ISA.X86.Execute.dupOne,
          ``ISA.X86.Execute.DupAfter.againWithMemory,
          ``ISA.X86.Execute.repeatAfter, ``ISA.X86.Execute.convert,
          ``ISA.SpendImages.btcdAMD64DupN, ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} omits {part}"
      for part in [``ISA.X86.EngineWitness.Dup.machine,
          ``ISA.X86.Execute.returns_dup, ``ISA.X86.Execute.returns_splitPush] do
        if used.contains part then throwError "{n} unexpectedly uses {part}"
    if n == ``ISA.X86.EngineWitness.Dup.agrees then
      let machine := ``ISA.X86.EngineWitness.Dup.machine
      let run := ``ISA.X86.Execute.returns_dup
      for (caller, parts) in [(n, [machine, run]),
          (machine, [``ISA.X86.EngineWitness.Dup.setup, ``ISA.X86.EngineWitness.Dup.stackSetup,
            ``ISA.X86.EngineWitness.Dup.parser, ``ISA.X86.EngineWitness.Dup.helper,
            ``ISA.X86.EngineWitness.Dup.frame, ``ISA.X86.EngineWitness.Split.callsAt,
            ``ISA.X86.EngineWitness.Split.clearAt, ``ISA.X86.EngineWitness.Split.parsed,
            ``ISA.Spend.SplitFixture.unlocking, ``ISA.Spend.SplitFixture.locking])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      let supplied := deps machine
      for part in [``ISA.Spend.SplitFixture.entry, ``ISA.Spend.SplitFixture.ordered,
          ``ISA.X86.EngineWitness.objects, ``ISA.X86.EngineWitness.stackAllocations,
          ``ISA.X86.EngineWitness.returnedPtrs, ``ISA.X86.EngineWitness.conversion,
          ``ISA.SpendImages.btcdAMD64DupN] do
        unless supplied.contains part do throwError "{machine} omits {part}"
      for part in [``ISA.X86.Execute.dupOne, ``ISA.X86.Execute.FirstPush.switch,
          ``ISA.X86.Execute.PushReady.dup, ``ISA.X86.Execute.DupAfter.finish,
          ``ISA.Spend.scriptCheck_dup, ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} omits {part}"
      for part in [``ISA.X86.EngineWitness.Split.machine,
          ``ISA.X86.EngineWitness.Sequence.agrees] do
        if used.contains part then throwError "{n} unexpectedly uses {part}"
    if n == ``ISA.X86.EngineWitness.Split.agrees then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      let machine := ``ISA.X86.EngineWitness.Split.machine
      for part in [machine, ``ISA.X86.Execute.returns_splitPush] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      let setup := (env.find? machine).get!.getUsedConstantsAsSet
      for part in [``ISA.X86.EngineWitness.Split.calls, ``ISA.X86.EngineWitness.Split.setup,
          ``ISA.X86.EngineWitness.Split.parser, ``ISA.X86.EngineWitness.Split.unlocking,
          ``ISA.X86.EngineWitness.Split.locking] do
        unless setup.contains part do throwError "{machine} missing direct edge to {part}"
      let supplied := deps machine
      for part in [``ISA.Spend.SplitFixture.entry, ``ISA.Spend.SplitFixture.unlocking,
          ``ISA.Spend.SplitFixture.locking, ``ISA.Spend.SplitFixture.ordered,
          ``ISA.X86.EngineWitness.objects, ``ISA.X86.EngineWitness.stackAllocations,
          ``ISA.X86.EngineWitness.conversion, ``ISA.X86.EngineWitness.returnedPtrs] do
        unless supplied.contains part do throwError "{machine} omits {part}"
      for part in [``ISA.Spend.scriptCheck_splitPush, ``ISA.Spend.PushSequence.singleRead,
          ``ISA.X86.checked_of_decodeAt, ``ISA.X86.Execute.firstPush,
          ``ISA.X86.Execute.FirstPush.switch, ``ISA.X86.Execute.PushReady.splitStack,
          ``ISA.X86.Execute.SplitStack.condition, ``ISA.X86.Execute.SplitStack.observed,
          ``ISA.X86.Execute.SplitStack.finish] do
        unless used.contains part do throwError "{n} omits {part}"
      for part in [``ISA.X86.Execute.returns_pushSequence,
          ``ISA.X86.EngineWitness.Sequence.agrees] do
        if used.contains part then throwError "{n} unexpectedly uses {part}"
    if n == ``ISA.X86.EngineWitness.Sequence.agrees then
      for part in [``ISA.X86.EngineWitness.Sequence.machine,
          ``ISA.X86.EngineWitness.Sequence.ordered, ``ISA.X86.EngineWitness.Sequence.locking,
          ``ISA.X86.EngineWitness.Sequence.calls, ``ISA.Spend.SequenceFixture.entry,
          ``ISA.Spend.SequenceFixture.script, ``ISA.Spend.SequenceFixture.slot,
          ``ISA.X86.EngineWitness.conversion, ``ISA.X86.checked_of_decodeAt,
          ``ISA.X86.Execute.returns_pushSequence, ``ISA.X86.Execute.executePushSequenceWith] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.EngineWitness.Sequence.agreesLimit then
      for part in [``ISA.X86.EngineWitness.Sequence.machine,
          ``ISA.X86.EngineWitness.Sequence.ordered, ``ISA.X86.EngineWitness.Sequence.locking,
          ``ISA.X86.EngineWitness.Sequence.calls, ``ISA.Spend.SequenceFixture.entry,
          ``ISA.Spend.SequenceFixture.script, ``ISA.Spend.SequenceFixture.slot,
          ``ISA.X86.EngineWitness.conversion, ``ISA.X86.checked_of_decodeAt,
          ``ISA.X86.EngineWitness.Sequence.limitMachine,
          ``ISA.X86.Execute.returns_pushSequenceOverLimit,
          ``ISA.X86.Execute.executePushOverLimit] do
        unless used.contains part do throwError "{n} does not include {part}"
      for part in [``ISA.X86.Execute.returns_pushSequence,
          ``ISA.X86.EngineWitness.Sequence.agrees] do
        if used.contains part then throwError "{n} unexpectedly uses {part}"
    if n == ``ISA.X86.EngineWitness.Push.slots then
      for part in [``ISA.X86.EngineWitness.Push.accepted,
          ``ISA.X86.Execute.executePushSequence] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.EngineWitness.Push.dropReadbacks then
      for part in [``ISA.RV64.EngineWitness.Push.accepted,
          ``ISA.RV64.EngineWitness.Push.errorSize, ``ISA.RV64.EngineWitness.Push.dropMessage,
          ``ISA.Spend.Copies.fields] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.EngineWitness.Push.dropReadbacks then
      for part in [``ISA.X86.EngineWitness.Push.accepted, ``ISA.X86.EngineWitness.errorSize,
          ``ISA.X86.EngineWitness.dropMessage, ``ISA.Spend.Copies.fields] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.Spend.PushExample.agree_four_sequence then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.Spend.agree_pushSequence, ``ISA.Spend.PushExample.accepted,
          ``ISA.RV64.EngineWitness.Push.machine, ``ISA.X86.EngineWitness.Push.machine,
          ``ISA.RV64.VerifySequenceExample.entry, ``ISA.X86.VerifySequenceExample.entry] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``ISA.RV64.VerifySequenceExample.sequenceRuntime,
          ``ISA.X86.VerifySequenceExample.sequenceRuntime,
          ``ISA.RV64.Verify.returns_sequence, ``ISA.X86.Verify.returns_sequence,
          ``ISA.RV64.Execute.returns_pushSequence, ``ISA.X86.Execute.returns_pushSequence,
          ``ISA.RV64.checked_of_decodeAt, ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} missing transitive edge to {part}"
      for part in [``ISA.Spend.agree_pair, ``ISA.Spend.PushExample.agree_four,
          ``ISA.RV64.Verify.returns_pair, ``ISA.X86.Verify.returns_pair] do
        if used.contains part then throwError "{n} unexpectedly uses {part}"
    if n == ``ISA.Spend.PushExample.agree_four then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.Spend.agree_pair, ``ISA.Spend.PushExample.accepted,
          ``ISA.RV64.EngineWitness.Push.machine, ``ISA.X86.EngineWitness.Push.machine,
          ``ISA.RV64.VerifyPairExample.entry, ``ISA.X86.VerifyPairExample.entry] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``ISA.RV64.VerifyPairExample.resources, ``ISA.X86.VerifyPairExample.resourcesHeap,
          ``ISA.RV64.VerifyPairExample.tagFrame, ``ISA.X86.VerifyPairExample.tagFrame,
          ``ISA.RV64.Execute.returns_pushSequence, ``ISA.X86.Execute.returns_pushSequence,
          ``ISA.RV64.Verify.returns_pair, ``ISA.X86.Verify.returns_pair,
          ``ISA.RV64.checked_of_decodeAt, ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} missing transitive edge to {part}"
    if n == ``ISA.Spend.KeyHashFixture.reach_four then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.RV64.EngineWitness.KeyHash.selected, ``ISA.X86.EngineWitness.KeyHash.selected,
          ``ISA.RV64.VerifySplitFixture.KeyHash.reach, ``ISA.X86.Verify.SequencePool.KeyHash.reach] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``ISA.RV64.Execute.executePairDupHolding, ``ISA.X86.Execute.executePairDup,
          ``ISA.RV64.Verify.MainStack.enterDup, ``ISA.X86.Verify.reachKeyHashDup,
          ``ISA.RV64.EngineWitness.KeyHash.selectedBytes, ``ISA.X86.EngineWitness.KeyHash.selectedBytes,
          ``ISA.Spend.keyHashParses, ``ISA.Spend.PushSequence.pairLength,
          ``ISA.RV64.checked_of_decodeAt, ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.Spend.KeyHashFixture.xReject_of_weight then
      for (caller, parts) in [
          (n, [``ISA.Spend.KeyHashFixture.xReject,
            ``ISA.Spend.SequenceFixture.count_of_weight]),
          (``ISA.Spend.KeyHashFixture.xReject, [``ISA.Spend.scriptCheck_keyHashReject,
            ``ISA.Spend.KeyHashFixture.xRejects]),
          (``ISA.Spend.KeyHashFixture.xRejects, [
            ``ISA.X86.EngineWitness.KeyHash.equalFinished,
            ``ISA.X86.EngineWitness.KeyHash.EqualThrough.continueWith,
            ``ISA.X86.EngineWitness.DigestLayout.entry, ``ISA.Spend.SplitFixture.unlocking,
            ``ISA.Spend.SplitFixture.locking])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.X86.Execute.memEqual, ``ISA.X86.Execute.leaveFailedStep,
          ``ISA.X86.Execute.leaveFailedLoop, ``ISA.X86.Execute.leaveWrapper,
          ``ISA.X86.EngineWitness.KeyHash.EqualReturns.reject, ``ISA.DigestEqual.agrees,
          ``ISA.Spend.verifyScript_keyHashReject, ``BtcLean.Script.Interpreter.equal,
          ``BtcLean.Hash160.hash160] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.Spend.KeyHashFixture.signatures_four then
      for (caller, parts) in [
          (n, [``ISA.Spend.scriptCheck_keyHash,
            ``ISA.RV64.EngineWitness.KeyHash.verifierParser,
            ``ISA.X86.EngineWitness.KeyHash.verifierParser,
            ``ISA.RV64.VerifySplitFixture.KeyHash.reachSigCall,
            ``ISA.X86.Verify.SequencePool.KeyHash.reachSigCall,
            ``ISA.X86.Verify.SequencePool.KeyHash.AtSigCall.operands]),
          (``ISA.Spend.scriptCheck_keyHash, [``ISA.Spend.verifyScript_keyHashMatch,
            ``ISA.Spend.scriptCheck_keyHashReject, ``BtcLean.Script.scriptCheck_eq]),
          (``ISA.Spend.verifyScript_keyHashMatch, [``BtcLean.Script.eval_keyHashScript,
            ``ISA.Spend.eval_pushSequence, ``BtcLean.Script.verifyScript_eq_verifyLegacy])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.RV64.checked_of_decodeAt, ``ISA.X86.checked_of_decodeAt,
          ``ISA.RV64.VerifySplitFixture.KeyHash.AtSigCall.operands,
          ``ISA.EvalImages.coreRV64EvalCheckSig, ``ISA.EvalImages.coreAMD64EvalCheckSig,
          ``ISA.Spend.TxFixture.bodyAt, ``BtcLean.Script.Sighash.legacy,
          ``BtcLean.Script.findAndDelete, ``BtcLean.Secp256k1.Ecdsa.verifyEncoded] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.Spend.KeyHashFixture.signatures_four_of_weight ||
        n == ``ISA.Spend.KeyHashFixture.signatures_four_invalid ||
        n == ``ISA.Spend.KeyHashFixture.signatures_four_signed then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      let dep := if n == ``ISA.Spend.KeyHashFixture.signatures_four_of_weight then
          ``ISA.Spend.TxLimits.of_weight
        else if n == ``ISA.Spend.KeyHashFixture.signatures_four_invalid then
          ``ISA.Spend.keyHashSignature_invalid
        else ``ISA.Spend.keyHashSignature_signed
      for part in [``ISA.Spend.KeyHashFixture.signatures_four, dep] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
    if n == ``ISA.Spend.KeyHashBoundary.mixed_signatures ||
        n == ``ISA.Spend.KeyHashBoundary.maximum_signatures then
      for part in [``ISA.Spend.KeyHashFixture.signatures_four_invalid,
          ``ISA.Spend.SplitBoundary.tx, ``ISA.Spend.SplitBoundary.coins,
          ``BtcLean.Script.parseSec1_length, ``BtcLean.Script.Token.read] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.Spend.KeyHashFixture.reject_four then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.Spend.KeyHashFixture.rvReject, ``ISA.Spend.KeyHashFixture.xReject,
          ``ISA.RV64.VerifySplitFixture.KeyHash.reject,
          ``ISA.X86.Verify.SequencePool.KeyHash.reject] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``ISA.RV64.checked_of_decodeAt, ``ISA.X86.checked_of_decodeAt,
          ``ISA.RV64.Execute.leaveWrapper, ``ISA.X86.Execute.leaveWrapper,
          ``ISA.RV64.Execute.memEqual, ``ISA.X86.Execute.memEqual,
          ``ISA.RV64.Verify.finishStackNull, ``ISA.X86.Verify.finishStackArray,
          ``ISA.RV64.Memcmp.Reply.zero, ``ISA.Core.Memcmp.Response.zero,
          ``ISA.Spend.scriptCheck_keyHashReject, ``ISA.Spend.eval_keyHashReject,
          ``BtcLean.Hash160.hash160] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.Spend.KeyHashFixture.reject_four_of_weight then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.Spend.KeyHashFixture.reject_four,
          ``ISA.Spend.SequenceFixture.count_of_weight] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
    if n == ``ISA.Spend.KeyHashBoundary.mixed_rejections ||
        n == ``ISA.Spend.KeyHashBoundary.maximum_rejections then
      for part in [``ISA.Spend.KeyHashFixture.reject_four, ``ISA.Spend.SplitBoundary.tx,
          ``ISA.Spend.SplitBoundary.coins, ``ISA.Spend.KeyHashBoundary.changeFirst_ne,
          ``BtcLean.Script.Token.read] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.Spend.KeyHashFixture.comparisons_four then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.Spend.KeyHashFixture.hashStacks_four,
          ``ISA.RV64.VerifySplitFixture.KeyHash.compareCommitment,
          ``ISA.X86.Verify.SequencePool.KeyHash.compareCommitment,
          ``ISA.Core.Memcmp.Response.possible] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``ISA.RV64.checked_of_decodeAt, ``ISA.X86.checked_of_decodeAt,
          ``ISA.RV64.Execute.memEqual, ``ISA.X86.Execute.memEqual,
          ``ISA.RV64.Memcmp.Reply.zero, ``ISA.RV64.Memcmp.possible,
          ``ISA.RV64.Eval.Equal.equalityBit, ``ISA.X86.Eval.Equal.test,
          ``ISA.Core.Memcmp.Response.zero, ``ISA.Spend.KeyHashFixture.comparisonBytes_eq,
          ``BtcLean.Hash160.hash160] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.Spend.KeyHashFixture.comparisons_four_of_weight then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.Spend.KeyHashFixture.comparisons_four,
          ``ISA.Spend.SequenceFixture.count_of_weight] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
    if n == ``ISA.Spend.KeyHashBoundary.matching_comparisons ||
        n == ``ISA.Spend.KeyHashBoundary.mismatching_comparisons ||
        n == ``ISA.Spend.KeyHashBoundary.maximum_comparisons then
      for part in [``ISA.Spend.KeyHashFixture.comparisons_four, ``ISA.Spend.SplitBoundary.tx,
          ``ISA.Spend.SplitBoundary.coins, ``BtcLean.Script.Token.read] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.Spend.KeyHashBoundary.mismatching_comparisons then
      unless used.contains ``ISA.Spend.KeyHashBoundary.changeFirst_ne do
        throwError "{n} omits the proof that the commitment changed"
    if n == ``ISA.Spend.KeyHashFixture.hashStacks_four then
      for (caller, parts) in [
          (n, [``ISA.Spend.KeyHashFixture.rvResult, ``ISA.Spend.KeyHashFixture.xResult,
            ``ISA.RV64.EngineWitness.KeyHash.equalPlaced,
            ``ISA.X86.EngineWitness.KeyHash.equalPlaced,
            ``ISA.RV64.VerifySplitFixture.KeyHash.reachCommitment,
            ``ISA.X86.Verify.SequencePool.KeyHash.stackHash]),
          (``ISA.Spend.KeyHashFixture.rvResult, [``ISA.Spend.KeyHashFixture.rvBool]),
          (``ISA.Spend.KeyHashFixture.xResult, [``ISA.Spend.KeyHashFixture.xBool]),
          (``ISA.Spend.KeyHashFixture.comparisonBytes_eq, [``ISA.ShaReply.reads,
            ``ISA.Spend.KeyHashFixture.comparisonBytes, ``BtcLean.Script.Interpreter.encodeBool])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.RV64.checked_of_decodeAt, ``ISA.X86.checked_of_decodeAt,
          ``ISA.RV64.Execute.memEqual, ``ISA.X86.Execute.memEqual,
          ``ISA.Spend.KeyHashFixture.comparisonBytes_eq, ``BtcLean.Hash160.hash160] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.Spend.KeyHashFixture.hashStacks_four_of_weight then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.Spend.KeyHashFixture.hashStacks_four,
          ``ISA.Spend.SequenceFixture.count_of_weight] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
    if n == ``ISA.Spend.KeyHashBoundary.matching_stacks ||
        n == ``ISA.Spend.KeyHashBoundary.mismatching_stacks then
      for part in [``ISA.Spend.KeyHashFixture.hashStacks_four, ``ISA.Spend.SplitBoundary.tx,
          ``ISA.Spend.SplitBoundary.coins, ``BtcLean.Script.Token.read] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.Spend.KeyHashBoundary.mismatching_stacks then
      unless used.contains ``ISA.Spend.KeyHashBoundary.changeFirst_ne do
        throwError "{n} omits the proof that the commitment changed"
    if n == ``ISA.Spend.KeyHashFixture.hashPairs_four then
      for (caller, parts) in [
          (n, [``ISA.Spend.KeyHashFixture.rvPair, ``ISA.Spend.KeyHashFixture.xPair,
            ``ISA.Spend.KeyHashFixture.rvCorePair, ``ISA.Spend.KeyHashFixture.xCorePair,
            ``ISA.RV64.EngineWitness.KeyHash.keyHashPushed,
            ``ISA.X86.EngineWitness.KeyHash.keyHashPushed,
            ``ISA.RV64.VerifySplitFixture.KeyHash.hashReturned,
            ``ISA.X86.Verify.SequencePool.KeyHash.hashReturned]),
          (``ISA.Spend.KeyHashFixture.operands, [``ISA.ShaReply.reads, ``ISA.DigestEqual.agrees]),
          (``ISA.Spend.KeyHashFixture.rvCorePair, [``ISA.Spend.KeyHashFixture.coreOperands,
            ``ISA.RV64.VerifySplitFixture.KeyHash.FromHandler.rest]),
          (``ISA.Spend.KeyHashFixture.xCorePair, [``ISA.Spend.KeyHashFixture.coreOperands])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.RV64.checked_of_decodeAt, ``ISA.X86.checked_of_decodeAt,
          ``ISA.DigestEqual.agrees, ``ISA.ShaReply.reads, ``BtcLean.Hash160.hash160] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.Spend.KeyHashFixture.hashPairs_four_of_weight then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.Spend.KeyHashFixture.hashPairs_four,
          ``ISA.Spend.SequenceFixture.count_of_weight] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
    if n == ``ISA.Spend.KeyHashBoundary.matching_pairs ||
        n == ``ISA.Spend.KeyHashBoundary.maximum_pairs then
      for part in [``ISA.Spend.KeyHashFixture.hashPairs_four, ``ISA.Spend.SplitBoundary.tx,
          ``ISA.Spend.SplitBoundary.coins, ``BtcLean.Script.Token.read] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.Spend.KeyHashFixture.hashCalls_four then
      for (caller, parts) in [
          (n, [``ISA.Spend.KeyHashFixture.goDigests,
            ``ISA.RV64.EngineWitness.KeyHash.ripemdSumReply,
            ``ISA.X86.EngineWitness.KeyHash.ripemdSumReply,
            ``ISA.RV64.VerifySplitFixture.KeyHash.callSha,
            ``ISA.X86.Verify.SequencePool.KeyHash.callSha]),
          (``ISA.Spend.KeyHashFixture.goDigests, [``ISA.ShaReply.reads,
            ``ISA.RV64.EngineWitness.KeyHash.AfterSum.digest,
            ``ISA.X86.EngineWitness.KeyHash.AfterSum.digest,
            ``ISA.RV64.EngineWitness.KeyHash.AfterSum.result,
            ``ISA.X86.EngineWitness.KeyHash.AfterSum.result])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.RV64.checked_of_decodeAt, ``ISA.X86.checked_of_decodeAt,
          ``ISA.Ripemd.Buffered.digest, ``ISA.ShaReply.digest, ``BtcLean.Hash160.hash160] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.Spend.KeyHashFixture.hashCalls_four_of_weight then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.Spend.KeyHashFixture.hashCalls_four,
          ``ISA.Spend.SequenceFixture.count_of_weight] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
    if n == ``ISA.Spend.KeyHashBoundary.mixed_calls ||
        n == ``ISA.Spend.KeyHashBoundary.maximum_calls then
      for part in [``ISA.Spend.KeyHashFixture.hashCalls_four, ``ISA.Spend.SplitBoundary.tx,
          ``ISA.Spend.SplitBoundary.coins, ``BtcLean.Script.Token.read] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.Spend.KeyHashFixture.handlers_four then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.RV64.EngineWitness.KeyHash.mapped, ``ISA.X86.EngineWitness.KeyHash.mapped,
          ``ISA.RV64.VerifySplitFixture.KeyHash.enterHash,
          ``ISA.X86.Verify.SequencePool.KeyHash.enterHash,
          ``ISA.Spend.KeyHashFixture.stack_after_dup] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``ISA.RV64.checked_of_decodeAt, ``ISA.X86.checked_of_decodeAt,
          ``ISA.RV64.Eval.Dup.dispatchHash, ``ISA.RV64.Eval.Dup.hashStorage,
          ``ISA.RV64.VerifySequencePool.pairServices, ``ISA.X86.Eval.jumpWithOpcode,
          ``ISA.X86.Eval.Dup.handlerItems, ``ISA.Spend.keyHashParses] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.Spend.KeyHashFixture.handlers_four_of_weight then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.Spend.KeyHashFixture.handlers_four,
          ``ISA.Spend.SequenceFixture.count_of_weight] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
    if n == ``ISA.Spend.KeyHashBoundary.mixed_handlers ||
        n == ``ISA.Spend.KeyHashBoundary.maximum_handlers then
      for part in [``ISA.Spend.KeyHashFixture.handlers_four, ``ISA.Spend.SplitBoundary.tx,
          ``ISA.Spend.SplitBoundary.coins, ``BtcLean.Script.Token.read] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.Spend.KeyHashFixture.reach_four_of_weight then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.Spend.KeyHashFixture.reach_four, ``ISA.Spend.SequenceFixture.count_of_weight] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
    if n == ``ISA.Spend.KeyHashBoundary.mixed || n == ``ISA.Spend.KeyHashBoundary.maximum then
      for part in [``ISA.Spend.KeyHashFixture.reach_four, ``ISA.Spend.SplitBoundary.tx,
          ``ISA.Spend.SplitBoundary.coins, ``BtcLean.Script.Token.read] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.Spend.DupFixture.agree_four then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.Spend.DupFixture.agree, ``ISA.RV64.VerifyDupFixture.agrees,
          ``ISA.X86.Verify.SequencePool.Dup.agrees] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
    if n == ``ISA.Spend.DupFixture.agree_four_of_weight then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.Spend.DupFixture.agree_four,
          ``ISA.Spend.SequenceFixture.count_of_weight] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
    if n == ``ISA.Spend.DupFixture.agree_four || n == ``ISA.Spend.DupFixture.agree_four_of_weight ||
        n == ``ISA.Spend.DupBoundary.accepted || n == ``ISA.Spend.DupBoundary.negativeZero then
      for part in [``ISA.Spend.DupFixture.agree, ``ISA.Spend.scriptCheck_dup,
          ``ISA.RV64.EngineWitness.Dup.agrees, ``ISA.X86.EngineWitness.Dup.agrees,
          ``ISA.RV64.Execute.returns_dup, ``ISA.X86.Execute.returns_dup,
          ``ISA.RV64.Execute.dupOne, ``ISA.X86.Execute.dupOne,
          ``ISA.RV64.VerifyDupFixture.agrees, ``ISA.X86.Verify.SequencePool.Dup.agrees,
          ``ISA.RV64.Verify.returns_dup, ``ISA.X86.Verify.returns_dup,
          ``ISA.RV64.Eval.Dup.returns_dup, ``ISA.X86.Eval.Dup.returns_dup,
          ``ISA.RV64.StackCopy.returns_growth, ``ISA.X86.StackCopy.returns_growth,
          ``ISA.RV64.checked_of_decodeAt, ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} omits {part}"
      for part in [``ISA.Spend.SplitFixture.agree_four, ``ISA.Spend.scriptCheck_splitPush,
          ``ISA.RV64.Execute.returns_splitPush, ``ISA.X86.Execute.returns_splitPush] do
        if used.contains part then throwError "{n} unexpectedly uses {part}"
    if n == ``ISA.Spend.DupBoundary.accepted || n == ``ISA.Spend.DupBoundary.negativeZero then
      for part in [``ISA.Spend.DupFixture.agree_four, ``ISA.Spend.SplitBoundary.tx,
          ``ISA.Spend.SplitBoundary.coins, ``BtcLean.Script.Token.read] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.Spend.DupBoundary.negativeZero then
      unless used.contains ``BtcLean.Script.castToBool_negative_zero do
        throwError "{n} omits the negative zero rule"
    if n == ``ISA.Spend.DupFixture.agree then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.Spend.PushSequence.cons, ``ISA.Spend.payloadLength,
          ``ISA.Spend.scriptCheck_dup, ``ISA.RV64.EngineWitness.Dup.agrees,
          ``ISA.X86.EngineWitness.Dup.agrees] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
    if n == ``ISA.Spend.DupFixture.agree_of_weight then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.Spend.DupFixture.agree, ``ISA.Spend.SequenceFixture.count_of_weight] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``ISA.RV64.Execute.returns_dup, ``ISA.X86.Execute.returns_dup,
          ``ISA.RV64.Execute.PushReady.dup, ``ISA.X86.Execute.PushReady.dup,
          ``ISA.RV64.Execute.dupOne, ``ISA.X86.Execute.dupOne,
          ``ISA.RV64.EngineWitness.Dup.machine, ``ISA.X86.EngineWitness.Dup.machine,
          ``ISA.Spend.SplitFixture.entry, ``ISA.Spend.SplitFixture.unlocking,
          ``ISA.Spend.SplitFixture.locking, ``ISA.Spend.eval_dup] do
        unless used.contains part do throwError "{n} omits {part}"
      for part in [``ISA.RV64.Execute.returns_splitPush, ``ISA.X86.Execute.returns_splitPush,
          ``ISA.Spend.scriptCheck_splitPush] do
        if used.contains part then throwError "{n} unexpectedly uses {part}"
    if n == ``ISA.Spend.SplitFixture.agree then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.Spend.PushSequence.cons, ``ISA.Spend.payloadLength,
          ``ISA.Spend.scriptCheck_splitPush, ``ISA.RV64.EngineWitness.Split.agrees,
          ``ISA.X86.EngineWitness.Split.agrees] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
    if n == ``ISA.Spend.SplitFixture.agree_four then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.Spend.SplitFixture.agree, ``ISA.RV64.VerifySplitFixture.agrees,
          ``ISA.X86.Verify.SequencePool.Split.agrees] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
    if n == ``ISA.Spend.SplitFixture.agree_four_of_weight then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.Spend.SplitFixture.agree_four, ``ISA.Spend.SequenceFixture.count_of_weight] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
    if n == ``ISA.Spend.SplitFixture.agree_four || n == ``ISA.Spend.SplitFixture.agree_four_of_weight ||
        n == ``ISA.Spend.SplitBoundary.accepted || n == ``ISA.Spend.SplitBoundary.negativeZero then
      for part in [``ISA.Spend.scriptCheck_splitPush, ``ISA.Spend.SplitFixture.agree,
          ``ISA.RV64.Execute.returns_splitPush, ``ISA.X86.Execute.returns_splitPush,
          ``ISA.RV64.Execute.FirstPush.switch, ``ISA.X86.Execute.FirstPush.switch,
          ``ISA.RV64.Verify.returns_splitPush, ``ISA.X86.Verify.returns_splitPush,
          ``ISA.RV64.Verify.reachSplitPush, ``ISA.X86.Verify.reachSplitPush,
          ``ISA.RV64.VerifySplitFixture.agrees, ``ISA.X86.Verify.SequencePool.Split.agrees,
          ``ISA.RV64.checked_of_decodeAt, ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} omits {part}"
      for part in [``ISA.Spend.SequenceFixture.agree_four, ``ISA.Spend.agree_pushSequence] do
        if used.contains part then throwError "{n} unexpectedly uses {part}"
    if n == ``ISA.Spend.SplitFixture.agree_of_weight then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.Spend.SplitFixture.agree, ``ISA.Spend.SequenceFixture.count_of_weight] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``ISA.RV64.Execute.returns_splitPush, ``ISA.X86.Execute.returns_splitPush,
          ``ISA.RV64.EngineWitness.conversion, ``ISA.X86.EngineWitness.conversion,
          ``ISA.RV64.checked_of_decodeAt, ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.Spend.SequenceFixture.agree then
      for part in [``ISA.RV64.EngineWitness.Sequence.agrees,
          ``ISA.X86.EngineWitness.Sequence.agrees,
          ``ISA.RV64.EngineWitness.Sequence.agreesLimit,
          ``ISA.X86.EngineWitness.Sequence.agreesLimit, ``ISA.Spend.scriptCheck_pushSequence,
          ``ISA.Spend.scriptCheck_pushSequenceOverLimit] do
        unless used.contains part do throwError "{n} does not include {part}"
      for part in [``ISA.Spend.PushExample.agree, ``ISA.Spend.PushExample.accepted] do
        if used.contains part then throwError "{n} unexpectedly uses {part}"
    if n == ``ISA.Spend.SequenceBoundary.capacity || n == ``ISA.Spend.SequenceBoundary.excess ||
        n == ``ISA.Spend.SequenceBoundary.negativeZero then
      unless used.contains ``ISA.Spend.SequenceFixture.agree_four do
        throwError "{n} omits the indexed four-way theorem"
    if n == ``ISA.Spend.SequenceWitnessFields.agree_four ||
        n == ``ISA.Spend.SequenceWitnessFields.agree_four_of_weight then
      for part in [``ISA.Spend.agree_pushSequence, ``ISA.Spend.agree_pushSequenceOverLimit,
          ``ISA.RV64.EngineWitness.SequenceWit.machine, ``ISA.X86.EngineWitness.SequenceWit.machine,
          ``ISA.RV64.EngineWitness.SequenceWit.limitMachine,
          ``ISA.X86.EngineWitness.SequenceWit.limitMachine,
          ``ISA.RV64.VerifySequenceFixture.Witness.entry,
          ``ISA.X86.Verify.SequencePool.Witness.entry,
          ``ISA.RV64.VerifySequenceFixture.Witness.entryLimit,
          ``ISA.X86.Verify.SequencePool.Witness.entryLimit,
          ``ISA.RV64.NewEngine.returns_unexpected, ``ISA.X86.NewEngine.returns_unexpected,
          ``ISA.RV64.Verify.returns_sequence, ``ISA.X86.Verify.returns_sequence,
          ``ISA.RV64.Verify.returns_sequenceOverLimit, ``ISA.X86.Verify.returns_sequenceOverLimit,
          ``ISA.RV64.checked_of_decodeAt, ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.Spend.SequenceWitnessFields.agree_four_of_weight then
      for part in [``ISA.Spend.SequenceFixture.count_of_weight,
          ``ISA.Spend.SequenceWitnessFields.count_of_weight] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.Spend.SequenceFixture.agree_four ||
        n == ``ISA.Spend.SequenceFixture.agree_four_of_weight then
      for part in [``ISA.Spend.agree_pushSequence, ``ISA.Spend.agree_pushSequenceOverLimit,
          ``ISA.RV64.EngineWitness.Sequence.machine, ``ISA.X86.EngineWitness.Sequence.machine,
          ``ISA.RV64.EngineWitness.Sequence.limitMachine,
          ``ISA.X86.EngineWitness.Sequence.limitMachine,
          ``ISA.RV64.VerifySequenceFixture.entry, ``ISA.X86.Verify.SequencePool.entry,
          ``ISA.RV64.VerifySequenceFixture.entryLimit, ``ISA.X86.Verify.SequencePool.entryLimit,
          ``ISA.RV64.Verify.returns_sequence, ``ISA.X86.Verify.returns_sequence,
          ``ISA.RV64.Verify.returns_sequenceOverLimit, ``ISA.X86.Verify.returns_sequenceOverLimit,
          ``ISA.RV64.checked_of_decodeAt, ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} omits {part}"
      if used.contains ``ISA.Spend.PushExample.agree_four_sequence then
        throwError "{n} relies on the concrete example"
    if n == ``ISA.Spend.SequenceFixture.agree_four_of_weight then
      unless used.contains ``ISA.Spend.SequenceFixture.count_of_weight do
        throwError "{n} omits the block weight bound"
    if n == ``ISA.Spend.SequenceFixture.agree_of_weight then
      for part in [``ISA.Spend.SequenceFixture.agree,
          ``ISA.Spend.SequenceFixture.count_of_weight,
          ``ISA.Spend.SequenceFixture.count_of_stripped] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.Spend.PushExample.agree then
      for part in [``ISA.Spend.PushExample.seq, ``ISA.Spend.PushExample.script,
          ``ISA.Spend.PushExample.entry, ``ISA.Spend.scriptCheck_pushSequence,
          ``ISA.RV64.EngineWitness.Push.calls, ``ISA.X86.EngineWitness.Push.calls,
          ``ISA.RV64.EngineWitness.Push.locking, ``ISA.X86.EngineWitness.Push.locking,
          ``ISA.RV64.Execute.returns_pushSequence, ``ISA.X86.Execute.returns_pushSequence,
          ``ISA.RV64.checked_of_decodeAt, ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.Spend.agree_btcdPushSequence, ``ISA.RV64.EngineWitness.Push.machine,
          ``ISA.X86.EngineWitness.Push.machine, ``ISA.Spend.PushExample.accepted] do
        unless direct.contains part do throwError "{n} must use {part} directly"
    if n == ``ISA.Spend.agree_btcdPushLimit then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.RV64.Execute.returns_pushSequenceOverLimit,
          ``ISA.X86.Execute.returns_pushSequenceOverLimit,
          ``ISA.Spend.scriptCheck_pushSequenceOverLimit,
          ``ISA.Spend.verifyScript_pushSequenceOverLimit, ``ISA.Spend.eval_pushSequenceOverLimit] do
        unless direct.contains part do throwError "{n} missing direct dependency {part}"
      for part in [``ISA.Spend.PushSequence.runOverLimit, ``ISA.Spend.step_pushFull,
          ``ISA.RV64.checked_of_decodeAt, ``ISA.RV64.returns_block,
          ``ISA.RV64.checked_arrives_block, ``ISA.RV64.NewEngine.returns_unlessHash,
          ``ISA.RV64.Execute.executePushOverLimit, ``ISA.RV64.Execute.executePushLimit,
          ``ISA.RV64.Execute.PushAfter.loopUntil, ``ISA.RV64.Execute.stackLimitPush,
          ``ISA.RV64.Execute.PushAfter.boxDepth, ``ISA.RV64.Execute.stackExcess,
          ``ISA.RV64.Execute.convert, ``ISA.RV64.Execute.DepthCopy.finish,
          ``ISA.RV64.Execute.leaveDepthError, ``ISA.RV64.Execute.leaveLoopError,
          ``ISA.RV64.Execute.leaveWrapper, ``ISA.X86.checked_of_decodeAt, ``ISA.X86.returns_block,
          ``ISA.X86.checked_arrives_block, ``ISA.X86.NewEngine.returns_unlessHash,
          ``ISA.X86.Execute.executePushOverLimit, ``ISA.X86.Execute.executePushLimit,
          ``ISA.X86.Execute.PushStage.runUntil, ``ISA.X86.Execute.stackLimitWithin,
          ``ISA.X86.Execute.PushResult.boxDepth, ``ISA.X86.Execute.stackExcess,
          ``ISA.X86.Execute.convert, ``ISA.X86.Execute.DepthCopy.finish,
          ``ISA.X86.Execute.leaveDepthError, ``ISA.X86.Execute.leaveFailedLoop,
          ``ISA.X86.Execute.leaveWrapper] do
        unless used.contains part do throwError "{n} missing {part}"
      for part in [``ISA.RV64.Execute.DropAt.run, ``ISA.RV64.Execute.castScan,
          ``ISA.X86.Execute.DropAt.run, ``ISA.X86.Execute.scanPop,
          ``ISA.Spend.scriptCheck_pushSequence, ``ISA.Spend.agree_btcdPushSequence] do
        if used.contains part then throwError "{n} unexpectedly uses {part}"
    if n == ``ISA.Spend.agree_btcdPushSequence then
      for part in [``ISA.Spend.PushSequence.last, ``ISA.Spend.PushSequence.nil_iff,
          ``ISA.Spend.PushSequence.noTemplates, ``ISA.Spend.scriptCheck_pushSequence,
          ``ISA.Spend.verifyScript_pushSequence, ``ISA.Spend.eval_pushSequence,
          ``ISA.RV64.Execute.returns_pushSequence, ``ISA.RV64.Execute.returns_pushSequenceAbsent,
          ``ISA.RV64.Execute.returns_pushSequenceUnexpected, ``ISA.X86.Execute.returns_pushSequence,
          ``ISA.X86.Execute.returns_pushSequenceAbsent, ``ISA.X86.Execute.returns_pushSequenceUnexpected,
          ``ISA.RV64.NewEngine.returns_unlessHash, ``ISA.RV64.NewEngine.returns_witnessAbsent,
          ``ISA.RV64.NewEngine.returns_unexpected, ``ISA.X86.NewEngine.returns_unlessHash,
          ``ISA.X86.NewEngine.returns_witnessAbsent, ``ISA.X86.NewEngine.returns_unexpected,
          ``ISA.RV64.Execute.executePushVerdict, ``ISA.X86.Execute.executePushVerdict,
          ``ISA.RV64.Execute.executePushSequenceControl, ``ISA.X86.Execute.executePushSequenceWith,
          ``ISA.RV64.Execute.PushCondition.observe, ``ISA.X86.Execute.PushResult.observed,
          ``ISA.RV64.Execute.castScan, ``ISA.X86.Execute.scanPop,
          ``ISA.RV64.checked_of_decodeAt, ``ISA.RV64.returns_block, ``ISA.RV64.checked_arrives_block,
          ``ISA.X86.checked_of_decodeAt, ``ISA.X86.returns_block, ``ISA.X86.checked_arrives_block] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.Spend.agree_pushSequenceOverLimit then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.Spend.agree_btcdPushLimit, ``ISA.Spend.eval_pushSequenceOverLimit,
          ``ISA.RV64.Execute.returns_pushLimitAbsent, ``ISA.X86.Execute.returns_pushLimitAbsent,
          ``ISA.RV64.Execute.returns_pushLimitUnexpected,
          ``ISA.X86.Execute.returns_pushLimitUnexpected,
          ``ISA.RV64.Verify.returns_sequenceOverLimit, ``ISA.X86.Verify.returns_sequenceOverLimit] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``ISA.RV64.Verify.finishStack, ``ISA.X86.Verify.finishStack,
          ``ISA.RV64.Execute.executePushOverLimit, ``ISA.X86.Execute.executePushOverLimit,
          ``ISA.RV64.Eval.Payload.returns_excess, ``ISA.X86.Eval.Payload.returns_sequenceOverLimit,
          ``ISA.RV64.checked_of_decodeAt, ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} missing transitive edge to {part}"
    if n == ``ISA.Spend.agree_pushSequence then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.Spend.agree_btcdPushSequence, ``ISA.RV64.Verify.returns_sequence,
          ``ISA.X86.Verify.returns_sequence] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``ISA.Spend.scriptCheck_pushSequence, ``ISA.Spend.eval_pushSequence,
          ``ISA.RV64.Execute.returns_pushSequence, ``ISA.X86.Execute.returns_pushSequence,
          ``ISA.RV64.Execute.returns_pushSequenceAbsent, ``ISA.X86.Execute.returns_pushSequenceAbsent,
          ``ISA.RV64.Execute.returns_pushSequenceUnexpected,
          ``ISA.X86.Execute.returns_pushSequenceUnexpected,
          ``ISA.RV64.Eval.Payload.returns_sequence, ``ISA.X86.Eval.Payload.returns_sequence,
          ``ISA.RV64.Verify.MainStack.test, ``ISA.X86.Verify.MainStack.test,
          ``ISA.RV64.Verify.finishStack, ``ISA.X86.Verify.finishStack,
          ``ISA.RV64.checked_of_decodeAt, ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} missing transitive edge to {part}"
    if n == ``ISA.Spend.agree_pair then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.Spend.agree_btcdPushSequence, ``ISA.Spend.PushSequence.cons,
          ``ISA.RV64.Verify.pairLength, ``ISA.RV64.Verify.returns_pair,
          ``ISA.X86.Verify.returns_pair] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``ISA.Spend.scriptCheck_pushSequence, ``ISA.Spend.eval_pushSequence,
          ``ISA.RV64.Execute.returns_pushSequence, ``ISA.X86.Execute.returns_pushSequence,
          ``ISA.RV64.Execute.returns_pushSequenceAbsent, ``ISA.X86.Execute.returns_pushSequenceAbsent,
          ``ISA.RV64.Execute.returns_pushSequenceUnexpected,
          ``ISA.X86.Execute.returns_pushSequenceUnexpected,
          ``ISA.RV64.Eval.Payload.returns_pair, ``ISA.X86.Eval.Payload.returns_pair,
          ``ISA.RV64.Verify.PairPushed.test, ``ISA.X86.Verify.PairPushed.test,
          ``ISA.RV64.Verify.finishTwo, ``ISA.X86.Verify.finishPair,
          ``ISA.RV64.returnsC_block, ``ISA.X86.returns_block,
          ``ISA.RV64.checked_of_decodeAt, ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} missing transitive edge to {part}"
      for part in [``ISA.Spend.agree_payload, ``ISA.RV64.Verify.returns_payload,
          ``ISA.X86.Verify.returns_payload] do
        if used.contains part then throwError "{n} unexpectedly uses {part}"
    if n == ``ISA.Spend.agree_payload then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.Spend.scriptCheck_payload, ``ISA.Spend.payloadLength,
          ``ISA.RV64.Execute.returns_payload, ``ISA.X86.Execute.returns_payload,
          ``ISA.RV64.Execute.returns_payloadAbsent, ``ISA.X86.Execute.returns_payloadAbsent,
          ``ISA.RV64.Execute.returns_payloadUnexpected, ``ISA.X86.Execute.returns_payloadUnexpected,
          ``ISA.RV64.Verify.returns_payload, ``ISA.X86.Verify.returns_payload] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``ISA.Spend.Entry.WitnessFields.after, ``ISA.Spend.pushNoTemplates,
          ``ISA.RV64.NewEngine.returns_unexpected, ``ISA.X86.NewEngine.returns_unexpected,
          ``ISA.RV64.NewEngine.returns_witnessAbsent, ``ISA.X86.NewEngine.returns_witnessAbsent,
          ``ISA.RV64.Execute.castScan, ``ISA.X86.Execute.scanPop,
          ``ISA.RV64.StackCopy.returns_payload, ``ISA.X86.StackCopy.returns_payload,
          ``ISA.RV64.Memmove.invoke, ``ISA.X86.Memmove.invoke,
          ``ISA.RV64.returns_block, ``ISA.X86.returns_block,
          ``ISA.RV64.checked_of_decodeAt, ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} missing transitive edge to {part}"
    if n == ``ISA.Spend.agree_numberSuffixAbsent then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.Spend.scriptCheck_numberSuffix,
          ``ISA.RV64.Execute.returns_numberSuffixAbsent, ``ISA.X86.Execute.returns_numberSuffixAbsent,
          ``ISA.RV64.Verify.returns_numberSuffix, ``ISA.X86.Verify.returns_numberSuffix] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``ISA.Spend.noTemplates_numberSuffix, ``ISA.Spend.Entry.WitnessFields.after,
          ``ISA.RV64.BuildWitness.returns_none, ``ISA.X86.BuildWitness.returns_none,
          ``ISA.RV64.NewEngine.callWitness, ``ISA.X86.NewEngine.callWitness,
          ``ISA.RV64.BuildWitness.returns_absent, ``ISA.X86.BuildWitness.returns_absent,
          ``ISA.RV64.NewEngine.returns_witnessAbsent, ``ISA.X86.NewEngine.returns_witnessAbsent,
          ``ISA.RV64.NewEngine.resumeWitness, ``ISA.X86.NewEngine.resumeWitness,
          ``ISA.RV64.Execute.executeNumberSuffix, ``ISA.X86.Execute.executeNumberSuffix,
          ``ISA.RV64.Eval.Numeric.returns_numberSuffix, ``ISA.X86.Eval.Numeric.returns_numberSuffix,
          ``ISA.RV64.checked_of_decodeAt, ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} missing transitive edge to {part}"
      for part in [``ISA.RV64.Execute.returns_numberSuffix, ``ISA.X86.Execute.returns_numberSuffix,
          ``ISA.Spend.agree_numberSuffix] do
        if used.contains part then throwError "{n} accidentally uses witness-disabled path {part}"
    if n == ``ISA.Spend.agree_numberSuffixUnexpected then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.Spend.scriptCheck_numberSuffix, ``ISA.Spend.noTemplates_numberSuffix,
          ``ISA.RV64.NewEngine.returns_unexpected, ``ISA.X86.NewEngine.returns_unexpected,
          ``ISA.RV64.Verify.returns_numberSuffix, ``ISA.X86.Verify.returns_numberSuffix] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``ISA.RV64.BuildWitness.returns_none, ``ISA.X86.BuildWitness.returns_none,
          ``ISA.RV64.NewEngine.callWitness, ``ISA.X86.NewEngine.callWitness, ``ISA.Spend.Entry.WitnessFields.after,
          ``ISA.Spend.Entry.WitnessFields.nonzero, ``ISA.RV64.BuildWitness.run,
          ``ISA.X86.BuildWitness.returns_unexpected,
          ``ISA.RV64.NewEngine.returnUnexpected, ``ISA.X86.NewEngine.rejectWitness,
          ``ISA.RV64.Eval.Numeric.returns_numberSuffix, ``ISA.X86.Eval.Numeric.returns_numberSuffix,
          ``ISA.RV64.checked_of_decodeAt, ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} missing transitive edge to {part}"
    if n == ``ISA.Spend.agree_numberSuffix then
      for part in [``ISA.RV64.Execute.returns_numberSuffix,
          ``ISA.X86.Execute.returns_numberSuffix, ``ISA.RV64.Verify.returns_numberSuffix,
          ``ISA.X86.Verify.returns_numberSuffix, ``ISA.Spend.scriptCheck_numberSuffix,
          ``ISA.RV64.Execute.SingletonChecked.loop, ``ISA.X86.Execute.NopCheckedFor.loop,
          ``ISA.RV64.Eval.Copy.Suffix.loopWith, ``ISA.X86.Eval.Copy.ItemSite.loop,
          ``ISA.RV64.checked_of_decodeAt, ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.Spend.agree_zeroNops then
      for part in [``ISA.RV64.Execute.returns_zeroNops, ``ISA.X86.Execute.returns_zeroNops,
          ``ISA.RV64.Verify.returns_zeroNops, ``ISA.X86.Verify.returns_zeroNops,
          ``ISA.Spend.scriptCheck_zeroNops, ``ISA.RV64.Execute.NopReady.loop,
          ``ISA.X86.Execute.NopToken.loop, ``ISA.RV64.Eval.Copy.Suffix.loop,
          ``ISA.X86.Eval.Copy.NopSite.loop, ``ISA.RV64.checked_of_decodeAt,
          ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == zeroAgreement then
      for part in [``ISA.RV64.Execute.returns_zero, ``ISA.X86.Execute.returns_zero,
          ``ISA.RV64.Verify.returns_zero, ``ISA.X86.Verify.returns_zero,
          ``ISA.Spend.scriptCheck_zero] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == agreement then
      for part in [``ISA.RV64.NewEngine.returns_empty, ``ISA.X86.NewEngine.returns_empty,
          ``ISA.RV64.Verify.returns_empty, ``ISA.X86.Verify.returns_empty,
          ``ISA.Spend.scriptCheck_empty] do
        unless used.contains part do throwError "{n} does not include {part}"
    check env n used

-- Check client-specific dependencies before reporting a path.
set_option maxHeartbeats 800000 in
set_option maxRecDepth 2048 in
run_cmd
  forEachCheckedPath fun env n used => do
    if n == ``ISA.RV64.Verify.returns_empty then
      for part in [``ISA.RV64.Verify.enter, ``ISA.RV64.Verify.both, ``ISA.RV64.Verify.runSig,
          ``ISA.RV64.Verify.runPk, ``ISA.RV64.Verify.thirdFill, ``ISA.RV64.Eval.returns_empty,
          ``ISA.RV64.Memset.arrives, ``ISA.RV64.Verify.reject, ``ISA.RV64.Verify.cleanup,
          ``ISA.RV64.returnsC_block, ``ISA.RV64.checked_of_decodeAt, ``ISA.Spend.scriptCheck_empty] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Verify.testSavedNumber then
      for part in [``ISA.RV64.Verify.positiveItem, ``ISA.RV64.Verify.Suffix.savedTests,
          ``ISA.RV64.Verify.routeShort, ``ISA.RV64.Verify.chooseP2SH,
          ``ISA.RV64.Verify.callP2SH, ``ISA.RV64.Verify.callWitness,
          ``ISA.RV64.Verify.SavedNumber.routed, ``ISA.Spend.noNopTemplates] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Verify.decideSavedNumber then
      for part in [``ISA.RV64.Verify.returnSavedNumber, ``ISA.RV64.Verify.testSavedNumber,
          ``ISA.RV64.Verify.saveNumber, ``ISA.RV64.Verify.evaluateSavedNops,
          ``ISA.Spend.scriptCheck_savedNops, ``ISA.Spend.noNopTemplates,
          ``ISA.Spend.eval_positiveNops, ``ISA.Spend.eval_nops] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Verify.returnSavedNumber then
      for part in [``ISA.RV64.Verify.saveNumber, ``ISA.RV64.Verify.passSavedNumber,
          ``ISA.RV64.Verify.requestPk, ``ISA.RV64.Verify.preparePkKeeping,
          ``ISA.RV64.Verify.evaluateSavedNops, ``ISA.RV64.Verify.evaluateNops,
          ``ISA.RV64.Eval.returns_nops, ``ISA.Spend.eval_positiveNops,
          ``ISA.RV64.returnsC_block, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
      if used.contains ``ISA.RV64.Verify.passStack then
        throwError "{n} unexpectedly uses the P2SH-disabled branch"
    if n == ``ISA.RV64.Verify.saveNumber then
      for part in [``ISA.RV64.Verify.reachCopyPayload, ``ISA.RV64.Verify.finishCopyNumber,
          ``ISA.RV64.Verify.publishCopyNumber, ``ISA.RV64.Verify.copySingle,
          ``ISA.RV64.Verify.installCopy, ``ISA.RV64.Verify.CopySource.after,
          ``ISA.Core.Copy.Prefix.advance, ``ISA.Core.Output.Header.filled,
          ``ISA.RV64.returnsC_block, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
      if used.contains ``ISA.RV64.Verify.passStack then
        throwError "{n} unexpectedly uses the P2SH-disabled branch"
    if n == ``ISA.RV64.Verify.reachCopyPayload then
      for part in [``ISA.RV64.Verify.reachCopyNumber, ``ISA.RV64.Verify.requestStackCopy,
          ``ISA.RV64.Verify.copyPayloadNumber, ``ISA.RV64.Verify.startCopyPayload,
          ``ISA.RV64.Verify.saveCopyVector, ``ISA.RV64.Verify.requestCopyPayload,
          ``ISA.RV64.Verify.CopySource.after, ``ISA.RV64.Verify.betweenSpan,
          ``ISA.RV64.Verify.Numeric.allocator, ``ISA.RV64.Verify.Live.resumed,
          ``ISA.RV64.returnsC_block, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
      if used.contains ``ISA.RV64.Verify.passStack then
        throwError "{n} unexpectedly uses the P2SH-disabled branch"
    if n == ``ISA.RV64.Verify.reachCopyNumber then
      for part in [``ISA.RV64.Verify.unlock_numeric, ``ISA.RV64.Verify.unlocked_numeric,
          ``ISA.RV64.Eval.Numeric.returns_positiveNops, ``ISA.Spend.eval_positiveNops,
          ``ISA.RV64.Verify.copyNumber, ``ISA.RV64.Verify.requestStackCopy,
          ``ISA.RV64.Verify.Loaded.verdictText, ``ISA.RV64.Verify.Preserved.number,
          ``ISA.RV64.returnsC_block, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
      if used.contains ``ISA.RV64.Verify.passStack then
        throwError "{n} unexpectedly uses the P2SH-disabled branch"
    if n == ``ISA.RV64.Verify.returns_numericNops then
      for part in [``ISA.RV64.Verify.reachPkNumeric, ``ISA.RV64.Verify.finishNumericNops,
          ``ISA.RV64.Verify.Legacy.loaded, ``ISA.RV64.Verify.Legacy.environment,
          ``ISA.RV64.Verify.Locking.protectedReads, ``ISA.RV64.Verify.Numeric.countData,
          ``ISA.RV64.Verify.CountData.withDepth, ``ISA.RV64.Verify.mainStackAccess,
          ``ISA.RV64.Verify.evaluateNops, ``ISA.RV64.Eval.returns_nops,
          ``ISA.RV64.Verify.readerWrites, ``ISA.RV64.Verify.splitReader,
          ``ISA.RV64.Verify.testInherited, ``ISA.RV64.Verify.positiveItem,
          ``ISA.RV64.Verify.Legacy.decision, ``ISA.RV64.Verify.finishPlain,
          ``ISA.RV64.Verify.throughPlain, ``ISA.RV64.Verify.retire,
          ``ISA.Spend.scriptCheck_numericNops, ``ISA.Spend.eval_nops,
          ``ISA.RV64.returnsC_block, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
      for skipped in [``ISA.RV64.Verify.invokeWitness, ``ISA.RV64.Verify.invokeP2SH,
          ``ISA.RV64.Eval.returns_empty] do
        if used.contains skipped then throwError "{n} unexpectedly includes {skipped}"
    if n == ``ISA.RV64.Verify.returns_numericEmpty then
      for part in [``ISA.RV64.Verify.reachPkNumeric, ``ISA.RV64.Verify.finishNumericEmpty,
          ``ISA.RV64.Verify.Legacy.environment, ``ISA.RV64.Verify.Legacy.decision,
          ``ISA.RV64.Verify.numericAfterEmpty, ``ISA.RV64.Verify.evaluateKeeping,
          ``ISA.RV64.Verify.testInherited,
          ``ISA.RV64.Eval.returns_empty, ``ISA.RV64.Verify.positiveItem,
          ``ISA.RV64.Verify.routePlain, ``ISA.RV64.Verify.clearProgram,
          ``ISA.RV64.Verify.selectP2SH, ``ISA.RV64.Verify.plain, ``ISA.RV64.Verify.finishPlain,
          ``ISA.RV64.Verify.returnDecision, ``ISA.RV64.Verify.finishOne,
          ``ISA.RV64.Verify.throughPlain, ``ISA.RV64.Verify.retire,
          ``ISA.Spend.scriptCheck_numericEmpty, ``ISA.RV64.returnsC_block,
          ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
      for skipped in [``ISA.RV64.Verify.invokeWitness, ``ISA.RV64.Verify.invokeP2SH] do
        if used.contains skipped then throwError "{n} calls {skipped} with both flags off"
    if n == ``ISA.RV64.Verify.reachPkNumeric then
      for part in [``ISA.RV64.Verify.unlock_numeric, ``ISA.RV64.Verify.passNumber,
          ``ISA.RV64.Verify.passStack, ``ISA.RV64.Verify.Context.protectedReads,
          ``ISA.RV64.Verify.Preserved.number, ``ISA.RV64.Verify.preparePkKeeping,
          ``ISA.RV64.Eval.Numeric.returns_positiveNops, ``ISA.Spend.eval_positiveNops,
          ``ISA.RV64.Memset.arrives, ``ISA.RV64.returnsC_block, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Verify.passStack then
      for part in [``ISA.RV64.Verify.requestPk, ``ISA.RV64.Verify.preparePkKeeping,
          ``ISA.RV64.Verify.invokeKeeping, ``ISA.RV64.Verify.preservedWords,
          ``ISA.RV64.Verify.fourthFillKeeping, ``ISA.RV64.Verify.secondEvalKeeping,
          ``ISA.RV64.Memset.arrives, ``ISA.RV64.Memset.Via.append,
          ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Verify.prepareSig || n == ``ISA.RV64.Verify.preparePk then
      let setup := if n == ``ISA.RV64.Verify.prepareSig then
          [``ISA.RV64.Verify.secondFill, ``ISA.RV64.Verify.firstEval]
        else [``ISA.RV64.Verify.fourthFill, ``ISA.RV64.Verify.secondEval]
      for part in setup ++ [``ISA.RV64.Verify.invoke, ``ISA.RV64.Memset.arrives,
          ``ISA.RV64.Verify.preservedFill, ``ISA.RV64.Memset.Via.append] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Verify.enter then
      for part in [``ISA.RV64.Verify.start, ``ISA.RV64.Guard.returns_initialized,
          ``ISA.RV64.Verify.policyOff, ``ISA.RV64.Verify.firstFill, ``ISA.RV64.resumeSpill,
          ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Verify.returns_empty then
      for part in [``ISA.X86.Verify.enter, ``ISA.X86.Verify.both, ``ISA.X86.Verify.runSig,
          ``ISA.X86.Verify.runPk, ``ISA.X86.Eval.returns_empty, ``ISA.X86.Verify.reject,
          ``ISA.X86.Verify.cleanup, ``ISA.X86.returns_block, ``ISA.X86.checked_of_decodeAt,
          ``ISA.Spend.scriptCheck_empty] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Verify.both then
      for part in [``ISA.X86.Verify.runSig, ``ISA.X86.Verify.first, ``ISA.X86.Verify.copy,
          ``ISA.X86.Verify.runPk, ``ISA.X86.Verify.second, ``ISA.X86.Verify.evaluate,
          ``ISA.X86.Eval.returns_empty, ``ISA.X86.returns_block] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Verify.enter then
      for part in [``ISA.X86.Verify.start, ``ISA.X86.Verify.choose,
          ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Verify.first && !used.contains ``ISA.X86.require_movaps then
      throwError "{n} does not include vector alignment"
    if n == ``ISA.X86.Eval.returns_empty then
      for part in [``ISA.X86.Eval.initialized, ``ISA.X86.Eval.body_eq, ``ISA.X86.Eval.version,
          ``ISA.X86.Eval.setup, ``ISA.X86.Eval.skip, ``ISA.X86.Eval.cleanup, ``ISA.X86.returns_block,
          ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Eval.setup || n == ``ISA.X86.Eval.position then
      for part in [``ISA.X86.require_movaps, ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Eval.initialized then
      for part in [``ISA.X86.Eval.start, ``ISA.X86.Eval.part_eq,
          ``ISA.region_mapped, ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Verify.shortP2SH || n == ``ISA.RV64.Verify.shortWitness then
      for part in [``ISA.RV64.resumeReturnSpill, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Verify.Witness.returns_some then
      for part in [``ISA.RV64.Verify.Witness.decideHeader, ``ISA.RV64.Verify.Witness.range,
          ``ISA.RV64.Verify.Witness.select, ``ISA.RV64.Verify.Witness.newAddress,
          ``ISA.RV64.Verify.Witness.request, ``ISA.RV64.Verify.Witness.reachNew,
          ``ISA.RV64.Verify.Witness.Writes.program, ``ISA.RV64.Verify.Witness.Writes.mapped,
          ``ISA.RV64.Verify.Witness.Writes.spills, ``ISA.RV64.Verify.Witness.Writes.version,
          ``ISA.RV64.Verify.Witness.Runtime, ``ISA.RV64.GetOp.Resumes, ``ISA.Core.Heap.Fresh,
          ``ISA.RV64.Eval.Numeric.ViaNew, ``ISA.RV64.Verify.Witness.Pending.resume,
          ``ISA.RV64.Verify.Witness.resume, ``ISA.RV64.Verify.Witness.afterNew,
          ``ISA.RV64.Verify.Witness.restore, ``BtcLean.Script.witnessProgram?,
          ``ISA.RV64.returnsC_block, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Verify.Witness.afterNew then
      for part in [``ISA.RV64.Verify.Witness.copyProgram, ``ISA.RV64.Verify.Witness.beginCopy,
          ``ISA.RV64.Verify.Witness.copy, ``ISA.Core.Copy.run, ``ISA.Core.Copy.Prefix.advance,
          ``ISA.RV64.Verify.Witness.install, ``ISA.Core.Output.install_holds,
          ``ISA.RV64.Verify.Witness.Spills.after, ``ISA.RV64.Verify.Witness.restore,
          ``ISA.RV64.returnsC_block, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Verify.Witness.returns_none then
      for part in [``ISA.RV64.Verify.Witness.enter, ``ISA.RV64.Verify.Witness.finish,
          ``ISA.RV64.Verify.Witness.checkLength, ``ISA.RV64.Verify.Witness.externalSize,
          ``ISA.RV64.Verify.Witness.inlineHeader, ``ISA.RV64.Verify.Witness.externalHeader,
          ``ISA.RV64.Verify.Witness.version, ``ISA.RV64.Verify.Witness.direct,
          ``ISA.RV64.Verify.Witness.header_eq, ``ISA.RV64.Verify.Witness.versionValue,
          ``ISA.RV64.Verify.Witness.inspect, ``ISA.RV64.Verify.Witness.outside,
          ``ISA.RV64.Verify.Witness.decideHeader, ``BtcLean.Script.witnessProgram?,
          ``ISA.RV64.returnsC_block, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Verify.P2SH.returns_matches then
      for part in [``ISA.RV64.Verify.P2SH.enter, ``ISA.RV64.Verify.P2SH.finish,
          ``ISA.RV64.Verify.P2SH.inlineFirst, ``ISA.RV64.Verify.P2SH.externalFirst,
          ``ISA.RV64.Verify.P2SH.pushLength, ``ISA.RV64.Verify.P2SH.checkLast,
          ``ISA.RV64.Verify.P2SH.inspect, ``ISA.RV64.Verify.P2SH.candidate,
          ``ISA.RV64.Verify.P2SH.mismatch, ``ISA.RV64.Verify.P2SH.matches_spec,
          ``BtcLean.Script.isPayToScriptHash, ``ISA.RV64.returnsC_block,
          ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Verify.reachSig then
      for part in [``ISA.RV64.Verify.readyForSig, ``ISA.RV64.Verify.enter,
          ``ISA.RV64.Verify.prepareSig, ``ISA.RV64.Verify.firstEval,
          ``ISA.RV64.Memset.arrives, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Verify.reachFirst then
      for part in [``ISA.RV64.Verify.reachSig, ``ISA.RV64.Verify.reachPk,
          ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Verify.reachPkNops then
      for part in [``ISA.RV64.Verify.reachSigWithWitness, ``ISA.RV64.Verify.Locking.programAt,
          ``ISA.RV64.Verify.CountData.inputsAt, ``ISA.RV64.Eval.returns_nops,
          ``ISA.RV64.Verify.readerFrameAt, ``ISA.RV64.Verify.Environment.afterReader,
          ``ISA.RV64.Verify.firstEval, ``ISA.RV64.Verify.thirdFill, ``ISA.RV64.Verify.preparePk,
          ``ISA.RV64.Verify.secondEval, ``ISA.RV64.Memset.arrives, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Verify.returns_nopsEmpty then
      for part in [``ISA.RV64.Verify.reachPkNops, ``ISA.RV64.Verify.evaluate,
          ``ISA.RV64.Eval.returns_empty, ``ISA.RV64.Verify.finish, ``ISA.RV64.Verify.reject,
          ``ISA.RV64.Verify.retire, ``ISA.Spend.scriptCheck_nopsEmpty, ``ISA.Spend.eval_nops,
          ``ISA.RV64.returnsC_block, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Verify.returns_opcodeFailure then
      for part in [``ISA.RV64.Verify.reachFirst, ``ISA.RV64.Verify.Locking.programAt,
          ``ISA.RV64.Verify.CountData.inputsAt, ``ISA.RV64.Verify.emptyMainStack,
          ``ISA.RV64.Eval.returns_opcodeFailure, ``ISA.RV64.Verify.failureFrameAt,
          ``ISA.RV64.Verify.finishFailedAt, ``ISA.RV64.Verify.returns_failedSig,
          ``ISA.RV64.Verify.returns_failedPk, ``ISA.RV64.Verify.retire,
          ``ISA.Spend.scriptCheck_opcodeFailure, ``ISA.Spend.eval_opcodeFailure,
          ``ISA.Spend.OpcodeFailure.step_error, ``ISA.Spend.eval_overCount,
          ``ISA.RV64.returnsC_block, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Verify.returns_malformedNops then
      for part in [``ISA.RV64.Verify.reachFirst, ``ISA.RV64.Verify.Locking.programAt,
          ``ISA.RV64.Verify.CountData.inputsAt, ``ISA.RV64.Verify.emptyMainStack,
          ``ISA.RV64.Eval.returns_malformedNops, ``ISA.RV64.Verify.failureFrameAt,
          ``ISA.RV64.Verify.finishFailedAt, ``ISA.RV64.Verify.returns_failedSig,
          ``ISA.RV64.Verify.returns_failedPk, ``ISA.RV64.Verify.retire,
          ``ISA.Spend.scriptCheck_malformedNops, ``ISA.Spend.eval_malformedNops,
          ``ISA.RV64.returnsC_block, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Verify.returns_direct then
      for part in [``ISA.RV64.Verify.reachFirst, ``ISA.RV64.Verify.Locking.programAt,
          ``ISA.RV64.Eval.returns_direct, ``ISA.RV64.Verify.failureFrameAt,
          ``ISA.RV64.Verify.finishFailedAt, ``ISA.RV64.Verify.returns_failedSig,
          ``ISA.RV64.Verify.returns_failedPk, ``ISA.RV64.Verify.retire,
          ``ISA.Spend.scriptCheck_direct, ``ISA.Spend.eval_direct,
          ``ISA.RV64.returnsC_block, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Verify.returns_badUnlock then
      for part in [``ISA.RV64.Verify.reachSig, ``ISA.RV64.Verify.Locking.programAt,
          ``ISA.RV64.Eval.returns_malformed, ``ISA.RV64.Eval.returns_disabled,
          ``ISA.RV64.Eval.returns_invalid, ``ISA.RV64.Eval.returns_underflow,
          ``ISA.RV64.Verify.emptyMainStack, ``ISA.RV64.Verify.failureFrameAt,
          ``ISA.RV64.Verify.finishFailedAt, ``ISA.RV64.Verify.returnAfterFailureAt,
          ``ISA.RV64.Verify.returns_failedSig, ``ISA.RV64.Verify.failedSig,
          ``ISA.RV64.Verify.retire, ``ISA.Spend.scriptCheck_badUnlock,
          ``ISA.Spend.eval_malformed, ``ISA.Spend.eval_disabled, ``ISA.Spend.eval_invalid,
          ``ISA.Spend.eval_underflow, ``ISA.RV64.returnsC_block, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
      for later in [``ISA.RV64.Verify.thirdFill, ``ISA.RV64.Verify.secondEval] do
        if used.contains later then throwError "{n} unexpectedly depends on {later}"
    if n == ``ISA.RV64.Verify.reachPk then
      for part in [``ISA.RV64.Verify.enter, ``ISA.RV64.Verify.initialized,
          ``ISA.RV64.Verify.runSig, ``ISA.RV64.Eval.returns_empty,
          ``ISA.RV64.Verify.thirdFill, ``ISA.RV64.Verify.preparePk,
          ``ISA.RV64.Verify.invoke, ``ISA.RV64.Verify.secondEval,
          ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Verify.returns_oversize then
      for part in [``ISA.RV64.Verify.reachPk, ``ISA.RV64.Verify.Locking.program,
          ``ISA.RV64.Verify.readerInputs, ``ISA.RV64.Eval.Payload.returns_oversize,
          ``ISA.RV64.Verify.discardFrame, ``ISA.RV64.Verify.discardMapped,
          ``ISA.RV64.Verify.returnAfterFailure, ``ISA.RV64.Verify.returns_failedPk,
          ``ISA.Spend.scriptCheck_oversize, ``ISA.Spend.eval_oversize,
          ``ISA.RV64.returnsC_block, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Verify.returns_underflow then
      for part in [``ISA.RV64.Verify.reachPk, ``ISA.RV64.Verify.Locking.program,
          ``ISA.RV64.Eval.returns_underflow, ``ISA.RV64.Verify.failureFrame,
          ``ISA.RV64.Verify.finishFailed, ``ISA.RV64.Verify.returns_failedPk,
          ``ISA.RV64.Verify.retire, ``ISA.Spend.scriptCheck_underflow, ``ISA.Spend.eval_underflow,
          ``ISA.Spend.step_underflow, ``ISA.RV64.returnsC_block, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Verify.returns_invalid then
      for part in [``ISA.RV64.Verify.reachPk, ``ISA.RV64.Verify.Locking.program,
          ``ISA.RV64.Eval.returns_invalid, ``ISA.RV64.Verify.failureFrame,
          ``ISA.RV64.Verify.finishFailed, ``ISA.RV64.Verify.returns_failedPk,
          ``ISA.RV64.Verify.retire, ``ISA.Spend.scriptCheck_invalid, ``ISA.Spend.eval_invalid,
          ``ISA.RV64.returnsC_block, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Verify.returns_disabled then
      for part in [``ISA.RV64.Verify.reachPk, ``ISA.RV64.Verify.Locking.program,
          ``ISA.RV64.Eval.returns_disabled, ``ISA.RV64.Verify.failureFrame,
          ``ISA.RV64.Verify.finishFailed, ``ISA.RV64.Verify.returns_failedPk,
          ``ISA.RV64.Verify.retire, ``ISA.Spend.scriptCheck_disabled, ``ISA.Spend.eval_disabled,
          ``ISA.RV64.returnsC_block, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Verify.returns_malformed then
      for part in [``ISA.RV64.Verify.reachPk, ``ISA.RV64.Verify.Locking.program,
          ``ISA.RV64.Eval.returns_malformed, ``ISA.RV64.Verify.failureFrame,
          ``ISA.RV64.Verify.finishFailed, ``ISA.RV64.Verify.returns_failedPk,
          ``ISA.RV64.Verify.retire, ``ISA.Spend.scriptCheck_malformed, ``ISA.Spend.eval_malformed,
          ``ISA.RV64.returnsC_block, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Verify.returns_overCount then
      for part in [``ISA.RV64.Verify.reachPk, ``ISA.RV64.Verify.Locking.program,
          ``ISA.RV64.Verify.CountData.inputs, ``ISA.RV64.Eval.returns_overCount,
          ``ISA.RV64.Verify.countFrame, ``ISA.RV64.Verify.finishCount,
          ``ISA.RV64.Verify.failedPk, ``ISA.RV64.Verify.returns_failedPk,
          ``ISA.RV64.Verify.retire, ``ISA.Spend.scriptCheck_overCount, ``ISA.Spend.eval_overCount,
          ``ISA.RV64.returnsC_block, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Verify.pairTest then
      for part in [``ISA.RV64.Verify.startPair, ``ISA.RV64.Verify.PairPushed.mapped,
          ``ISA.RV64.Verify.PairPushed.test, ``ISA.RV64.Verify.truthPrefix,
          ``ISA.RV64.Verify.PairPushed.allocations, ``ISA.RV64.Verify.secondItem,
          ``ISA.RV64.Verify.topItem, ``ISA.RV64.Verify.scanItem, ``ISA.RV64.Verify.pairLength,
          ``ISA.RV64.Verify.PushLibrary.after, ``ISA.RV64.Verify.PairLibrary.after,
          ``ISA.RV64.Verify.PairTables.after, ``ISA.RV64.Verify.Locking.program,
          ``ISA.RV64.Verify.Zero.reader, ``ISA.RV64.Verify.Zero.inputs,
          ``ISA.RV64.Eval.Payload.returns_pair, ``ISA.RV64.Eval.Payload.secondGrowth,
          ``ISA.RV64.Eval.Payload.secondCopy, ``ISA.RV64.Eval.Payload.finishPair,
          ``ISA.RV64.Eval.Payload.returns_boundedPush, ``ISA.RV64.Eval.Payload.returns_released,
          ``ISA.RV64.Eval.Payload.release, ``ISA.RV64.StackCopy.returns_growth,
          ``ISA.RV64.StackCopy.moveExisting, ``ISA.RV64.StackCopy.releaseSpans,
          ``ISA.RV64.StackCopy.returns_moved, ``ISA.RV64.StackCopy.releaseOld,
          ``ISA.RV64.StackCopy.installMoved, ``ISA.RV64.Eval.retireAfter,
          ``ISA.RV64.returnsC_block, ``ISA.RV64.checked_of_decodeAt,
          ``ISA.Spend.eval_pushSequence] do
        unless used.contains part do throwError "{n} does not include {part}"
      for part in [``ISA.RV64.Verify.Pushed.test, ``ISA.RV64.Verify.singleItem,
          ``ISA.RV64.Eval.Payload.returns_single, ``ISA.RV64.Eval.Payload.returns_push] do
        if used.contains part then throwError "{n} unexpectedly uses {part}"
    if n == ``ISA.RV64.Verify.returns_pair then
      for part in [``ISA.RV64.Verify.reachPk, ``ISA.RV64.Verify.Suffix.continuationFor,
          ``ISA.RV64.Verify.Locking.pair, ``ISA.RV64.Verify.pairTest,
          ``ISA.RV64.Verify.PairPushed.finish, ``ISA.RV64.Verify.Continuation.afterPush,
          ``ISA.RV64.Verify.externalAfterPush, ``ISA.RV64.Verify.PairPushed.items,
          ``ISA.RV64.Verify.PairPushed.read, ``ISA.RV64.Verify.PairPushed.mapped,
          ``ISA.RV64.Verify.returnFalsePair, ``ISA.RV64.Verify.finishPairShort,
          ``ISA.RV64.Verify.finishTwo, ``ISA.RV64.Verify.dropArray,
          ``ISA.RV64.Verify.destroyNext, ``ISA.RV64.Verify.retire,
          ``ISA.RV64.Eval.Payload.returns_pair, ``ISA.Spend.scriptCheck_pushSequence,
          ``ISA.Spend.PushSequence.noTemplates, ``ISA.RV64.returnsC_block,
          ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
      for part in [``ISA.RV64.Verify.returns_payload, ``ISA.RV64.Verify.finishOne] do
        if used.contains part then throwError "{n} unexpectedly uses {part}"
    if n == ``ISA.RV64.Verify.returns_payload then
      for part in [``ISA.RV64.Verify.Continuation.afterPush, ``ISA.RV64.Verify.externalAfterPush] do
        unless used.contains part do throwError "{n} does not include {part}"
      for part in [``ISA.RV64.Verify.reachPk, ``ISA.RV64.Verify.Locking.program,
          ``ISA.RV64.Verify.Zero.reader, ``ISA.RV64.Verify.Zero.inputs,
          ``ISA.RV64.Verify.PushLibrary.after, ``ISA.RV64.Eval.Payload.returns_single,
          ``ISA.RV64.Verify.Pushed.test, ``ISA.RV64.Verify.singleItem, ``ISA.RV64.Verify.scanItem,
          ``ISA.RV64.Verify.Pushed.finish, ``ISA.RV64.Verify.returnFalseItem,
          ``ISA.RV64.Verify.rejectItem, ``ISA.RV64.Verify.TemplateEnv.afterEval,
          ``ISA.RV64.Verify.P2SH.returns_matches, ``ISA.RV64.Verify.Witness.returns_none,
          ``ISA.RV64.Verify.finishShort, ``ISA.RV64.Verify.finishOne, ``ISA.RV64.Verify.retire,
          ``ISA.Spend.pushNoTemplates, ``ISA.Spend.scriptCheck_payload,
          ``ISA.RV64.returnsC_block, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Verify.returns_zeroOverLimit then
      for part in [``ISA.RV64.Verify.reachPk, ``ISA.RV64.Verify.Locking.program,
          ``ISA.RV64.Verify.Zero.inputs, ``ISA.RV64.Verify.Zero.suffix,
          ``ISA.RV64.Verify.CountData.inputs, ``ISA.RV64.Eval.Copy.returns_zeroOverLimit,
          ``ISA.RV64.Eval.Copy.Suffix.beforeLast, ``ISA.RV64.Eval.Copy.Suffix.preserved,
          ``ISA.RV64.Eval.overSuffix, ``ISA.RV64.Eval.overItem, ``ISA.RV64.Eval.repeatNop,
          ``ISA.RV64.Eval.readToken, ``ISA.RV64.Eval.failCount, ``ISA.RV64.Eval.recordCount,
          ``ISA.RV64.Eval.returns_countError, ``ISA.RV64.Verify.readAfterItem,
          ``ISA.RV64.Verify.frameAfterItem, ``ISA.RV64.Verify.Zero.cleanupWith,
          ``ISA.RV64.Verify.failedItem, ``ISA.RV64.Verify.overReady,
          ``ISA.RV64.Verify.finishOverItem, ``ISA.RV64.Verify.finishOne,
          ``ISA.RV64.Verify.retire, ``ISA.Spend.eval_zeroOverLimit,
          ``ISA.Spend.verifyScript_zeroOverLimit, ``ISA.Spend.scriptCheck_zeroOverLimit] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Verify.returns_numberOverLimit then
      for part in [``ISA.RV64.Verify.reachPk, ``ISA.RV64.Verify.Locking.program,
          ``ISA.RV64.Verify.Numeric.positive, ``ISA.RV64.Verify.numberSuffixInputs,
          ``ISA.RV64.Eval.Numeric.beginSuffix, ``ISA.RV64.Eval.Numeric.suffixPayload,
          ``ISA.RV64.Eval.Numeric.returns_numberOverLimit,
          ``ISA.RV64.Eval.Copy.Suffix.beforeLast, ``ISA.RV64.Eval.overSuffix,
          ``ISA.RV64.Eval.overItem, ``ISA.RV64.Eval.failCount, ``ISA.RV64.Eval.readToken,
          ``ISA.RV64.Eval.repeatNop, ``ISA.RV64.Eval.returns_countError,
          ``ISA.RV64.Verify.readAfterItem, ``ISA.RV64.Verify.frameAfterItem,
          ``ISA.RV64.Verify.failedItem, ``ISA.RV64.Verify.overReady,
          ``ISA.RV64.Verify.finishOverItem, ``ISA.RV64.Verify.finishOne,
          ``ISA.RV64.Verify.retire, ``ISA.Spend.eval_numberOverLimit,
          ``ISA.Spend.verifyScript_numberOverLimit, ``ISA.Spend.scriptCheck_numberOverLimit] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Verify.returns_numberSuffix then
      for part in [``ISA.RV64.Eval.firstToken, ``ISA.RV64.Eval.afterRead,
          ``ISA.RV64.Eval.Numeric.Positive.afterReadAt, ``ISA.RV64.Eval.Numeric.push,
          ``ISA.RV64.Eval.Numeric.serialize, ``ISA.RV64.Eval.Numeric.insert,
          ``ISA.RV64.Number.returns_small, ``ISA.RV64.StackMove.returns_first,
          ``ISA.RV64.Eval.Numeric.transfer, ``ISA.RV64.Eval.Numeric.factor,
          ``ISA.RV64.Eval.Numeric.retainedReads, ``ISA.RV64.Eval.continueLoop,
          ``ISA.RV64.Eval.limit, ``ISA.RV64.Eval.advance,
          ``ISA.RV64.Eval.Numeric.returns_positive, ``ISA.RV64.Eval.Numeric.beginSuffix,
          ``ISA.RV64.Eval.Copy.Suffix.restartWith, ``ISA.RV64.Eval.Copy.Suffix.nopInputsWith,
          ``ISA.RV64.Eval.Copy.Suffix.readWith, ``ISA.RV64.Eval.Copy.Suffix.loopWith,
          ``ISA.RV64.Eval.Numeric.suffixResult, ``ISA.RV64.Eval.Numeric.clearNumber,
          ``ISA.RV64.Eval.readToken, ``ISA.RV64.Eval.repeatNop, ``ISA.RV64.Eval.nopNext,
          ``ISA.RV64.Eval.nopToLimit, ``ISA.RV64.Eval.finishNop, ``ISA.RV64.Eval.returns_last,
          ``ISA.RV64.Eval.retireStatus, ``ISA.RV64.Verify.reachPk,
          ``ISA.RV64.Verify.Locking.program, ``ISA.RV64.Verify.Numeric.positive,
          ``ISA.RV64.Verify.Suffix.numberInputs, ``ISA.RV64.Eval.Numeric.Positive.nopInputs,
          ``ISA.RV64.Verify.Suffix.continuationFor,
          ``ISA.RV64.Eval.Numeric.returns_numberSuffix, ``ISA.RV64.Verify.testPositive,
          ``ISA.RV64.Verify.Nonmatching.after, ``ISA.RV64.Verify.Nonmatching.p2sh,
          ``ISA.RV64.Verify.Nonmatching.witness, ``ISA.RV64.Verify.P2SH.returns_matches,
          ``ISA.RV64.Verify.Witness.returns_none, ``ISA.RV64.Verify.Continuation.finish,
          ``ISA.RV64.Verify.FromPk.returned, ``ISA.RV64.Verify.retire,
          ``ISA.Spend.noTemplates_numberSuffix, ``ISA.Spend.eval_numberSuffix,
          ``ISA.Spend.verifyScript_numberSuffix, ``ISA.Spend.scriptCheck_numberSuffix,
          ``ISA.RV64.checked_of_decodeAt, ``ISA.RV64.checked_arrives_block] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Verify.returns_zeroNops then
      for part in [``ISA.RV64.Eval.Copy.readyAt, ``ISA.RV64.Eval.Copy.copied,
          ``ISA.RV64.Eval.copyNext, ``ISA.RV64.Eval.Copy.beginSuffix,
          ``ISA.RV64.Eval.Copy.Suffix.restart, ``ISA.RV64.Eval.Copy.Suffix.nopInputs,
          ``ISA.RV64.Eval.Copy.Suffix.read, ``ISA.RV64.Eval.Copy.Suffix.loop,
          ``ISA.RV64.Eval.Copy.Suffix.result, ``ISA.RV64.Eval.finishNop,
          ``ISA.RV64.Eval.firstToken, ``ISA.RV64.Eval.afterRead, ``ISA.RV64.Eval.callCopy,
          ``ISA.RV64.StackCopy.returns_first, ``ISA.RV64.Eval.copyLimit,
          ``ISA.RV64.Eval.advance, ``ISA.RV64.Eval.readToken, ``ISA.RV64.Eval.readTokenKeeping,
          ``ISA.RV64.Eval.repeatNop, ``ISA.RV64.Eval.repeatNopKeeping, ``ISA.RV64.Eval.nopNext,
          ``ISA.RV64.Eval.nopToLimit, ``ISA.RV64.Eval.returns_last,
          ``ISA.RV64.Eval.returns_success, ``ISA.RV64.Eval.retireStatus,
          ``ISA.RV64.Verify.reachPk, ``ISA.RV64.Verify.Locking.program,
          ``ISA.RV64.Verify.Zero.inputs, ``ISA.RV64.Verify.Zero.suffix,
          ``ISA.RV64.Verify.CountData.inputs, ``ISA.RV64.Verify.Zero.finish,
          ``ISA.RV64.Verify.Zero.cleanup, ``ISA.RV64.Verify.zeroRead,
          ``ISA.RV64.Verify.testZero, ``ISA.RV64.Verify.singleItem,
          ``ISA.RV64.Verify.returnFalse, ``ISA.RV64.Verify.rejectItem,
          ``ISA.RV64.Verify.finishOne, ``ISA.RV64.Verify.retire,
          ``ISA.RV64.Eval.Copy.returns_zeroNops, ``ISA.Spend.eval_zeroNops,
          ``ISA.Spend.verifyScript_zeroNops, ``ISA.Spend.scriptCheck_zeroNops,
          ``ISA.RV64.checked_of_decodeAt, ``ISA.RV64.returnsC_block] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Verify.returns_zero then
      for part in [``ISA.RV64.Verify.reachPk, ``ISA.RV64.Verify.Locking.program,
          ``ISA.RV64.Verify.Zero.inputs, ``ISA.RV64.Eval.Copy.returns_zero,
          ``ISA.RV64.Verify.Zero.cleanup, ``ISA.RV64.Verify.zeroRead,
          ``ISA.RV64.Verify.testZero, ``ISA.RV64.Verify.singleItem,
          ``ISA.RV64.Verify.returnFalse, ``ISA.RV64.Verify.rejectItem,
          ``ISA.RV64.Verify.finishOne, ``ISA.RV64.Verify.retire, ``ISA.Spend.scriptCheck_zero,
          ``ISA.RV64.returnsC_block, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Verify.unlock_numeric then
      for part in [``ISA.RV64.Verify.reachSigWithWitness, ``ISA.RV64.Verify.Locking.programAt,
          ``ISA.RV64.Verify.Numeric.positiveAt, ``ISA.RV64.Eval.Numeric.returns_positiveNops,
          ``ISA.RV64.Verify.unlocked_numeric, ``ISA.RV64.Verify.frameAfterCall,
          ``ISA.RV64.Verify.firstEval, ``ISA.RV64.Memset.arrives, ``ISA.Spend.eval_positiveNops,
          ``ISA.RV64.returnsC_block, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Verify.returns_bothNops then
      for part in [``ISA.RV64.Verify.reachPkNops, ``ISA.RV64.Verify.splitReader,
          ``ISA.RV64.Verify.Loaded.reader, ``ISA.RV64.Verify.Environment.reader,
          ``ISA.RV64.Verify.Locking.readerFrame, ``ISA.RV64.Verify.Numeric.reader,
          ``ISA.RV64.Verify.Suffix.reader, ``ISA.RV64.Verify.fromNopPk,
          ``ISA.RV64.Eval.Numeric.returns_positiveNops, ``ISA.RV64.Verify.testPositive,
          ``ISA.RV64.Verify.P2SH.returns_matches, ``ISA.RV64.Verify.Witness.returns_none,
          ``ISA.RV64.Verify.Continuation.finish, ``ISA.RV64.Verify.FromPk.returnedProtected,
          ``ISA.RV64.Verify.retire, ``ISA.Spend.scriptCheck_bothNops,
          ``ISA.RV64.returnsC_block, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Verify.returns_positiveNops then
      for part in [``ISA.RV64.Verify.reachPk, ``ISA.RV64.Verify.Locking.program,
          ``ISA.RV64.Verify.Numeric.positive, ``ISA.RV64.Verify.Suffix.continuationFor,
          ``ISA.RV64.Eval.Numeric.returns_positiveNops, ``ISA.RV64.Eval.afterNops,
          ``ISA.RV64.Verify.testPositive, ``ISA.RV64.Verify.Nonmatching.after,
          ``ISA.RV64.Verify.P2SH.returns_matches, ``ISA.RV64.Verify.Witness.returns_none,
          ``ISA.RV64.Verify.Continuation.finish, ``ISA.RV64.Verify.FromPk.returned,
          ``ISA.RV64.Verify.retire, ``ISA.Spend.noTemplates, ``ISA.Spend.scriptCheck_positiveNops,
          ``ISA.RV64.returnsC_block, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.VerifyWitness.agrees then
      for part in [``ISA.RV64.VerifyWitness.positiveEntry, ``ISA.RV64.VerifyWitness.loaded,
          ``ISA.RV64.VerifyWitness.frames, ``ISA.RV64.VerifyWitness.environment,
          ``ISA.RV64.VerifyWitness.fills, ``ISA.RV64.VerifyWitness.ready,
          ``ISA.RV64.VerifyWitness.unlocking, ``ISA.RV64.VerifyWitness.locking,
          ``ISA.RV64.VerifyWitness.numeric, ``ISA.RV64.VerifyWitness.suffix,
          ``ISA.RV64.VerifyWitness.heap, ``ISA.RV64.VerifyWitness.allocations,
          ``ISA.RV64.VerifyWitness.releases, ``ISA.RV64.Verify.returns_positive,
          ``ISA.Spend.PositiveExample.ordered, ``ISA.Spend.PositiveExample.selected,
          ``ISA.Spend.PositiveExample.spent, ``ISA.Spend.PositiveExample.sig,
          ``ISA.Spend.PositiveExample.pk] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.VerifyDupFixture.agrees then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.RV64.Verify.returns_dup, ``ISA.RV64.VerifySplitFixture.gaps,
          ``ISA.RV64.VerifySplitFixture.dupTable,
          ``ISA.RV64.VerifySplitFixture.loaded, ``ISA.RV64.VerifySplitFixture.environment,
          ``ISA.RV64.VerifySplitFixture.unlocking, ``ISA.RV64.VerifySplitFixture.locking,
          ``ISA.RV64.VerifySplitFixture.suffix, ``ISA.RV64.VerifySplitFixture.legacy,
          ``ISA.RV64.VerifySplitFixture.pushLibrary, ``ISA.RV64.VerifySplitFixture.library,
          ``ISA.RV64.VerifySequencePool.unlockHeap, ``ISA.RV64.VerifySequencePool.dupRuntime,
          ``ISA.RV64.VerifySequenceFixture.releases] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``ISA.Core.SplitScript.scripts, ``ISA.Core.SplitScript.single,
          ``ISA.RV64.VerifySequencePool.inherited, ``ISA.RV64.VerifySequencePool.growAt,
          ``ISA.RV64.VerifySequencePool.dupAddress, ``ISA.RV64.VerifySequencePool.dupReleases,
          ``ISA.RV64.Verify.lockingDup, ``ISA.RV64.Verify.DupPushed.finish] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.RV64.Verify.returns_dup then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.Spend.scriptCheck_dup,
          ``ISA.RV64.Verify.reachSplitPush, ``ISA.RV64.Verify.SplitGaps.resumeToken,
          ``ISA.RV64.Verify.Pushed.inherited, ``ISA.RV64.Verify.lockingDup,
          ``ISA.RV64.Verify.DupPushed.finish] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``ISA.RV64.Verify.Suffix.continuationWithStack, ``ISA.RV64.Verify.Zero.siteAt,
          ``ISA.RV64.Verify.DupTable.after,
          ``ISA.RV64.Verify.Legacy.restore, ``ISA.RV64.Verify.Suffix.disabled,
          ``ISA.RV64.Verify.Zero.protectedReads, ``ISA.RV64.Verify.Pushed.inherited,
          ``ISA.RV64.Verify.setupLockingPush, ``ISA.RV64.Verify.PairTables.protectedReads,
          ``ISA.RV64.Verify.PairLibrary.protectedReads, ``ISA.RV64.Verify.lockingDup,
          ``ISA.RV64.Verify.ThroughStack.original, ``ISA.RV64.Verify.DupPushed.finish,
          ``ISA.RV64.Verify.SplitGaps.resumeToken,
          ``ISA.RV64.Verify.unlock_payload, ``ISA.RV64.Verify.passPayload,
          ``ISA.RV64.Verify.MainStack.finish, ``ISA.RV64.Verify.finishSequence,
          ``ISA.RV64.Eval.Payload.returns_single, ``ISA.RV64.Eval.Dup.returns_dup,
          ``ISA.RV64.Eval.Dup.Run.mapped, ``ISA.RV64.Eval.Dup.Call.discard] do
        unless used.contains part do throwError "{n} omits {part}"
      for part in [``ISA.RV64.Verify.lockingPush, ``ISA.RV64.Verify.returns_splitPush,
          ``ISA.RV64.Eval.Payload.Sequence.returns_splitPush] do
        if used.contains part then throwError "{n} unexpectedly uses {part}"
    if n == ``ISA.RV64.VerifySplitFixture.agrees then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.RV64.Verify.returns_splitPush, ``ISA.RV64.VerifySplitFixture.gaps,
          ``ISA.RV64.VerifySplitFixture.loaded, ``ISA.RV64.VerifySplitFixture.environment,
          ``ISA.RV64.VerifySplitFixture.unlocking, ``ISA.RV64.VerifySplitFixture.locking,
          ``ISA.RV64.VerifySplitFixture.suffix, ``ISA.RV64.VerifySplitFixture.legacy,
          ``ISA.RV64.VerifySplitFixture.pushLibrary, ``ISA.RV64.VerifySplitFixture.library,
          ``ISA.RV64.VerifySequencePool.unlockHeap, ``ISA.RV64.VerifySequencePool.splitRuntime,
          ``ISA.RV64.VerifySequenceFixture.releases] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``ISA.Core.SplitScript.scripts, ``ISA.Core.SplitScript.single,
          ``ISA.RV64.VerifySequencePool.inherited, ``ISA.RV64.VerifySequencePool.insertionAt,
          ``ISA.RV64.Verify.lockingPush, ``ISA.RV64.Verify.SplitPushed.finish] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.RV64.Verify.returns_splitPush then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.Spend.scriptCheck_splitPush,
          ``ISA.RV64.Verify.reachSplitPush, ``ISA.RV64.Verify.SplitGaps.resume,
          ``ISA.RV64.Verify.Pushed.inherited, ``ISA.RV64.Verify.lockingPush,
          ``ISA.RV64.Verify.SplitPushed.finish] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``ISA.RV64.Verify.Suffix.continuationWithStack, ``ISA.RV64.Verify.Zero.siteAt,
          ``ISA.RV64.Verify.Legacy.restore, ``ISA.RV64.Verify.Suffix.disabled,
          ``ISA.RV64.Verify.Zero.protectedReads, ``ISA.RV64.Verify.Pushed.inherited,
          ``ISA.RV64.Verify.setupLockingPush, ``ISA.RV64.Verify.PairTables.protectedReads,
          ``ISA.RV64.Verify.PairLibrary.protectedReads, ``ISA.RV64.Verify.lockingPush,
          ``ISA.RV64.Verify.ThroughStack.original, ``ISA.RV64.Verify.SplitPushed.finish,
          ``ISA.RV64.Verify.SplitGaps.resume,
          ``ISA.RV64.Verify.unlock_payload, ``ISA.RV64.Verify.passPayload,
          ``ISA.RV64.Verify.MainStack.finish, ``ISA.RV64.Verify.finishSequence,
          ``ISA.RV64.Eval.Payload.returns_single, ``ISA.RV64.Eval.Payload.Sequence.returns_splitPush,
          ``ISA.RV64.Eval.Payload.Sequence.Position.insert, ``ISA.RV64.Eval.Payload.Sequence.finishAt] do
        unless used.contains part do throwError "{n} omits {part}"
      for part in [``ISA.RV64.Verify.reachPk, ``ISA.RV64.Verify.returns_sequence] do
        if used.contains part then throwError "{n} unexpectedly uses {part}"
    if n == ``ISA.RV64.VerifySplitFixture.KeyHash.reachBoundSigCall then
      for (caller, parts) in [
          (n, [``ISA.RV64.VerifySplitFixture.KeyHash.reachSigCall,
            ``ISA.RV64.VerifySplitFixture.KeyHash.CheckSigThrough.extend,
            ``ISA.RV64.VerifySplitFixture.KeyHash.AtSigCall.bind]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.existsBoundSigCall, [
            ``ISA.RV64.VerifySplitFixture.KeyHash.reachBoundSigCall,
            ``ISA.RV64.VerifySplitFixture.KeyHash.CheckSigThrough.witness]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.AtSigCall.bind, [
            ``ISA.RV64.VerifySplitFixture.KeyHash.Active.baseVersion,
            ``ISA.RV64.VerifySplitFixture.KeyHash.Active.control]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.enterHash, [
            ``ISA.RV64.VerifySplitFixture.KeyHash.lockSlots_of_call,
            ``ISA.RV64.VerifySplitFixture.KeyHash.duplicate, ``ISA.RV64.Eval.Dup.enterHashKeeping,
            ``ISA.RV64.Eval.SigSlots.after]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.duplicate, [``ISA.RV64.Eval.Dup.Prefix.step,
            ``ISA.RV64.Eval.SigSlots.after]),
          (``ISA.RV64.VerifySplitFixture.reachDupPrefix, [``ISA.RV64.Verify.MainStack.enterDup]),
          (``ISA.RV64.Verify.MainStack.enterDup, [``ISA.RV64.Eval.Dup.enterPrefix]),
          (``ISA.RV64.Eval.Dup.enterPrefix, [``ISA.RV64.Eval.firstTokenWithMask,
            ``ISA.RV64.Eval.handlerAtWithState]),
          (``ISA.RV64.Eval.firstTokenWithMask, [``ISA.RV64.Eval.firstReader,
            ``ISA.RV64.Eval.readTokenKeeping, ``ISA.RV64.Eval.SigSlots.after]),
          (``ISA.RV64.Eval.startLoop, [``ISA.RV64.Eval.bounds, ``ISA.RV64.Eval.vectors,
            ``ISA.RV64.Eval.beginLoop, ``ISA.RV64.Eval.testCursor, ``ISA.RV64.Eval.SigSlots.after]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.LoopData.after, [
            ``ISA.RV64.VerifySplitFixture.KeyHash.LockSlots.after]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.Controls.after, [
            ``ISA.RV64.VerifySplitFixture.KeyHash.LockSlots.after]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.Controls.charge, [
            ``ISA.RV64.VerifySplitFixture.KeyHash.LockSlots.after]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.PushedCommitment.active, [
            ``ISA.RV64.VerifySplitFixture.KeyHash.Controls.after,
            ``ISA.RV64.VerifySplitFixture.KeyHash.Controls.read]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.Active.sigFrame, [
            ``ISA.RV64.VerifySplitFixture.KeyHash.LockSlots.after])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.RV64.checked_of_decodeAt, ``ISA.WithInputs.intro,
            ``ISA.RV64.Eval.readTokenFrame, ``ISA.RV64.Eval.firstIteration,
            ``ISA.RV64.Eval.Dup.readHash, ``ISA.RV64.Eval.Dup.dispatchHash,
            ``ISA.RV64.VerifySplitFixture.KeyHash.Stacked.advance,
            ``ISA.RV64.VerifySplitFixture.KeyHash.Active.read,
            ``ISA.RV64.VerifySplitFixture.KeyHash.Active.charged,
            ``ISA.RV64.VerifySplitFixture.KeyHash.Active.sigFrame,
            ``ISA.RV64.VerifySequencePool.respond, ``ISA.RV64.Memcmp.Reply.zero,
            ``ISA.EvalImages.coreRV64EvalCheckSig] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.RV64.VerifySplitFixture.KeyHash.reachSigCall then
      for (caller, parts) in [
          (n, [``ISA.RV64.VerifySplitFixture.KeyHash.reachCheckSig,
            ``ISA.RV64.VerifySplitFixture.KeyHash.CheckSigThrough.extend,
            ``ISA.RV64.VerifySplitFixture.KeyHash.Entered.invoke,
            ``ISA.RV64.VerifySplitFixture.KeyHash.AtSigCall.operands]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.Entered.invoke, [
            ``ISA.RV64.VerifySplitFixture.KeyHash.Entered.selectSig,
            ``ISA.RV64.VerifySplitFixture.KeyHash.sigSetup,
            ``ISA.RV64.VerifySplitFixture.KeyHash.sigJump,
            ``ISA.RV64.VerifySplitFixture.KeyHash.Active.sigFrame,
            ``ISA.RV64.VerifySplitFixture.KeyHash.ImageAt.mapped,
            ``ISA.RV64.VerifySequenceFixture.executable]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.Entered.selectSig, [
            ``ISA.RV64.VerifySplitFixture.KeyHash.selectSig,
            ``ISA.RV64.VerifySplitFixture.KeyHash.ImageAt.factor]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.Active.sigFrame, [
            ``ISA.RV64.VerifySplitFixture.KeyHash.sigMemory_read,
            ``ISA.RV64.Eval.Payload.Sequence.Store.afterReads,
            ``ISA.RV64.VerifySplitFixture.KeyHash.Caller.change]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.sigJump, [
            ``ISA.RV64.VerifySplitFixture.KeyHash.sigMemory_slots]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.AtSigCall.operands, [
            ``ISA.Core.StackItems.Contents.head, ``ISA.Core.StackItems.Contents.tail,
            ``ISA.Core.Heap.Fresh.apart])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.RV64.checked_of_decodeAt, ``ISA.RV64.Memcmp.Reply.zero,
            ``ISA.RV64.VerifySequencePool.respond, ``ISA.EvalImages.coreRV64EvalCheckSig,
            ``ISA.EvalImages.coreRV64EvalCheckSigBase,
            ``ISA.RV64.VerifySequencePool.Images.checkSig, ``ISA.RV64.StackMove.inverse,
            ``ISA.RV64.returnsC_block] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.RV64.VerifySplitFixture.KeyHash.reachCheckSig then
      for (caller, parts) in [
          (n, [``ISA.RV64.VerifySplitFixture.KeyHash.passComparison,
            ``ISA.RV64.VerifySplitFixture.KeyHash.OperandsThrough.extend,
            ``ISA.RV64.VerifySplitFixture.KeyHash.EqualSuccess.enter]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.EqualSuccess.enter, [
            ``ISA.RV64.VerifySplitFixture.KeyHash.Active.advance,
            ``ISA.RV64.VerifySplitFixture.KeyHash.Active.enter,
            ``ISA.RV64.VerifySplitFixture.KeyHash.ImageAt.suffix]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.passComparison, [
            ``ISA.RV64.VerifySplitFixture.KeyHash.branchCaller,
            ``ISA.RV64.VerifySplitFixture.KeyHash.OperandsThrough.extend,
            ``ISA.RV64.VerifySplitFixture.KeyHash.Decided.release,
            ``ISA.RV64.VerifySplitFixture.KeyHash.Decided.active,
            ``ISA.RV64.VerifySplitFixture.KeyHash.Active.afterPop]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.Decided.release, [
            ``ISA.RV64.VerifySplitFixture.KeyHash.popAllocated,
            ``ISA.RV64.VerifySplitFixture.KeyHash.Decided.trueItem,
            ``ISA.RV64.VerifySplitFixture.KeyHash.Decided.header]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.popAllocated, [
            ``ISA.RV64.VerifySplitFixture.KeyHash.savePop,
            ``ISA.RV64.VerifySplitFixture.KeyHash.popNonzero,
            ``ISA.RV64.VerifySplitFixture.KeyHash.popTail,
            ``ISA.RV64.VerifySplitFixture.KeyHash.popSaved,
            ``ISA.RV64.VerifySplitFixture.KeyHash.ImageAt.deleteAt]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.Decided.active, [
            ``ISA.RV64.VerifySplitFixture.KeyHash.Decided.stackAfterPop,
            ``ISA.RV64.VerifySplitFixture.KeyHash.Decided.controls,
            ``ISA.RV64.VerifySplitFixture.KeyHash.DeleteAt.image,
            ``ISA.RV64.VerifySplitFixture.KeyHash.Caller.change]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.Active.afterPop, [
            ``ISA.RV64.VerifySplitFixture.KeyHash.checkPair,
            ``ISA.RV64.VerifySplitFixture.KeyHash.Active.preserved])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.RV64.checked_of_decodeAt, ``ISA.RV64.Memcmp.Reply.zero,
            ``ISA.RV64.VerifySequencePool.respond, ``ISA.RV64.VerifySequencePool.atDelete,
            ``ISA.RV64.returnsC_block, ``ISA.EvalImages.coreRV64PopStack] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.RV64.VerifySplitFixture.KeyHash.reject then
      for (caller, parts) in [
          (n, [``ISA.RV64.VerifySplitFixture.KeyHash.failComparison,
            ``ISA.RV64.VerifySplitFixture.KeyHash.OperandsThrough.extend,
            ``ISA.RV64.VerifySplitFixture.KeyHash.EqualFailure.finish,
            ``ISA.Spend.scriptCheck_keyHashReject]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.EqualFailure.finish, [
            ``ISA.RV64.VerifySplitFixture.KeyHash.EqualFailure.start,
            ``ISA.RV64.VerifySplitFixture.KeyHash.EqualFailure.empty,
            ``ISA.RV64.VerifySplitFixture.KeyHash.Decided.header,
            ``ISA.RV64.VerifySplitFixture.KeyHash.Decided.prefix, ``ISA.RV64.Verify.finishStackNull,
            ``ISA.RV64.VerifySequenceFixture.releases]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.EqualFailure.start, [``ISA.RV64.Verify.failedItem,
            ``ISA.RV64.VerifySplitFixture.KeyHash.ImageAt.mapped]),
          (``ISA.RV64.Verify.finishStackNull, [``ISA.RV64.Verify.Pending.finishNull,
            ``ISA.RV64.Verify.Pending.firstAt]),
          (``ISA.RV64.Verify.Pending.finishNull, [``ISA.RV64.Verify.NullTail.finish,
            ``ISA.RV64.Verify.destroyNext]),
          (``ISA.RV64.Verify.NullTail.finish, [``ISA.RV64.Verify.NullTail.skip,
            ``ISA.RV64.Verify.returnArray])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.RV64.checked_of_decodeAt, ``ISA.RV64.Memcmp.Reply.zero,
            ``ISA.RV64.VerifySequencePool.respond, ``ISA.RV64.VerifySequencePool.atDelete,
            ``ISA.RV64.returnsC_block, ``ISA.RV64.Eval.retireAfter, ``ISA.Spend.eval_keyHashReject] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.RV64.VerifySplitFixture.KeyHash.failComparison then
      for (caller, parts) in [
          (n, [``ISA.RV64.VerifySplitFixture.KeyHash.branchCaller,
            ``ISA.RV64.VerifySplitFixture.KeyHash.OperandsThrough.extend,
            ``ISA.RV64.VerifySplitFixture.KeyHash.Decided.failure]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.Decided.failure, [
            ``ISA.RV64.VerifySplitFixture.KeyHash.Decided.caller,
            ``ISA.RV64.VerifySplitFixture.KeyHash.Decided.fields,
            ``ISA.RV64.VerifySplitFixture.KeyHash.reportFailure,
            ``ISA.RV64.VerifySplitFixture.KeyHash.Caller.status,
            ``ISA.RV64.VerifySplitFixture.KeyHash.Caller.releaseReader,
            ``ISA.RV64.VerifySplitFixture.KeyHash.DeleteAt.image]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.Caller.releaseReader, [
            ``ISA.RV64.Eval.Payload.release, ``ISA.RV64.VerifySplitFixture.KeyHash.ImageAt.deleteAt,
            ``ISA.RV64.Eval.retireAfter]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.reportFailure, [
            ``ISA.RV64.VerifySplitFixture.KeyHash.resumeStore])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.RV64.checked_of_decodeAt, ``ISA.RV64.Memcmp.Reply.zero,
            ``ISA.RV64.VerifySequencePool.respond, ``ISA.RV64.VerifySequencePool.atDelete,
            ``ISA.RV64.VerifySplitFixture.KeyHash.branchResult, ``ISA.RV64.returnsC_block] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.RV64.VerifySplitFixture.KeyHash.branchCaller then
      for (caller, parts) in [
          (n, [``ISA.RV64.VerifySplitFixture.KeyHash.branchBoolean,
            ``ISA.RV64.VerifySplitFixture.KeyHash.OperandsThrough.extend,
            ``ISA.RV64.VerifySplitFixture.KeyHash.Decided.caller]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.Decided.caller, [
            ``ISA.RV64.VerifySplitFixture.KeyHash.Active.preserved,
            ``ISA.RV64.VerifySplitFixture.KeyHash.Caller.change,
            ``ISA.RV64.VerifySplitFixture.KeyHash.Decided.read]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.Decided.read, [
            ``ISA.RV64.VerifySplitFixture.KeyHash.filledBoolean_read]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.Caller.change, [
            ``ISA.RV64.VerifySplitFixture.KeyHash.Caller.after]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.enterHash, [
            ``ISA.RV64.VerifySplitFixture.KeyHash.callerAtHash,
            ``ISA.RV64.Eval.Dup.enterHashKeeping, ``ISA.RV64.VerifySplitFixture.KeyHash.duplicate]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.Stacked.advance, [
            ``ISA.RV64.VerifySplitFixture.KeyHash.Stacked.caller,
            ``ISA.RV64.VerifySplitFixture.KeyHash.HashFrame.caller,
            ``ISA.RV64.VerifySplitFixture.KeyHash.Caller.change]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.PushedCommitment.active, [
            ``ISA.RV64.VerifySplitFixture.KeyHash.Caller.read,
            ``ISA.RV64.VerifySplitFixture.KeyHash.Caller.change]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.Active.read, [
            ``ISA.RV64.VerifySplitFixture.KeyHash.Caller.read]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.Active.charged, [
            ``ISA.RV64.VerifySplitFixture.KeyHash.Caller.change]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.PairRemoved.after, [
            ``ISA.RV64.VerifySplitFixture.KeyHash.Caller.change])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.RV64.checked_of_decodeAt, ``ISA.RV64.Memcmp.Reply.zero,
            ``ISA.RV64.VerifySequencePool.respond, ``ISA.RV64.VerifySplitFixture.KeyHash.popDigest,
            ``ISA.RV64.VerifySplitFixture.KeyHash.popCommitment,
            ``ISA.RV64.VerifySplitFixture.KeyHash.branchResult] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.RV64.VerifySplitFixture.KeyHash.branchBoolean then
      for (caller, parts) in [
          (n, [``ISA.RV64.VerifySplitFixture.KeyHash.fillBoolean,
            ``ISA.RV64.VerifySplitFixture.KeyHash.OperandsThrough.extend,
            ``ISA.RV64.VerifySplitFixture.KeyHash.Filled.branch]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.Filled.branch, [
            ``ISA.RV64.VerifySplitFixture.KeyHash.Filled.fields,
            ``ISA.RV64.VerifySplitFixture.KeyHash.commitResult,
            ``ISA.RV64.VerifySplitFixture.KeyHash.branchResult]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.Filled.fields, [
            ``ISA.RV64.VerifySplitFixture.KeyHash.filledBoolean_read]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.filledBoolean_read, [
            ``ISA.RV64.VerifySplitFixture.KeyHash.installedBoolean_frame]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.commitResult, [
            ``ISA.RV64.VerifySplitFixture.KeyHash.resumeStore,
            ``ISA.RV64.VerifySplitFixture.KeyHash.writableAt])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.RV64.checked_of_decodeAt, ``ISA.RV64.StackMove.inverse,
            ``ISA.RV64.Memcmp.Reply.zero, ``ISA.RV64.VerifySplitFixture.KeyHash.popDigest,
            ``ISA.RV64.VerifySplitFixture.KeyHash.popCommitment,
            ``ISA.RV64.VerifySplitFixture.KeyHash.copyBoolean] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.RV64.VerifySplitFixture.KeyHash.fillBoolean then
      for (caller, parts) in [
          (n, [``ISA.RV64.VerifySplitFixture.KeyHash.prepareBoolean,
            ``ISA.RV64.VerifySplitFixture.KeyHash.OperandsThrough.extend,
            ``ISA.RV64.VerifySplitFixture.KeyHash.PreparedBoolean.fill]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.PreparedBoolean.fill, [
            ``ISA.RV64.VerifySplitFixture.KeyHash.installBoolean,
            ``ISA.RV64.VerifySplitFixture.KeyHash.copyBoolean,
            ``ISA.RV64.VerifySplitFixture.KeyHash.ImageAt.trueByte,
            ``ISA.RV64.VerifySplitFixture.KeyHash.DepthRegs.trans]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.copyBoolean, [
            ``ISA.RV64.VerifySplitFixture.KeyHash.resumeStore,
            ``ISA.RV64.VerifySplitFixture.KeyHash.writableAt]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.installBoolean, [
            ``ISA.RV64.VerifySplitFixture.KeyHash.resumeStore,
            ``ISA.RV64.VerifySplitFixture.KeyHash.writableAt,
            ``ISA.RV64.VerifySplitFixture.KeyHash.installedBoolean_source]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.AtCompare.test, [``ISA.RV64.Eval.Equal.equalityBit,
            ``ISA.RV64.Memcmp.Reply.zero]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.Entered.compare, [
            ``ISA.RV64.VerifySplitFixture.KeyHash.Entered.select, ``ISA.RV64.Eval.Equal.arguments]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.Entered.select, [``ISA.RV64.Eval.Equal.select])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.RV64.checked_of_decodeAt, ``ISA.RV64.StackMove.inverse,
            ``ISA.RV64.VerifySequencePool.respond, ``ISA.RV64.VerifySequencePool.unchanged,
            ``ISA.RV64.Memcmp.Reply.zero, ``ISA.RV64.VerifySplitFixture.KeyHash.popDigest,
            ``ISA.RV64.VerifySplitFixture.KeyHash.popCommitment] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.RV64.VerifySplitFixture.KeyHash.prepareBoolean then
      for (caller, parts) in [
          (n, [``ISA.RV64.VerifySplitFixture.KeyHash.afterOperands,
            ``ISA.RV64.VerifySplitFixture.KeyHash.OperandsThrough.extend,
            ``ISA.RV64.VerifySplitFixture.KeyHash.AfterPair.prepare]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.AfterPair.prepare, [
            ``ISA.RV64.VerifySplitFixture.KeyHash.AfterPair.choose,
            ``ISA.RV64.VerifySplitFixture.KeyHash.Choice.provide,
            ``ISA.RV64.VerifySplitFixture.KeyHash.FromHandler.booleanSpace]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.AfterPair.choose, [
            ``ISA.RV64.VerifySplitFixture.KeyHash.selectBoolean,
            ``ISA.RV64.VerifySplitFixture.KeyHash.clearBoolean,
            ``ISA.RV64.VerifySplitFixture.KeyHash.ImageAt.boolean]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.clearBoolean, [
            ``ISA.RV64.VerifySplitFixture.KeyHash.resumeStore,
            ``ISA.RV64.VerifySplitFixture.KeyHash.writableAt]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.Choice.provide, [
            ``ISA.RV64.VerifySplitFixture.KeyHash.trueBoolean,
            ``ISA.RV64.VerifySplitFixture.KeyHash.emptyBoolean,
            ``ISA.RV64.VerifySplitFixture.KeyHash.booleanReply,
            ``ISA.RV64.VerifyPairExample.allocated]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.booleanReply, [``ISA.RV64.VerifySequencePool.atNew,
            ``ISA.RV64.VerifySequencePool.allocation]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.FromHandler.booleanSpace, [
            ``ISA.RV64.VerifySplitFixture.KeyHash.FromHandler.reuse])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.RV64.checked_of_decodeAt, ``ISA.RV64.Memcmp.Reply.zero,
            ``ISA.RV64.VerifySequencePool.respond,
            ``ISA.RV64.VerifySplitFixture.KeyHash.ImageAt.field,
            ``ISA.RV64.VerifySplitFixture.KeyHash.popDigest,
            ``ISA.RV64.VerifySplitFixture.KeyHash.popCommitment] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.RV64.VerifySplitFixture.KeyHash.afterOperands then
      for (caller, parts) in [
          (n, [``ISA.RV64.VerifySplitFixture.KeyHash.compareCommitment,
            ``ISA.RV64.VerifySplitFixture.KeyHash.HashThrough.continueWith,
            ``ISA.RV64.VerifySplitFixture.KeyHash.Compared.remove,
            ``ISA.RV64.VerifySplitFixture.KeyHash.PairRemoved.after,
            ``ISA.RV64.VerifySplitFixture.KeyHash.PairRemoved.index]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.Compared.remove, [
            ``ISA.RV64.VerifySplitFixture.KeyHash.popCommitment,
            ``ISA.RV64.VerifySplitFixture.KeyHash.popDigest,
            ``ISA.RV64.VerifySplitFixture.KeyHash.Active.pair,
            ``ISA.RV64.VerifySplitFixture.KeyHash.ImageAt.deleteAt]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.ImageAt.deleteAt, [
            ``ISA.RV64.VerifySequencePool.atDelete,
            ``ISA.RV64.VerifySplitFixture.KeyHash.ImageAt.mapped]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.PairRemoved.after, [
            ``ISA.RV64.Eval.Payload.Sequence.Store.pop,
            ``ISA.RV64.VerifySplitFixture.KeyHash.DeleteAt.image,
            ``ISA.RV64.VerifySplitFixture.KeyHash.Active.preserved,
            ``ISA.RV64.VerifySplitFixture.KeyHash.Controls.after]),
          (``ISA.RV64.Eval.Payload.Sequence.Store.pop, [``ISA.Core.StackItems.Owned.prefix,
            ``ISA.Core.StackItems.Contents.prefix,
            ``ISA.RV64.Eval.Payload.Sequence.Store.afterReads])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.RV64.checked_of_decodeAt, ``ISA.RV64.Memcmp.Reply.zero,
            ``ISA.RV64.VerifySequencePool.unchanged,
            ``ISA.RV64.VerifySplitFixture.KeyHash.popped_threeItems,
            ``ISA.RV64.VerifySequencePool.respond] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.RV64.VerifySplitFixture.KeyHash.compareCommitment then
      for (caller, parts) in [
          (n, [``ISA.RV64.VerifySplitFixture.KeyHash.equalEntry,
            ``ISA.RV64.VerifySplitFixture.KeyHash.HashThrough.continueWith,
            ``ISA.RV64.VerifySplitFixture.KeyHash.Entered.compare,
            ``ISA.RV64.VerifySplitFixture.KeyHash.PushedCommitment.array_eq,
            ``ISA.RV64.Memcmp.possible, ``ISA.RV64.VerifySplitFixture.KeyHash.AtCompare.test]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.Entered.compare, [
            ``ISA.RV64.VerifySplitFixture.KeyHash.Entered.select,
            ``ISA.RV64.VerifySplitFixture.KeyHash.Active.pair, ``ISA.RV64.Eval.Equal.arguments,
            ``ISA.RV64.VerifySplitFixture.KeyHash.ImageAt.compare,
            ``ISA.RV64.VerifySplitFixture.KeyHash.poolSpan,
            ``ISA.RV64.VerifySplitFixture.KeyHash.Active.preserved]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.Entered.select, [
            ``ISA.RV64.VerifySplitFixture.KeyHash.ImageAt.factor, ``ISA.RV64.Eval.Equal.select]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.ImageAt.compare, [
            ``ISA.RV64.VerifySplitFixture.KeyHash.ImageAt.field,
            ``ISA.RV64.VerifySplitFixture.KeyHash.ImageAt.mapped, ``ISA.RV64.Memcmp.throughStub]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.AtCompare.test, [
            ``ISA.RV64.VerifySplitFixture.KeyHash.Active.pair, ``ISA.RV64.Memcmp.Reply.zero,
            ``ISA.RV64.Eval.Equal.equalityBit,
            ``ISA.RV64.VerifySplitFixture.KeyHash.Active.preserved]),
          (``ISA.RV64.Memcmp.Reply.zero, [``ISA.Core.Memcmp.Response.zero]),
          (``ISA.RV64.Memcmp.possible, [``ISA.Core.Memcmp.Response.canonical])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.RV64.checked_of_decodeAt, ``ISA.RV64.VerifySequencePool.respond,
            ``ISA.RV64.VerifySplitFixture.KeyHash.ImageAt.trace,
            ``ISA.RV64.VerifySplitFixture.KeyHash.Active.dispatch, ``ISA.RV64.Memcmp.Request,
            ``ISA.Core.Memcmp.reads] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.RV64.VerifySplitFixture.KeyHash.equalEntry then
      for (caller, parts) in [
          (n, [``ISA.RV64.VerifySplitFixture.KeyHash.pushCommitment,
            ``ISA.RV64.VerifySplitFixture.KeyHash.HashThrough.continueWith,
            ``ISA.RV64.VerifySplitFixture.KeyHash.PushedCommitment.equalEntry]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.PushedCommitment.equalEntry, [
            ``ISA.RV64.VerifySplitFixture.KeyHash.PushedCommitment.next,
            ``ISA.RV64.VerifySplitFixture.KeyHash.ImageAt.suffix,
            ``ISA.RV64.VerifySplitFixture.KeyHash.Active.enter]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.PushedCommitment.next, [
            ``ISA.RV64.VerifySplitFixture.KeyHash.PushedCommitment.active,
            ``ISA.RV64.VerifySplitFixture.KeyHash.Active.advance]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.PushedCommitment.active, [
            ``ISA.RV64.VerifySplitFixture.KeyHash.PushedCommitment.image]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.Active.advance, [
            ``ISA.RV64.Eval.Payload.advancePush]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.Active.enter, [
            ``ISA.RV64.VerifySplitFixture.KeyHash.Active.read,
            ``ISA.RV64.VerifySplitFixture.KeyHash.Active.dispatch]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.Active.read, [
            ``ISA.RV64.VerifySplitFixture.KeyHash.Active.call,
            ``ISA.RV64.VerifySplitFixture.KeyHash.ImageAt.reader, ``ISA.RV64.Eval.Payload.readAgain,
            ``ISA.RV64.VerifySplitFixture.KeyHash.Active.stackAfterRead,
            ``ISA.RV64.VerifySplitFixture.KeyHash.Controls.read]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.Active.call, [``ISA.RV64.Eval.callReader]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.Active.dispatch, [
            ``ISA.RV64.VerifySplitFixture.KeyHash.ImageAt.interpreter,
            ``ISA.RV64.VerifySplitFixture.KeyHash.ImageAt.table, ``ISA.RV64.Eval.dispatchOpcode,
            ``ISA.RV64.VerifySplitFixture.KeyHash.Active.charged]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.Active.charged, [
            ``ISA.RV64.VerifySplitFixture.KeyHash.Active.chargedStore,
            ``ISA.RV64.VerifySplitFixture.KeyHash.Controls.charge])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.RV64.checked_of_decodeAt, ``ISA.RV64.VerifySequencePool.respond,
            ``ISA.RV64.VerifySplitFixture.KeyHash.ImageAt.trace,
            ``ISA.RV64.VerifySplitFixture.KeyHash.checkedStatic, ``ISA.RV64.Eval.opcodeOffset] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.RV64.VerifySplitFixture.KeyHash.pushCommitment then
      for (caller, parts) in [
          (n, [``ISA.RV64.VerifySplitFixture.KeyHash.readCommitment, ``ISA.RV64.VerifySplitFixture.KeyHash.HashThrough.continueWith, ``ISA.RV64.VerifySplitFixture.KeyHash.LiteralRead.place,
            ``ISA.RV64.VerifySplitFixture.KeyHash.Placed.store, ``ISA.RV64.VerifySequencePool.spare, ``ISA.RV64.VerifySequencePool.unchanged]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.LiteralRead.place, [``ISA.RV64.VerifySplitFixture.KeyHash.LiteralRead.layout, ``ISA.RV64.VerifySplitFixture.KeyHash.LiteralRead.calls,
            ``ISA.RV64.Eval.Payload.sparePush, ``ISA.RV64.Eval.Payload.spareLimit]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.LiteralRead.layout, [``ISA.RV64.VerifySplitFixture.KeyHash.LiteralRead.store, ``ISA.RV64.VerifySplitFixture.KeyHash.LiteralRead.registers,
            ``ISA.RV64.VerifySplitFixture.KeyHash.FromHandler.inverse, ``ISA.RV64.Eval.Payload.Kept.slot]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.LiteralRead.calls, [``ISA.RV64.VerifySplitFixture.KeyHash.LiteralRead.move, ``ISA.RV64.Eval.Payload.Sequence.InsertHeap]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.LiteralRead.move, [``ISA.RV64.VerifySplitFixture.KeyHash.FromHandler.move, ``ISA.RV64.Eval.Numeric.ViaNew.mapped]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.Placed.store, [``ISA.RV64.Eval.Payload.Sequence.appendDuring,
            ``ISA.RV64.Eval.Payload.Sequence.installed,
            ``ISA.RV64.Eval.Payload.Sequence.SpareNew.fresh])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.RV64.checked_of_decodeAt, ``ISA.RV64.VerifySequencePool.respond,
          ``ISA.RV64.Eval.Payload.Spare.Layout.dispatch, ``ISA.RV64.VerifySequencePool.dataAddress,
          ``ISA.RV64.Eval.Payload.Spare.Ready.check] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.RV64.VerifySplitFixture.KeyHash.readCommitment then
      for (caller, parts) in [
          (n, [``ISA.RV64.VerifySplitFixture.KeyHash.commitmentSupply, ``ISA.RV64.VerifySplitFixture.KeyHash.HashThrough.continueWith,
            ``ISA.RV64.VerifySplitFixture.KeyHash.Continued.read]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.Continued.read, [``ISA.RV64.VerifySplitFixture.KeyHash.Stacked.inputs, ``ISA.RV64.VerifySplitFixture.KeyHash.Stacked.scriptEnd,
            ``ISA.RV64.Eval.Payload.read, ``BtcLean.Script.Token.read_pushEncoding]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.Stacked.inputs, [``ISA.RV64.VerifySplitFixture.KeyHash.FromHandler.code, ``ISA.RV64.VerifySplitFixture.KeyHash.Stacked.mapped]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.Stacked.scriptEnd, [``ISA.RV64.VerifySplitFixture.KeyHash.Stacked.constant,
            ``ISA.Core.SequenceScript.readSize, ``ISA.RV64.VerifySequenceFixture.cell]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.Stacked.constant, [``ISA.RV64.VerifySplitFixture.KeyHash.Stacked.read, ``ISA.RV64.VerifySplitFixture.KeyHash.duplicateRead,
            ``ISA.RV64.CheckedTrace.frame])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.RV64.checked_of_decodeAt, ``ISA.RV64.VerifySequencePool.respond,
          ``ISA.RV64.Eval.Dup.enterHashKeeping, ``ISA.RV64.Eval.callReader,
          ``ISA.RV64.VerifySplitFixture.KeyHash.LoopData.after, ``ISA.RV64.VerifySplitFixture.KeyHash.Writing.control, ``ISA.RV64.VerifySplitFixture.KeyHash.Stacked.control] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.RV64.VerifySplitFixture.KeyHash.commitmentSupply then
      for (caller, parts) in [
          (n, [``ISA.RV64.VerifySplitFixture.KeyHash.reachCommitment,
            ``ISA.RV64.VerifySplitFixture.KeyHash.HashThrough.continueWith,
            ``ISA.RV64.VerifySplitFixture.KeyHash.Continued.supply]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.Continued.supply,
            [``ISA.RV64.VerifySplitFixture.KeyHash.FromHandler.earlier, ``ISA.RV64.VerifySplitFixture.KeyHash.Stacked.index,
            ``ISA.RV64.VerifySequencePool.allocator, ``ISA.RV64.VerifySequencePool.readerAddress,
            ``ISA.RV64.VerifySequencePool.insertion]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.Stacked.index,
            [``ISA.RV64.VerifySplitFixture.KeyHash.FromHandler.index, ``ISA.RV64.VerifySplitFixture.KeyHash.reuseReply,
            ``ISA.RV64.VerifySequencePool.moved, ``ISA.RV64.VerifySequencePool.deleted, ``ISA.RV64.VerifySequencePool.unchanged]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.FromHandler.index,
            [``ISA.RV64.VerifySequencePool.copied, ``ISA.RV64.VerifySequencePool.dataAddress,
            ``ISA.RV64.VerifySequencePool.largerAddress, ``ISA.RV64.VerifySequencePool.unchanged])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.RV64.checked_of_decodeAt, ``ISA.RV64.VerifySequencePool.respond,
          ``ISA.RV64.VerifySequencePool.privateTag, ``ISA.Core.SequencePool.Reserved.payloadFresh,
          ``ISA.Core.SequencePool.reader_fresh] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.RV64.VerifySplitFixture.KeyHash.reachCommitment then
      for (caller, parts) in [
          (n, [``ISA.RV64.VerifySplitFixture.KeyHash.stackResult, ``ISA.RV64.VerifySplitFixture.KeyHash.Stacked.advance,
            ``ISA.RV64.VerifySplitFixture.KeyHash.RipemdFinalizing.origin,
            ``ISA.RV64.VerifySplitFixture.KeyHash.RipemdFinalizing.control]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.RipemdFinalizing.control,
            [``ISA.RV64.VerifySplitFixture.KeyHash.Writing.control, ``ISA.RV64.VerifySplitFixture.KeyHash.RipemdFinalizing.read]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.Stacked.advance,
            [``ISA.RV64.VerifySplitFixture.KeyHash.Stacked.control, ``ISA.RV64.VerifySplitFixture.KeyHash.Stacked.rest,
            ``ISA.RV64.VerifySplitFixture.KeyHash.FromHandler.inverse,
            ``ISA.RV64.Eval.continueLoop, ``ISA.RV64.Eval.executableWindow]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.FromHandler.inverse,
            [``ISA.RV64.VerifySplitFixture.KeyHash.duplicateRead, ``ISA.RV64.VerifySplitFixture.KeyHash.readonlyInverse,
            ``ISA.RV64.EngineWitness.Segment.mapped])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.RV64.checked_of_decodeAt, ``ISA.RV64.VerifySequencePool.respond,
          ``ISA.EvalImages.coreRV64InverseThree, ``ISA.RV64.Eval.limit,
          ``ISA.RV64.Eval.advance, ``ISA.Core.StackItems.Owned.appendWithArray] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.RV64.VerifySplitFixture.KeyHash.stackResult then
      for (caller, parts) in [
          (n, [``ISA.RV64.VerifySplitFixture.KeyHash.hashReturned,
            ``ISA.RV64.VerifySplitFixture.KeyHash.HashThrough.continueWith,
            ``ISA.RV64.VerifySplitFixture.KeyHash.Hashed.allocate, ``ISA.RV64.VerifySplitFixture.KeyHash.Allocated.copy,
            ``ISA.RV64.VerifySplitFixture.KeyHash.Copied.release, ``ISA.RV64.VerifySplitFixture.KeyHash.Copied.stacked]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.Copied.release,
            [``ISA.RV64.VerifySplitFixture.KeyHash.publishCall, ``ISA.RV64.VerifySplitFixture.KeyHash.resumeAfterDelete,
            ``ISA.RV64.VerifySplitFixture.KeyHash.Copied.ends, ``ISA.RV64.VerifySequencePool.atDelete]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.Copied.stacked,
            [``ISA.RV64.VerifySplitFixture.KeyHash.Copied.header, ``ISA.RV64.VerifySplitFixture.KeyHash.Copied.append]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.Copied.append,
            [``ISA.RV64.VerifySplitFixture.KeyHash.Copied.earlier, ``ISA.RV64.VerifySplitFixture.KeyHash.Copied.third,
            ``ISA.Core.StackItems.Owned.appendWithArray])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.RV64.checked_of_decodeAt, ``ISA.RV64.VerifySequencePool.respond,
          ``ISA.TokenizerImages.coreRV64SizedDelete, ``ISA.RV64.Memmove.invoke,
          ``ISA.Core.StackItems.Contents.append, ``BtcLean.Hash160.hash160] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.RV64.VerifySplitFixture.KeyHash.copyResult then
      for (caller, parts) in [
          (n, [``ISA.RV64.VerifySplitFixture.KeyHash.hashReturned,
            ``ISA.RV64.VerifySplitFixture.KeyHash.HashThrough.continueWith,
            ``ISA.RV64.VerifySplitFixture.KeyHash.Hashed.allocate, ``ISA.RV64.VerifySplitFixture.KeyHash.Allocated.copy]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.Allocated.copy,
            [``ISA.RV64.VerifySplitFixture.KeyHash.Allocated.move, ``ISA.RV64.VerifySplitFixture.KeyHash.Allocated.source,
            ``ISA.RV64.VerifySplitFixture.KeyHash.transfer, ``ISA.RV64.Memmove.invoke,
            ``ISA.RV64.VerifySequencePool.moves]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.Allocated.move,
            [``ISA.RV64.VerifySplitFixture.KeyHash.FromHandler.move, ``ISA.RV64.VerifySplitFixture.KeyHash.reservedFrame]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.FromHandler.move,
            [``ISA.RV64.VerifySplitFixture.KeyHash.FromHandler.code, ``ISA.RV64.VerifySplitFixture.KeyHash.duplicateRead,
            ``ISA.RV64.VerifySplitFixture.library, ``ISA.RV64.VerifySplitFixture.KeyHash.readonlyMove])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.RV64.checked_of_decodeAt, ``ISA.RV64.VerifySequencePool.respond,
          ``ISA.SpendImages.coreRV64MemmovePLT, ``ISA.RV64.Memmove.arrives,
          ``ISA.RV64.VerifySequencePool.move, ``BtcLean.Hash160.hash160] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.RV64.VerifySplitFixture.KeyHash.allocateResult then
      for (caller, parts) in [
          (n, [``ISA.RV64.VerifySplitFixture.KeyHash.hashReturned,
            ``ISA.RV64.VerifySplitFixture.KeyHash.HashThrough.continueWith,
            ``ISA.RV64.VerifySplitFixture.KeyHash.Hashed.allocate]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.Hashed.allocate,
            [``ISA.RV64.VerifySplitFixture.KeyHash.Hashed.drop, ``ISA.RV64.VerifySplitFixture.KeyHash.FromHandler.reuse,
            ``ISA.RV64.VerifySplitFixture.KeyHash.clearCall, ``ISA.RV64.VerifySplitFixture.KeyHash.reuseReply,
            ``ISA.RV64.VerifySplitFixture.KeyHash.Dropped.mapped]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.FromHandler.reuse,
            [``ISA.RV64.VerifySequencePool.pairLayout, ``ISA.RV64.VerifySequencePool.largerAddress,
            ``ISA.RV64.VerifySequencePool.dataAddress, ``ISA.Core.SequencePool.Reserved.payloadFresh]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.reuseReply,
            [``ISA.RV64.VerifySequencePool.atNew, ``ISA.RV64.VerifySequencePool.allocation])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.RV64.checked_of_decodeAt, ``ISA.RV64.VerifySequencePool.respond,
          ``ISA.TokenizerImages.coreRV64OperatorNew, ``ISA.TokenizerImages.coreRV64SizedDelete] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.RV64.VerifySplitFixture.KeyHash.dropCopy then
      for (caller, parts) in [
          (n, [``ISA.RV64.VerifySplitFixture.KeyHash.hashReturned,
            ``ISA.RV64.VerifySplitFixture.KeyHash.HashThrough.continueWith,
            ``ISA.RV64.VerifySplitFixture.KeyHash.Hashed.drop]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.HashThrough.continueWith,
            [``ISA.RV64.VerifySplitFixture.KeyHash.RipemdFinalizing.origin]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.RipemdFinalizing.origin,
            [``ISA.RV64.VerifySplitFixture.KeyHash.Writing.origin,
            ``ISA.RV64.VerifySplitFixture.KeyHash.RipemdFinalizing.loop,
            ``ISA.RV64.VerifySplitFixture.KeyHash.RipemdFinalizing.outside]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.RipemdFinalizing.loop,
            [``ISA.RV64.VerifySplitFixture.KeyHash.returned_abi]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.Hashed.drop,
            [``ISA.RV64.VerifySplitFixture.KeyHash.FromHandler.stack,
            ``ISA.RV64.VerifySplitFixture.KeyHash.FromHandler.code,
            ``ISA.RV64.VerifySplitFixture.KeyHash.popCall, ``ISA.Core.StackItems.Owned.fresh,
            ``ISA.RV64.VerifySequencePool.atDelete])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.TokenizerImages.coreRV64SizedDelete,
          ``ISA.RV64.checked_of_decodeAt, ``ISA.RV64.VerifySequencePool.respond] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.RV64.VerifySplitFixture.KeyHash.hashReturned then
      for (caller, parts) in [
          (n, [``ISA.RV64.VerifySplitFixture.KeyHash.callWrite,
            ``ISA.RV64.VerifySplitFixture.KeyHash.Writing.finalizing,
            ``ISA.RV64.VerifySplitFixture.KeyHash.Finalizing.ripemd,
            ``ISA.RV64.VerifySplitFixture.KeyHash.RipemdEntry.write,
            ``ISA.RV64.VerifySplitFixture.KeyHash.RipemdWriting.finalizing,
            ``ISA.RV64.VerifySplitFixture.KeyHash.RipemdFinalizing.hashed]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.RipemdEntry.initialize,
            [``ISA.RV64.VerifySplitFixture.KeyHash.ripemdPrologue,
            ``ISA.RV64.VerifySplitFixture.KeyHash.ripemdStores,
            ``ISA.RV64.VerifySplitFixture.KeyHash.ripemdReturn,
            ``ISA.RV64.VerifySplitFixture.KeyHash.constructedRipemd_initial]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.RipemdEntry.write,
            [``ISA.RV64.VerifySplitFixture.KeyHash.RipemdEntry.initialize,
            ``ISA.RV64.VerifySplitFixture.KeyHash.ripemdWriteLink,
            ``ISA.RV64.VerifySplitFixture.KeyHash.constructedRipemd_digest]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.RipemdWriting.buffer,
            [``ISA.Core.Ripemd.written, ``ISA.Core.Ripemd.Buffered.after]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.RipemdWriting.finalizing,
            [``ISA.RV64.VerifySplitFixture.KeyHash.RipemdWriting.buffer,
            ``ISA.RV64.VerifySplitFixture.KeyHash.ripemdFinalizeLink]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.RipemdFinalizing.hashed,
            [``ISA.RV64.VerifySplitFixture.KeyHash.RipemdFinalizing.holds,
            ``ISA.RV64.VerifySplitFixture.KeyHash.Writing.destination,
            ``ISA.RV64.VerifySplitFixture.KeyHash.RipemdFinalizing.image,
            ``ISA.RV64.VerifySplitFixture.KeyHash.RipemdFinalizing.stack]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.RipemdFinalizing.holds,
            [``ISA.RV64.VerifySplitFixture.KeyHash.RipemdFinalizing.digest,
            ``ISA.RV64.VerifySplitFixture.KeyHash.RipemdFinalizing.read]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.RipemdFinalizing.digest,
            [``ISA.Core.Ripemd.Buffered.digest, ``ISA.RV64.VerifySplitFixture.KeyHash.scratchFrame])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.EvalImages.coreRV64Ripemd160Ctor,
          ``ISA.EvalImages.coreRV64Ripemd160Write, ``ISA.EvalImages.coreRV64Ripemd160Finalize,
          ``ISA.Core.Sha.Buffered.digest, ``ISA.Core.Ripemd.finalizeRead,
          ``ISA.Core.Ripemd.Buffered.input, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.RV64.VerifySplitFixture.KeyHash.callRipemd then
      for (caller, parts) in [
          (n, [``ISA.RV64.VerifySplitFixture.KeyHash.callWrite,
            ``ISA.RV64.VerifySplitFixture.KeyHash.Writing.finalizing,
            ``ISA.RV64.VerifySplitFixture.KeyHash.Finalizing.ripemd]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.Writing.finalizing,
            [``ISA.RV64.VerifySplitFixture.KeyHash.Writing.buffer,
            ``ISA.RV64.VerifySplitFixture.KeyHash.finalizeLink]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.Writing.buffer,
            [``ISA.Core.Sha.written, ``ISA.Core.Sha.Buffered.after,
            ``ISA.RV64.VerifySplitFixture.KeyHash.writeRead]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.Finalizing.ripemd,
            [``ISA.RV64.VerifySplitFixture.KeyHash.Finalizing.digest,
            ``ISA.RV64.VerifySplitFixture.KeyHash.Finalizing.frames,
            ``ISA.RV64.VerifySplitFixture.KeyHash.ripemdLink,
            ``ISA.RV64.Eval.Payload.Sequence.Inherited.afterFrame]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.Finalizing.digest,
            [``ISA.Core.Sha.Buffered.digest, ``ISA.RV64.VerifySplitFixture.KeyHash.scratchFrame])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.EvalImages.coreRV64Ripemd160Ctor, ``ISA.Core.Sha.finalizeRead,
          ``ISA.Core.Sha.resume, ``ISA.ShaReply.reads, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.RV64.VerifySplitFixture.KeyHash.callWrite then
      for (caller, parts) in [
          (n, [``ISA.RV64.VerifySplitFixture.KeyHash.callSha,
            ``ISA.RV64.VerifySplitFixture.KeyHash.writeEntry]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.writeEntry,
            [``ISA.RV64.VerifySplitFixture.KeyHash.AtCtor.initialize,
            ``ISA.RV64.VerifySplitFixture.KeyHash.writeLink,
            ``ISA.RV64.VerifySplitFixture.KeyHash.constructed_read,
            ``ISA.RV64.Eval.Payload.Sequence.Inherited.afterFrame,
            ``ISA.Core.StackItems.Contents.head, ``ISA.Core.StackItems.Owned.fresh]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.AtCtor.initialize,
            [``ISA.RV64.VerifySplitFixture.KeyHash.shaPrologue,
            ``ISA.RV64.VerifySplitFixture.KeyHash.shaStores,
            ``ISA.RV64.VerifySplitFixture.KeyHash.entered_guard,
            ``ISA.RV64.VerifySplitFixture.KeyHash.shaReturn,
            ``ISA.RV64.VerifySplitFixture.KeyHash.constructed_initial]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.constructed_initial,
            [``ISA.RV64.VerifySplitFixture.KeyHash.shaWords_read, ``readLE_store64])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.EvalImages.coreRV64Sha256Ctor, ``ISA.EvalImages.coreRV64Sha256Write,
          ``ISA.Core.Sha.Initial, ``BtcLean.Sha256.initialHash, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.RV64.VerifySplitFixture.KeyHash.callSha then
      for (caller, parts) in [
          (n, [``ISA.RV64.VerifySplitFixture.KeyHash.beginSha,
            ``ISA.RV64.VerifySplitFixture.KeyHash.BufferAt.helpers,
            ``ISA.RV64.VerifySplitFixture.KeyHash.Published.constructorEntry,
            ``ISA.RV64.VerifySplitFixture.KeyHash.BufferAt.canary,
            ``ISA.RV64.Eval.Payload.Sequence.Inherited.afterFrame,
            ``ISA.Core.StackItems.Contents.head, ``ISA.Core.ScriptRange.after]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.Published.constructorEntry,
            [``ISA.RV64.Eval.Hash.constructorCall, ``ISA.RV64.Eval.Hash.clearWords_read,
            ``ISA.RV64.Eval.Hash.clearWords_frame, ``ISA.RV64.VerifySplitFixture.KeyHash.HashText.after]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.BufferAt.helpers,
            [``ISA.RV64.VerifySequenceFixture.text, ``ISA.RV64.Eval.Hash.retained]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.BufferAt.canary,
            [``ISA.RV64.Eval.Hash.retained, ``ISA.RV64.Eval.ExitFrame.check])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.EvalImages.coreRV64Sha256Ctor, ``ISA.EvalImages.coreRV64Sha256Write,
          ``ISA.EvalImages.coreRV64Sha256Finalize, ``ISA.EvalImages.coreRV64Ripemd160Ctor,
          ``ISA.EvalImages.coreRV64Ripemd160Write, ``ISA.EvalImages.coreRV64Ripemd160Finalize,
          ``ISA.RV64.VerifySequenceFixture.ordered, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.RV64.VerifySplitFixture.KeyHash.beginSha then
      for (caller, parts) in [
          (n, [``ISA.RV64.VerifySplitFixture.KeyHash.acquire,
            ``ISA.RV64.VerifySplitFixture.KeyHash.BufferAt.tail,
            ``ISA.RV64.VerifySplitFixture.KeyHash.BufferAt.publish,
            ``ISA.RV64.Eval.Hash.storage, ``ISA.RV64.Eval.Hash.retained,
            ``ISA.Core.StackItems.Contents.head, ``ISA.Core.ScriptRange.after]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.enterHash,
            [``ISA.RV64.VerifySplitFixture.KeyHash.afterCopy,
            ``ISA.RV64.VerifySplitFixture.KeyHash.afterTrace]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.BufferAt.tail,
            [``ISA.RV64.Eval.Hash.tailCall, ``ISA.RV64.Memset.arrives,
            ``ISA.RV64.VerifySplitFixture.KeyHash.afterTrace, ``ISA.RV64.VerifySequencePool.fillTail]),
          (``ISA.RV64.VerifySplitFixture.KeyHash.BufferAt.publish,
            [``ISA.RV64.Eval.Hash.publish, ``ISA.RV64.Eval.Hash.savedOp,
            ``ISA.RV64.Eval.Hash.header, ``ISA.RV64.Eval.Hash.zero]),
          (``ISA.RV64.Eval.Hash.storage,
            [``ISA.RV64.Eval.Hash.retained, ``ISA.Core.StackItems.Owned.protectedReads]),
          (``ISA.RV64.Eval.Hash.retained,
            [``ISA.RV64.Eval.Hash.outside, ``ISA.Core.Heap.Fresh.apart])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.RV64.Eval.Dup.dispatchHash, ``ISA.RV64.VerifySequencePool.hashReply,
          ``ISA.SpendImages.coreRV64MemsetPLT, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.RV64.VerifySplitFixture.KeyHash.acquire then
      for (caller, parts) in [
          (n, [``ISA.RV64.VerifySplitFixture.KeyHash.enterHash,
            ``ISA.RV64.Eval.Hash.request, ``ISA.RV64.VerifySequencePool.pairLayout,
            ``ISA.RV64.VerifySequencePool.hashFresh, ``ISA.RV64.VerifySequencePool.hashReply,
            ``ISA.RV64.StackCopy.clearHeader_frame]),
          (``ISA.RV64.VerifySequencePool.hashFresh, [``ISA.RV64.VerifySequencePool.largerAddress,
            ``ISA.RV64.VerifySequencePool.dataAddress, ``ISA.Core.SequencePool.reader_fresh])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.RV64.Eval.dispatchOpcode, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.RV64.VerifySplitFixture.KeyHash.enterHash then
      for (caller, parts) in [
          (n, [``ISA.RV64.VerifySplitFixture.KeyHash.duplicate,
            ``ISA.RV64.VerifySplitFixture.dispatch, ``ISA.RV64.Verify.DupTable.after,
            ``ISA.RV64.Eval.Dup.enterHashKeeping, ``ISA.Core.StackItems.Contents.head]),
          (``ISA.RV64.Eval.Dup.enterHash, [``ISA.RV64.Eval.Dup.enterHashKeeping]),
          (``ISA.RV64.Eval.Dup.enterHashKeeping, [``ISA.RV64.Eval.Dup.readHash,
            ``ISA.RV64.Eval.Dup.tableAfterRead, ``ISA.RV64.Eval.Dup.dispatchHash,
            ``ISA.RV64.Eval.Dup.hashStorage]),
          (``ISA.RV64.Eval.Dup.dispatchHash,
            [``ISA.RV64.Eval.dispatchOpcode, ``ISA.RV64.Eval.ExitFrame.charge]),
          (``ISA.RV64.Eval.Dup.hashStorage, [``ISA.Core.StackItems.Contents.after,
            ``ISA.Core.StackItems.Owned.protectedReads, ``ISA.Core.ScriptRange.drop])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.RV64.Eval.readTokenFrame, ``ISA.RV64.Eval.Dup.Prefix.step,
          ``ISA.RV64.Eval.charge, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.RV64.VerifySplitFixture.KeyHash.duplicate then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.RV64.VerifySplitFixture.KeyHash.reach,
          ``ISA.RV64.VerifySequencePool.pairLayout, ``ISA.RV64.VerifySequencePool.pairServices,
          ``ISA.RV64.VerifySplitFixture.lockingContext, ``ISA.RV64.Eval.Dup.Prefix.step,
          ``ISA.Core.StackItems.Owned.span, ``ISA.Core.StackItems.Contents.head] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``ISA.RV64.Verify.setupLockingScript, ``ISA.RV64.VerifySequencePool.growAt,
          ``ISA.RV64.VerifySequencePool.dupReleases, ``ISA.RV64.Eval.Dup.Call.loop,
          ``ISA.RV64.Eval.continueLoop] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.RV64.VerifySplitFixture.KeyHash.reach then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.RV64.VerifySplitFixture.reachDupPrefix, ``ISA.Spend.PushSequence.pairLength,
          ``ISA.Spend.keyHashEncoding, ``ISA.Spend.keyHashLength, ``ISA.Core.StackItems.Contents.head,
          ``ISA.Core.StackItems.Contents.tail] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``ISA.Core.SplitScript.scriptsInPage, ``ISA.Core.SequenceScript.readSize,
          ``ISA.Core.SequenceScript.script, ``ISA.RV64.Eval.Dup.enterPrefix,
          ``ISA.RV64.Eval.dispatchOpcode, ``ISA.RV64.Eval.charge, ``ISA.Core.ScriptRange.drop] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.RV64.VerifySplitFixture.reachDupPrefix then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.RV64.Verify.reachUnlockSequence, ``ISA.RV64.Verify.MainStack.enterDup,
          ``ISA.RV64.VerifySplitFixture.loaded, ``ISA.RV64.VerifySplitFixture.dispatch,
          ``ISA.RV64.VerifySplitFixture.sigRangeInPage, ``ISA.RV64.VerifySplitFixture.unlockingInPage,
          ``ISA.RV64.VerifySplitFixture.locking, ``ISA.RV64.VerifySequencePool.fills,
          ``ISA.RV64.VerifySequencePool.runtime] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
    if n == ``ISA.RV64.Verify.MainStack.enterDup then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.RV64.Verify.MainStack.inherited, ``ISA.RV64.Verify.DupTable.after,
          ``ISA.RV64.Verify.Legacy.restore, ``ISA.RV64.Verify.Locking.protectedReads,
          ``ISA.RV64.Verify.Zero.protectedReads, ``ISA.RV64.Eval.Dup.enterPrefix,
          ``ISA.RV64.Eval.Dup.Prefix.suffix, ``ISA.RV64.Eval.Payload.Sequence.Inherited.afterRead] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``ISA.RV64.Eval.firstTokenWithMask, ``ISA.RV64.Eval.handlerAtWithState,
          ``ISA.RV64.Eval.dispatchOpcode, ``ISA.RV64.Eval.charge, ``ISA.Core.ScriptRange.drop] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.RV64.Verify.reachUnlockSequence then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.RV64.Verify.reachSigWithWitness, ``ISA.RV64.Verify.setupSequenceAt,
          ``ISA.RV64.Eval.Payload.returns_sequence, ``ISA.RV64.Verify.sequenceStackAt,
          ``ISA.RV64.Verify.unlockFrame, ``ISA.RV64.Verify.passStack,
          ``ISA.RV64.Verify.MainStack.written, ``ISA.Spend.eval_pushSequence] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``ISA.RV64.Verify.Zero.inputsAt, ``ISA.RV64.Verify.Locking.programAt,
          ``ISA.RV64.Verify.PairLibrary.afterAt, ``ISA.RV64.Verify.PairTables.afterAt,
          ``ISA.RV64.Verify.frameAfterCall, ``ISA.Core.StackItems.Contents.after,
          ``ISA.RV64.Eval.Payload.Sequence.Position.insert] do
        unless used.contains part do throwError "{n} omits {part}"
      for part in [``ISA.RV64.Verify.reachSplitPush, ``ISA.RV64.Verify.reachPk] do
        if used.contains part then throwError "{n} unexpectedly uses {part}"
    if n == ``ISA.RV64.Verify.reachSplitPush then
      for part in [``ISA.RV64.Verify.Zero.inputsAt, ``ISA.RV64.Verify.PushLibrary.afterAt,
          ``ISA.RV64.Verify.Pushed.unlock, ``ISA.RV64.Verify.unlock_payload,
          ``ISA.RV64.Verify.passPayload, ``ISA.RV64.Verify.reachSigWithWitness,
          ``ISA.RV64.Verify.passStack, ``ISA.RV64.Verify.Locking.programAt,
          ``ISA.RV64.Verify.Context.protectedReads, ``ISA.RV64.Eval.Payload.returns_single] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.RV64.VerifySequenceExample.readbacks then
      for part in [``ISA.RV64.VerifySequenceExample.agrees,
          ``ISA.RV64.VerifySequenceExample.accepted, ``ISA.RV64.VerifySequenceExample.entry,
          ``ISA.RV64.VerifySequenceExample.sequenceRuntime,
          ``ISA.RV64.VerifySequenceExample.stackReleases, ``ISA.RV64.VerifySequenceExample.one,
          ``ISA.RV64.VerifySequenceExample.two, ``ISA.RV64.VerifySequenceExample.runtime,
          ``ISA.RV64.VerifyPairExample.initial, ``ISA.RV64.VerifyPairExample.larger,
          ``ISA.RV64.VerifyPairExample.tagFrame, ``ISA.RV64.Verify.returns_sequence,
          ``ISA.RV64.Eval.Payload.returns_sequence, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
      for part in [``ISA.RV64.Verify.returns_pair, ``ISA.RV64.VerifyPairExample.entry,
          ``ISA.RV64.Eval.Payload.returns_pair, ``ISA.RV64.VerifyPairExample.accepted] do
        if used.contains part then throwError "{n} unexpectedly uses {part}"
    if n == ``ISA.RV64.VerifyPairExample.readbacks then
      for part in [``ISA.RV64.VerifyPairExample.entry, ``ISA.RV64.VerifyPairExample.agrees,
          ``ISA.RV64.VerifyPairExample.accepted, ``ISA.RV64.VerifyPairExample.decoded,
          ``ISA.RV64.VerifyPairExample.headerAddress,
          ``ISA.RV64.VerifyPairExample.readerAddress, ``ISA.RV64.VerifyPairExample.tagFrame,
          ``ISA.RV64.VerifyPairExample.releases, ``ISA.RV64.Verify.returns_pair,
          ``ISA.RV64.Eval.Payload.returns_pair, ``ISA.RV64.Verify.PairPushed.test,
          ``ISA.RV64.checked_of_decodeAt, ``ISA.RV64.VerifyPairExample.tagPrivate,
          ``ISA.RV64.VerifyPairExample.fills, ``ISA.RV64.VerifyPairExample.initial,
          ``ISA.RV64.VerifyPairExample.larger, ``ISA.RV64.VerifyPairExample.growthRelease,
          ``ISA.RV64.VerifyPairExample.interpreter, ``ISA.RV64.VerifyPairExample.resources,
          ``ISA.RV64.VerifyPairExample.addresses, ``ISA.RV64.Verify.finishTwo,
          ``ISA.RV64.returnsC_block] do
        unless used.contains part do throwError "{n} does not include {part}"
      for part in [``ISA.RV64.VerifyWitness.positiveRun, ``ISA.RV64.Verify.returns_payload,
          ``ISA.RV64.Verify.singleItem, ``ISA.RV64.Eval.Payload.returns_single] do
        if used.contains part then throwError "{n} unexpectedly uses {part}"
    if n == ``ISA.RV64.VerifyWitness.positiveRun then
      for part in [``ISA.RV64.VerifyWitness.agrees, ``ISA.Spend.PositiveExample.accepted] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.VerifyWitness.readbacks then
      for part in [``ISA.RV64.VerifyWitness.positiveRun, ``ISA.RV64.VerifyWitness.pointers,
          ``ISA.RV64.VerifyWitness.sentinel] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Verify.returns_positive then
      for part in [``ISA.RV64.Verify.reachPk, ``ISA.RV64.Verify.Locking.program,
          ``ISA.RV64.Verify.Numeric.positive, ``ISA.RV64.Verify.Suffix.continuation,
          ``ISA.RV64.Verify.fromPositivePk, ``ISA.RV64.Verify.positiveRead,
          ``ISA.RV64.Verify.retire, ``ISA.Spend.scriptCheck_positive,
          ``ISA.RV64.returnsC_block, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Verify.fromPositivePk then
      for part in [``ISA.RV64.Verify.runPositive, ``ISA.RV64.Eval.Numeric.returns_positive,
          ``ISA.RV64.Verify.positiveFrame, ``ISA.RV64.Verify.positiveElement,
          ``ISA.RV64.Verify.TemplateEnv.positive, ``ISA.RV64.Verify.Continuation.finish,
          ``ISA.RV64.Verify.finishShort, ``ISA.RV64.Verify.finishOne,
          ``ISA.Spend.scriptCheck_positive, ``ISA.RV64.returnsC_block,
          ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Verify.finishShort then
      for part in [``ISA.RV64.Verify.routeShort, ``ISA.RV64.Verify.clearProgram,
          ``ISA.RV64.Verify.chooseShort, ``ISA.RV64.Verify.returnDecision,
          ``ISA.RV64.Verify.finishOne, ``ISA.RV64.Verify.retire,
          ``ISA.RV64.returnsC_block, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Verify.chooseShort then
      for part in [``ISA.RV64.Verify.callP2SH, ``ISA.RV64.Verify.callWitness,
          ``ISA.RV64.Verify.selectP2SH, ``ISA.RV64.Verify.missedWitness,
          ``ISA.RV64.Verify.noWitness, ``ISA.RV64.Verify.plain, ``ISA.RV64.Verify.afterP2SH,
          ``ISA.RV64.Verify.inspectWitness, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Verify.callP2SH || n == ``ISA.RV64.Verify.callWitness then
      let parts := if n == ``ISA.RV64.Verify.callP2SH then
        [``ISA.RV64.Verify.invokeP2SH, ``ISA.RV64.Verify.shortP2SH,
          ``ISA.RV64.Verify.Nonmatching.p2sh, ``ISA.RV64.Verify.P2SH.returns_matches]
      else [``ISA.RV64.Verify.invokeWitness, ``ISA.RV64.Verify.shortWitness,
        ``ISA.RV64.Verify.Nonmatching.witness, ``ISA.RV64.Verify.Witness.returns_none]
      for part in ``ISA.RV64.returnsC_block :: parts do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Verify.returnDecision then
      for part in [``ISA.RV64.Verify.publish, ``ISA.RV64.Verify.finishOne,
          ``ISA.RV64.Verify.OneItem.reported, ``ISA.RV64.Verify.Cleanup.reported,
          ``ISA.RV64.returnsC_block, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Verify.publishSaved then
      for part in [``ISA.RV64.Verify.acceptWithCopy, ``ISA.RV64.Verify.unexpectedWithCopy,
          ``ISA.RV64.Verify.noProgramWithCopy, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Verify.returnBoth then
      for part in [``ISA.RV64.Verify.publishSaved, ``ISA.RV64.Verify.releaseSaved,
          ``ISA.RV64.Verify.finishAtMain, ``ISA.RV64.Verify.OneItem.afterSaved,
          ``ISA.RV64.Verify.retire, ``ISA.RV64.returnsC_block, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Verify.returns_savedEmpty then
      for part in [``ISA.RV64.Verify.saveNumber, ``ISA.RV64.Verify.passSavedNumber,
          ``ISA.RV64.Verify.evaluateSavedEmpty, ``ISA.RV64.Verify.evaluateKeeping,
          ``ISA.RV64.Eval.returns_empty, ``ISA.RV64.Verify.Suffix.testsOfSize,
          ``ISA.RV64.Verify.testSavedTemplates, ``ISA.RV64.Verify.routeShort,
          ``ISA.RV64.Verify.positiveItem, ``ISA.RV64.Verify.returnBoth,
          ``ISA.RV64.Verify.dropSavedPayload, ``ISA.RV64.Verify.dropSavedHeader,
          ``ISA.RV64.Verify.dropPayload, ``ISA.RV64.Verify.dropHeader, ``ISA.RV64.Verify.retire,
          ``ISA.Spend.scriptCheck_savedEmpty, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.VerifySavedWitness.savedRun then
      for part in [``ISA.RV64.VerifySavedWitness.agrees, ``ISA.RV64.VerifySavedWitness.numeric,
          ``ISA.RV64.VerifySavedWitness.legacy, ``ISA.RV64.VerifySavedWitness.suffix,
          ``ISA.RV64.VerifySavedWitness.allocations, ``ISA.RV64.VerifySavedWitness.pointers,
          ``ISA.RV64.VerifySavedWitness.savedPtr, ``ISA.RV64.VerifySavedWitness.copiedPtr,
          ``ISA.RV64.VerifySavedWitness.fills, ``ISA.RV64.VerifySavedWitness.copy,
          ``ISA.RV64.VerifySavedWitness.byte, ``ISA.RV64.VerifySavedWitness.deletes,
          ``ISA.RV64.Verify.returns_savedEmpty, ``ISA.Spend.SavedExample.accepted,
          ``ISA.Spend.SavedExample.ordered, ``ISA.Spend.SavedExample.selected,
          ``ISA.Spend.SavedExample.spent, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Verify.returns_savedNops then
      for part in [``ISA.RV64.Verify.decideSavedNumber, ``ISA.RV64.Verify.testSavedNumber,
          ``ISA.RV64.Verify.returnSavedNumber, ``ISA.RV64.Verify.returnBoth,
          ``ISA.RV64.Verify.dropSavedPayload, ``ISA.RV64.Verify.dropSavedHeader,
          ``ISA.RV64.Verify.dropPayload, ``ISA.RV64.Verify.dropHeader, ``ISA.RV64.Verify.retire,
          ``ISA.Spend.scriptCheck_savedNops, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Verify.releaseSaved then
      for part in [``ISA.RV64.Verify.dropSavedPayload, ``ISA.RV64.Verify.dropSavedHeader,
          ``ISA.RV64.Verify.Cleanup.request, ``ISA.RV64.Verify.Cursors.resumed,
          ``ISA.RV64.Verify.Leaving.resumed, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Verify.publish then
      for part in [``ISA.RV64.Verify.accept, ``ISA.RV64.Verify.unexpected,
          ``ISA.RV64.Verify.noProgram, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Verify.afterP2SH then
      unless used.contains ``ISA.RV64.Verify.inspectWitness do
        throwError "{n} does not include the witness vector test"
    if n == ``ISA.RV64.Verify.MainStack.test then
      for part in [``ISA.RV64.Verify.MainStack.last, ``ISA.RV64.Verify.topItem,
          ``ISA.Core.StackItems.Owned.fresh] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Verify.MainStack.choice then
      for part in [``ISA.RV64.Verify.MainStack.lastPush, ``ISA.RV64.Verify.MainStack.test,
          ``ISA.RV64.Verify.topItem, ``ISA.Spend.pushTruth] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Verify.returns_sequenceOverLimit then
      for part in [``ISA.RV64.Verify.reachPk, ``ISA.RV64.Verify.setupSequence,
          ``ISA.RV64.Verify.finishExcess, ``ISA.RV64.Verify.MainStack.failed,
          ``ISA.RV64.Verify.failedItem, ``ISA.RV64.Verify.finishStack,
          ``ISA.RV64.Eval.Payload.returns_excess, ``ISA.Spend.scriptCheck_pushSequenceOverLimit,
          ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
      for part in [``ISA.RV64.Verify.returns_sequence, ``ISA.RV64.Verify.MainStack.test] do
        if used.contains part then throwError "{n} unexpectedly uses {part}"
    if n == ``ISA.RV64.Verify.returns_sequence then
      for part in [``ISA.RV64.Verify.reachPk, ``ISA.RV64.Verify.Locking.pair,
          ``ISA.RV64.Verify.setupSequence, ``ISA.RV64.Verify.finishSequence,
          ``ISA.RV64.Eval.Payload.returns_sequence, ``ISA.RV64.Eval.Payload.Sequence.Run.mapped,
          ``ISA.RV64.Verify.MainStack.test, ``ISA.RV64.Verify.finishStack,
          ``ISA.Spend.scriptCheck_pushSequence, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
      for part in [``ISA.RV64.Verify.returns_pair, ``ISA.RV64.Verify.finishTwo,
          ``ISA.RV64.Verify.finishOne, ``ISA.RV64.Eval.Payload.returns_pair] do
        if used.contains part then throwError "{n} unexpectedly uses {part}"
    if n == ``ISA.RV64.Verify.finishSequence then
      for part in [``ISA.RV64.Verify.sequenceStack, ``ISA.RV64.Verify.MainStack.choice,
          ``ISA.RV64.Verify.MainStack.finish, ``ISA.RV64.Verify.finishStack,
          ``ISA.RV64.Verify.truthPrefix] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Verify.MainStack.finish then
      for part in [``ISA.RV64.Verify.Continuation.afterPush,
          ``ISA.RV64.Verify.returnFalseStack, ``ISA.RV64.Verify.finishStackShort,
          ``ISA.RV64.Verify.MainStack.routed, ``ISA.RV64.Verify.MainStack.reported,
          ``ISA.RV64.Verify.routeShort, ``ISA.RV64.Verify.returnStackDecision,
          ``ISA.RV64.Verify.returnReportedStack, ``ISA.RV64.Verify.externalAfterPush,
          ``ISA.RV64.Verify.finishStack] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Verify.finishStack then
      for part in [``ISA.RV64.Verify.Pending.first, ``ISA.RV64.Verify.Pending.finish,
          ``ISA.RV64.Verify.Pending.advance, ``ISA.RV64.Verify.Pending.access,
          ``ISA.RV64.Verify.Pending.release, ``ISA.RV64.Verify.Pending.after,
          ``ISA.RV64.Verify.ArrayBounds.after, ``ISA.RV64.Verify.releaseSelected,
          ``ISA.RV64.Verify.returnArray, ``ISA.RV64.Verify.destroyFirst,
          ``ISA.RV64.Verify.destroyNext, ``ISA.RV64.Verify.dropPayloadAt,
          ``ISA.RV64.Verify.dropArray, ``ISA.RV64.Verify.skipCopy, ``ISA.RV64.Verify.retire,
          ``ISA.Core.StackItems.Owned.extended, ``ISA.Core.StackItems.Contents.head,
          ``ISA.Core.StackItems.Contents.tail, ``ISA.Core.StackItems.Contents.kept,
          ``ISA.RV64.returnsC_block, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
      for part in [``ISA.RV64.Verify.finishOne, ``ISA.RV64.Verify.finishTwo] do
        if used.contains part then throwError "{n} unexpectedly uses {part}"
    if n == ``ISA.RV64.Verify.finishTwo then
      for part in [``ISA.RV64.Verify.TwoItems.start, ``ISA.RV64.Verify.TwoItems.next,
          ``ISA.RV64.Verify.TwoItems.regions, ``ISA.RV64.Verify.destroyFirst,
          ``ISA.RV64.Verify.destroyNext, ``ISA.RV64.Verify.skipCopy,
          ``ISA.RV64.Verify.dropPayloadAt, ``ISA.RV64.Verify.dropArray,
          ``ISA.RV64.Verify.releaseSelected, ``ISA.RV64.Verify.returnArray,
          ``ISA.RV64.Verify.retire, ``ISA.RV64.GetOp.Resumes, ``ISA.RV64.returnsC_block,
          ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Verify.returnFalsePair then
      for part in [``ISA.RV64.Verify.rejectItem, ``ISA.RV64.Verify.TwoItems.reported,
          ``ISA.RV64.Verify.finishTwo, ``ISA.RV64.Verify.returnReportedPair] do
        unless used.contains part do throwError "{n} does not include {part}"
      if used.contains ``ISA.RV64.Verify.routeShort then
        throwError "{n} reaches the witness test on a false top"
    if n == ``ISA.RV64.Verify.finishPairShort then
      for part in [``ISA.RV64.Verify.routeShort, ``ISA.RV64.Verify.TwoItems.routed,
          ``ISA.RV64.Verify.TwoItems.reported, ``ISA.RV64.Verify.returnPairDecision,
          ``ISA.RV64.Verify.publish, ``ISA.RV64.Verify.returnReportedPair,
          ``ISA.RV64.Verify.finishTwo] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Verify.finishOne then
      for part in [``ISA.RV64.Verify.skipCopy, ``ISA.RV64.Verify.destroyFirst,
          ``ISA.RV64.Verify.dropPayloadAt, ``ISA.RV64.Verify.dropArray] do
        unless used.contains part do throwError "{n} does not include {part}"
      for part in [``ISA.RV64.Verify.destroyOne, ``ISA.RV64.Verify.dropPayload,
          ``ISA.RV64.Verify.dropHeader, ``ISA.RV64.Verify.retire,
          ``ISA.RV64.returnsC_block, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Verify.runPositive then
      for part in [``ISA.RV64.Eval.Numeric.returns_positive, ``ISA.RV64.Verify.testPositive,
          ``ISA.RV64.Verify.topItem, ``ISA.RV64.Verify.scanItem,
          ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Verify.singleItem then
      for part in [``ISA.RV64.Verify.topItem, ``ISA.RV64.Verify.scanItem,
          ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Eval.Payload.read then
      for part in [``ISA.RV64.Eval.callReader, ``ISA.RV64.Eval.vectorAccess,
          ``ISA.RV64.Eval.Payload.Inputs.links, ``ISA.RV64.GetOp.checked_vector,
          ``ISA.RV64.GetOp.checkedGrowth, ``ISA.RV64.GetOp.checkedCopyGrowth,
          ``ISA.RV64.returnsC_block, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Eval.Payload.first then
      for part in [``ISA.RV64.Eval.firstReader, ``ISA.RV64.Eval.Payload.read,
          ``ISA.RV64.Eval.Payload.Kept.refs, ``ISA.RV64.Eval.Payload.Kept.slot,
          ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Eval.Payload.ready then
      for part in [``ISA.RV64.Eval.Payload.first, ``ISA.RV64.Eval.Payload.stackEmpty,
          ``ISA.RV64.Eval.Payload.length, ``ISA.RV64.Eval.afterRead, ``ISA.RV64.Eval.callCopy,
          ``ISA.RV64.Eval.Payload.setup, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Eval.Payload.returns_oversize then
      for part in [``ISA.RV64.Eval.Payload.first, ``ISA.RV64.GetOp.checked_vector,
          ``ISA.RV64.Eval.Payload.discard, ``ISA.RV64.Eval.Payload.rejectSize,
          ``ISA.RV64.Eval.Payload.lengthOfFits, ``ISA.RV64.Eval.tooLarge,
          ``ISA.RV64.Eval.recordOversize, ``ISA.RV64.Eval.Payload.freeOnError,
          ``ISA.RV64.Eval.Payload.returns_released, ``ISA.RV64.Eval.retireAfter,
          ``ISA.RV64.returnsC_block, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Eval.Payload.secondGrowth then
      for part in [``ISA.RV64.Eval.Payload.appendPrior, ``ISA.RV64.Eval.Payload.appendStorage,
          ``ISA.RV64.Eval.Payload.ReachedAppend.mapped,
          ``ISA.RV64.Eval.Payload.CopiedReads.mapped, ``ISA.RV64.Eval.Payload.appendInputs,
          ``ISA.RV64.Eval.Payload.AppendLibrary.after, ``ISA.RV64.Eval.Payload.ViaAppend.mapped,
          ``ISA.RV64.Eval.Payload.append, ``ISA.RV64.Eval.Payload.pair,
          ``ISA.RV64.Eval.Payload.afterAppend, ``ISA.RV64.Eval.Payload.secondCopy,
          ``ISA.RV64.Eval.Payload.ReadBack.dispatch, ``ISA.RV64.Eval.Payload.second,
          ``ISA.RV64.Eval.Payload.Following.grow, ``ISA.RV64.Eval.Payload.Following.readFits,
          ``ISA.RV64.Eval.Payload.secondReader, ``ISA.RV64.Eval.Payload.insert,
          ``ISA.RV64.Eval.Payload.following, ``ISA.RV64.Eval.Payload.CopiedReads.suffix,
          ``ISA.RV64.Eval.Payload.SecondPath.buffer, ``ISA.RV64.Eval.callCopyFull,
          ``ISA.RV64.StackCopy.returns_growth, ``ISA.RV64.StackCopy.allocateLarger,
          ``ISA.RV64.StackCopy.reserveArray, ``ISA.RV64.StackCopy.requestDataAt,
          ``ISA.RV64.StackCopy.copyLarger, ``ISA.RV64.StackCopy.transferAt,
          ``ISA.RV64.StackCopy.moveLarger, ``ISA.RV64.StackCopy.moveExisting,
          ``ISA.RV64.StackCopy.releaseSpans, ``ISA.RV64.StackCopy.returns_rearranged,
          ``ISA.RV64.StackCopy.returns_moved, ``ISA.RV64.StackCopy.releaseOld,
          ``ISA.RV64.StackCopy.installMoved, ``ISA.RV64.checked_of_decodeAt,
          ``ISA.RV64.returnsC_block, ``ISA.RV64.checked_arrives_block,
          ``ISA.RV64.StackCopy.returns_payload, ``ISA.RV64.StackCopy.startFull,
          ``ISA.RV64.StackCopy.requestFull, ``ISA.RV64.StackCopy.copyDataAt,
          ``ISA.RV64.Memmove.invoke, ``ISA.RV64.StackCopy.relocate,
          ``ISA.RV64.StackCopy.moveOne, ``ISA.Core.Relocated.advance,
          ``ISA.RV64.StackCopy.cleanup, ``ISA.RV64.Eval.afterRead,
          ``ISA.RV64.GetOp.checked_withRoom, ``ISA.RV64.GetOp.checked_vector,
          ``ISA.RV64.GetOp.checkedGrowth, ``ISA.RV64.GetOp.checkedReleaseOld] do
        unless used.contains part do throwError "{n} does not include {part}"
      for part in [``ISA.RV64.Eval.Payload.returns_single, ``ISA.RV64.Eval.Payload.returns_push,
          ``ISA.RV64.Eval.Payload.returns_released, ``ISA.RV64.Eval.copyDone,
          ``ISA.RV64.Eval.successReady] do
        if used.contains part then throwError "{n} unexpectedly uses {part}"
    if n == ``ISA.RV64.Eval.Payload.secondCopy then
      for part in [``ISA.RV64.Eval.Payload.second, ``ISA.RV64.Eval.Payload.secondReader,
          ``ISA.RV64.Eval.Payload.Following.readFits, ``ISA.RV64.Eval.Payload.Following.grow,
          ``ISA.RV64.Eval.Payload.SecondPath.mapped, ``ISA.RV64.Eval.Payload.SecondPath.buffer,
          ``ISA.RV64.Eval.Payload.ReadBack.dispatch, ``ISA.RV64.Eval.afterRead,
          ``ISA.RV64.Eval.callCopyFull, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Eval.Payload.second then
      for part in [``ISA.RV64.Eval.Payload.secondReader, ``ISA.RV64.Eval.Payload.Following.readFits,
          ``ISA.RV64.Eval.Payload.Following.grow, ``ISA.RV64.Eval.Payload.Following.recover,
          ``ISA.RV64.Eval.Payload.readLarger, ``ISA.RV64.Eval.Payload.Inputs.next,
          ``ISA.RV64.GetOp.checked_withRoom, ``ISA.RV64.GetOp.checked_vector,
          ``ISA.RV64.GetOp.checkedGrowth, ``ISA.RV64.GetOp.checkedReleaseOld,
          ``ISA.RV64.Eval.Payload.stackLive, ``ISA.RV64.Eval.Payload.keptAfterRelease,
          ``ISA.RV64.Eval.Payload.keptStack, ``ISA.RV64.Eval.Payload.reusedStack,
          ``ISA.RV64.returnsC_block, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Eval.Payload.secondFits then
      for part in [``ISA.RV64.Eval.Payload.secondReader, ``ISA.RV64.Eval.Payload.Following.readFits,
          ``ISA.RV64.Eval.Payload.Following.reuse, ``ISA.RV64.Eval.Payload.readAgain,
          ``ISA.RV64.Eval.Payload.bufferSpace, ``ISA.RV64.Eval.vectorAccess,
          ``ISA.RV64.GetOp.checked_withRoom, ``ISA.RV64.Eval.Payload.reusedFields,
          ``ISA.RV64.Eval.Payload.reusedStack, ``ISA.RV64.Eval.Payload.CopiedReads.reused,
          ``ISA.RV64.returnsC_block, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Eval.Payload.secondReader then
      for part in [``ISA.RV64.Eval.Payload.readyWithRefs, ``ISA.RV64.GetOp.checked_vector,
          ``ISA.RV64.Eval.Payload.insert, ``ISA.RV64.StackCopy.returns_payload,
          ``ISA.RV64.Eval.Payload.following, ``ISA.RV64.Eval.copyNext,
          ``ISA.RV64.Eval.copyLimit, ``ISA.RV64.Eval.advance, ``ISA.RV64.Eval.callReader,
          ``ISA.RV64.Eval.Payload.readerIntact, ``ISA.RV64.Eval.Payload.copiedReads,
          ``ISA.RV64.Eval.Payload.CopiedReads.suffix, ``ISA.RV64.Eval.Payload.canaryAfter,
          ``ISA.RV64.returnsC_block, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Eval.Payload.returns_single then
      for part in [``ISA.RV64.Eval.Payload.ready, ``ISA.RV64.GetOp.checked_vector,
          ``ISA.RV64.Eval.Payload.Library.after, ``ISA.RV64.Eval.Payload.insert,
          ``ISA.RV64.StackCopy.returns_payload, ``ISA.RV64.Memmove.invoke,
          ``ISA.RV64.Eval.Payload.freeReader, ``ISA.RV64.Eval.Payload.freeFrame,
          ``ISA.RV64.Eval.Payload.deleteAt,
          ``ISA.RV64.Eval.Payload.resume, ``ISA.RV64.Eval.Payload.returns_push,
          ``ISA.RV64.Eval.Payload.resultAfter, ``ISA.RV64.Eval.Copy.effects,
          ``ISA.RV64.returnsC_block, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Eval.Payload.Spare.request then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.RV64.checkedWindow, ``ISA.RV64.Eval.Payload.Spare.writeWord] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``ISA.RV64.checked_arrives_block, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} missing transitive edge to {part}"
    if n == ``ISA.RV64.Eval.Payload.Spare.transfer then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.RV64.checkedWindow, ``ISA.RV64.Eval.Payload.Spare.writeWord,
          ``ISA.Core.Copy.Prefix.advance] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``ISA.RV64.checked_arrives_block, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} missing transitive edge to {part}"
    if n == ``ISA.RV64.Eval.Payload.Spare.copy then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.RV64.Memmove.invoke] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``ISA.RV64.Memmove.arrives, ``ISA.RV64.checked_arrives_block,
          ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} missing transitive edge to {part}"
    if n == ``ISA.RV64.Eval.Payload.Spare.publish then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.RV64.checkedWindow, ``ISA.RV64.Eval.Payload.Spare.writeWord,
          ``ISA.RV64.Eval.count, ``ISA.RV64.StackMove.inverse,
          ``ISA.Core.Relocated.advanceSlot] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``ISA.RV64.checked_arrives_block, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} missing transitive edge to {part}"
    if n == ``ISA.RV64.Eval.Payload.Spare.Ready.check then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.RV64.checkedWindow] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``ISA.RV64.checked_arrives_block, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} missing transitive edge to {part}"
    if n == ``ISA.RV64.Eval.Payload.Spare.Layout.allocate then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.RV64.Eval.Payload.Spare.request,
          ``ISA.RV64.Eval.Payload.Spare.blank_frame,
          ``ISA.RV64.Eval.Payload.Spare.Layout.unused,
          ``ISA.RV64.Eval.Payload.Spare.Layout.different] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} missing transitive edge to {part}"
    if n == ``ISA.RV64.Eval.Payload.Spare.Layout.move then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.RV64.Eval.Payload.Spare.transfer, ``ISA.RV64.Eval.Payload.Spare.copy,
          ``ISA.RV64.Eval.Payload.Spare.Library.after] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``ISA.RV64.Memmove.invoke, ``ISA.RV64.Memmove.arrives,
          ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} missing transitive edge to {part}"
    if n == ``ISA.RV64.Eval.Payload.Spare.Layout.place then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.RV64.Eval.Payload.Spare.publish,
          ``ISA.RV64.Eval.Payload.Spare.Layout.result] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``ISA.RV64.checked_of_decodeAt, ``ISA.RV64.Eval.count] do
        unless used.contains part do throwError "{n} missing transitive edge to {part}"
    if n == ``ISA.RV64.Eval.Payload.Spare.Layout.dispatch then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.RV64.Eval.afterRead, ``ISA.RV64.Eval.Payload.push] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} missing transitive edge to {part}"
    if n == ``ISA.RV64.Eval.Payload.Full.Layout.dispatch then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.RV64.Eval.afterRead, ``ISA.RV64.Eval.callCopyFull,
          ``ISA.RV64.Eval.Payload.push] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} missing transitive edge to {part}"
    if n == ``ISA.RV64.Eval.Payload.Full.Layout.insert then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.RV64.Eval.Payload.Full.Layout.inputs,
          ``ISA.RV64.StackCopy.returns_growth, ``ISA.RV64.Eval.copyTarget] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``ISA.RV64.checked_of_decodeAt, ``ISA.RV64.StackCopy.returns_rearranged] do
        unless used.contains part do throwError "{n} missing transitive edge to {part}"
    if n == ``ISA.RV64.Eval.Payload.Full.countAfter then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.RV64.checkedWindow, ``ISA.RV64.Eval.count,
          ``ISA.RV64.StackMove.inverse] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``ISA.RV64.checked_arrives_block, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} missing transitive edge to {part}"
    if n == ``ISA.RV64.Eval.Payload.Full.Layout.resume then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.RV64.Eval.Payload.Full.countAfter,
          ``ISA.RV64.Eval.Payload.Full.Calls.mapped,
          ``ISA.RV64.Eval.Payload.Full.Layout.result,
          ``ISA.RV64.Eval.Payload.Full.Layout.inverse] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``ISA.RV64.checkedWindow, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} missing transitive edge to {part}"
    if n == ``ISA.RV64.Eval.Payload.fullPush then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.RV64.Eval.Payload.Full.Layout.dispatch,
          ``ISA.RV64.Eval.Payload.Full.Layout.insert,
          ``ISA.RV64.Eval.Payload.Full.Layout.resume] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``ISA.RV64.Eval.afterRead, ``ISA.RV64.Eval.callCopyFull,
          ``ISA.RV64.StackCopy.returns_growth, ``ISA.RV64.StackCopy.returns_rearranged,
          ``ISA.RV64.Eval.count, ``ISA.RV64.Memmove.invoke, ``ISA.RV64.checkedWindow,
          ``ISA.RV64.checked_arrives_block, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} missing transitive edge to {part}"
    if n == ``ISA.RV64.Eval.Payload.fullLimit then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.RV64.Eval.Payload.Spare.Ready.check,
          ``ISA.RV64.Eval.Payload.Full.Via.mapped] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``ISA.RV64.checkedWindow, ``ISA.RV64.checked_arrives_block,
          ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} missing transitive edge to {part}"
    if n == ``ISA.RV64.Eval.Payload.returns_excess then
      for part in [``ISA.RV64.Eval.Payload.firstExcess, ``ISA.RV64.Eval.Payload.Excess.toError,
          ``ISA.RV64.Eval.Payload.Excess.loop, ``ISA.RV64.Eval.Payload.Excess.insert,
          ``ISA.RV64.Eval.Payload.Excess.checkDepth, ``ISA.RV64.Eval.Payload.Excess.capacity,
          ``ISA.RV64.Eval.Payload.Excess.reportDepth, ``ISA.RV64.Eval.Payload.Excess.finish,
          ``ISA.RV64.Eval.Payload.Excess.AtError.returned,
          ``ISA.RV64.Eval.Payload.returns_released,
          ``ISA.RV64.Eval.Payload.Sequence.Current.read,
          ``ISA.RV64.Eval.Payload.Sequence.Current.insert, ``ISA.RV64.Eval.Payload.fullPush,
          ``ISA.RV64.Eval.Payload.sparePush, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
      for part in [``ISA.RV64.Eval.Payload.returns_sequence, ``ISA.RV64.Eval.Payload.returns_pair,
          ``ISA.RV64.Eval.Payload.Sequence.finish] do
        if used.contains part then throwError "{n} unexpectedly uses {part}"
    if n == ``ISA.RV64.Eval.Payload.returns_sequence then
      for part in [``ISA.RV64.Eval.Payload.Sequence.toSuccess,
          ``ISA.RV64.Eval.Payload.Sequence.firstAdvance, ``ISA.RV64.Eval.Payload.Sequence.loop,
          ``ISA.RV64.Eval.Payload.Sequence.Reached.next,
          ``ISA.RV64.Eval.Payload.Sequence.Current.read,
          ``ISA.RV64.Eval.Payload.Sequence.Current.insert,
          ``ISA.RV64.Eval.Payload.Sequence.Store.free, ``ISA.RV64.Eval.Payload.Sequence.finish,
          ``ISA.RV64.Eval.Payload.Sequence.finishAt,
          ``ISA.RV64.Eval.Payload.Sequence.Position.returned,
          ``ISA.RV64.Eval.Payload.Sequence.Store.atReturn,
          ``ISA.RV64.Eval.Payload.returns_released, ``ISA.RV64.Eval.Payload.fullPush,
          ``ISA.RV64.Eval.Payload.sparePush, ``ISA.Spend.PushSequence.read,
          ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Eval.Payload.Sequence.toSuccess ||
        n == ``ISA.RV64.Eval.Payload.Excess.toError then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.RV64.Eval.Payload.Sequence.Runtime.library,
          ``ISA.RV64.Eval.Payload.insert, ``ISA.RV64.Eval.Payload.Sequence.firstAdvance] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
    if n == ``ISA.RV64.Eval.Payload.Sequence.Current.read then
      for part in [``ISA.RV64.Eval.Payload.Sequence.Setup.readerCall,
          ``ISA.RV64.Eval.Payload.Sequence.readToken, ``ISA.RV64.Eval.Payload.readAgain,
          ``ISA.RV64.Eval.Payload.readLarger, ``ISA.RV64.Eval.Payload.Sequence.Store.afterRead,
          ``ISA.RV64.Eval.Payload.Sequence.Stable.afterRead,
          ``ISA.RV64.Eval.Payload.Sequence.Registers.afterRead,
          ``ISA.RV64.Eval.Payload.SecondPath.mapped] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Eval.Payload.Sequence.linkedResponse then
      for part in [``ISA.RV64.checked_arrives_block, ``ISA.RV64.returnsC_block,
          ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Eval.Payload.Excess.insert then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.RV64.Eval.Payload.Sequence.allowSpills,
          ``ISA.RV64.Eval.Payload.Sequence.SpareNew.request,
          ``ISA.RV64.Eval.Payload.Sequence.SpareNew.fresh,
          ``ISA.RV64.Eval.Payload.Sequence.appendDuring, ``ISA.RV64.Eval.Payload.sparePush,
          ``ISA.RV64.Eval.Payload.Excess.checkDepth] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
    if n == ``ISA.RV64.Eval.Payload.Sequence.returns_splitPush then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.RV64.Eval.Payload.Sequence.Context.firstWithStack, ``ISA.RV64.Eval.Payload.Sequence.Position.insert,
          ``ISA.RV64.Eval.Payload.Sequence.finishAt] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``ISA.RV64.Eval.Payload.Sequence.Context.firstWithStack, ``ISA.RV64.Eval.Payload.Sequence.Inherited.read,
          ``ISA.RV64.Eval.Payload.first, ``ISA.RV64.Eval.Payload.Sequence.Position.insert,
          ``ISA.RV64.Eval.Payload.Sequence.Position.full, ``ISA.RV64.Eval.Payload.fullPush,
          ``ISA.RV64.Eval.Payload.Sequence.advanceAt, ``ISA.RV64.Eval.Payload.Sequence.finishAt,
          ``ISA.RV64.Eval.Payload.returns_released,
          ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.RV64.Eval.Payload.Sequence.Current.insert then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.RV64.Eval.Payload.Sequence.Current.position,
          ``ISA.RV64.Eval.Payload.Sequence.Setup.context,
          ``ISA.RV64.Eval.Payload.Sequence.Position.insert] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
    if n == ``ISA.RV64.Eval.Payload.Sequence.Position.insert then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.RV64.Eval.Payload.Sequence.SpareNew.request,
          ``ISA.RV64.Eval.Payload.Sequence.SpareNew.fresh,
          ``ISA.RV64.Eval.Payload.Sequence.allowSpillsAt,
          ``ISA.RV64.Eval.Payload.Sequence.appendDuring, ``ISA.RV64.Eval.Payload.sparePush] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``ISA.RV64.Eval.Payload.Sequence.Position.full,
          ``ISA.RV64.Eval.Payload.Sequence.Position.spare, ``ISA.RV64.Eval.Payload.fullPush,
          ``ISA.RV64.Eval.Payload.sparePush, ``ISA.RV64.Eval.Payload.spareLimit,
          ``ISA.RV64.Eval.Payload.Full.Result.appendItems,
          ``ISA.RV64.Eval.Payload.Spare.Result.appendItems,
          ``ISA.RV64.Eval.Payload.Sequence.installed, ``ISA.RV64.Eval.Payload.Sequence.advanceAt,
          ``ISA.RV64.Eval.Payload.advancePush,
          ``ISA.RV64.Eval.Payload.Sequence.Stable.insertAt,
          ``ISA.Core.StackItems.Owned.withReader, ``ISA.Core.StackItems.Owned.afterInsert] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Eval.Payload.advancePush then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.RV64.Eval.advance] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``ISA.RV64.checked_arrives_block, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} missing transitive edge to {part}"
    if n == ``ISA.RV64.Eval.Payload.sparePush then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.RV64.Eval.Payload.Spare.Layout.dispatch,
          ``ISA.RV64.Eval.Payload.Spare.Layout.allocate,
          ``ISA.RV64.Eval.Payload.Spare.Layout.move,
          ``ISA.RV64.Eval.Payload.Spare.Layout.place] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``ISA.RV64.Eval.afterRead, ``ISA.RV64.Eval.Payload.Spare.request,
          ``ISA.RV64.Eval.Payload.Spare.transfer, ``ISA.RV64.Eval.Payload.Spare.copy,
          ``ISA.RV64.Eval.Payload.Spare.publish, ``ISA.RV64.Eval.Payload.Spare.Layout.result,
          ``ISA.RV64.Eval.count, ``ISA.RV64.Memmove.invoke, ``ISA.RV64.Memmove.arrives,
          ``ISA.Core.Copy.Prefix.advance, ``ISA.RV64.checkedWindow,
          ``ISA.RV64.checked_arrives_block, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} missing transitive edge to {part}"
    if n == ``ISA.RV64.Eval.Payload.spareLimit then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.RV64.Eval.Payload.Spare.Ready.check,
          ``ISA.RV64.Eval.Payload.Spare.Via.mapped] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``ISA.RV64.checkedWindow, ``ISA.RV64.checked_arrives_block,
          ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} missing transitive edge to {part}"
    if n == ``ISA.RV64.Eval.Payload.returns_pair then
      for part in [``ISA.RV64.Eval.Payload.secondGrowth, ``ISA.RV64.Eval.Payload.append,
          ``ISA.RV64.Eval.Payload.pairStorage, ``ISA.RV64.Eval.Payload.pairFreeFrame,
          ``ISA.RV64.Eval.Payload.pairResultAfter, ``ISA.RV64.Eval.Payload.finishPair,
          ``ISA.RV64.Eval.Payload.returns_boundedPush, ``ISA.RV64.Eval.copyDone,
          ``ISA.RV64.Eval.copyLimit, ``ISA.RV64.Eval.successReady,
          ``ISA.RV64.Eval.Payload.returns_released, ``ISA.RV64.Eval.Payload.release,
          ``ISA.RV64.Eval.retireAfter, ``ISA.RV64.StackCopy.returns_growth,
          ``ISA.RV64.Eval.Payload.Following.grow, ``ISA.RV64.Eval.Payload.Following.readFits,
          ``ISA.Spend.eval_pushSequence, ``ISA.Spend.PushSequence.cons,
          ``ISA.RV64.checked_arrives_block, ``ISA.RV64.returnsC_block,
          ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
      if used.contains ``ISA.RV64.Eval.Payload.returns_single then
        throwError "{n} depends on the single-push return"
    if n == ``ISA.RV64.Eval.Payload.returns_push then
      unless used.contains ``ISA.RV64.Eval.Payload.returns_boundedPush do
        throwError "{n} must use the shared depth check"
      for part in [``ISA.RV64.Eval.copyDone, ``ISA.RV64.Eval.copyLimit,
          ``ISA.RV64.Eval.advance, ``ISA.RV64.Eval.successReady, ``ISA.RV64.Eval.chooseSuccess,
          ``ISA.RV64.Eval.recordSuccess, ``ISA.RV64.Eval.Payload.release,
          ``ISA.RV64.Eval.Payload.returns_released, ``ISA.RV64.Eval.retireAfter,
          ``ISA.RV64.returnsC_block, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Eval.Copy.returns_zero then
      for part in [``ISA.RV64.Eval.firstToken, ``ISA.RV64.Eval.afterRead,
          ``ISA.RV64.Eval.callCopy, ``ISA.RV64.Eval.Copy.ready, ``ISA.RV64.Eval.Copy.insert,
          ``ISA.RV64.StackCopy.returns_first, ``ISA.RV64.Eval.returns_copy,
          ``ISA.RV64.Eval.copyLimit, ``ISA.RV64.Eval.advance, ``ISA.RV64.Eval.returns_success,
          ``ISA.RV64.returnsC_block, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Eval.Numeric.returns_positiveNops then
      for part in [``ISA.RV64.Eval.afterNops, ``ISA.RV64.Eval.Numeric.Positive.nopInputs,
          ``ISA.RV64.Eval.Numeric.finishPositive, ``ISA.RV64.Eval.Numeric.returns_afterRead,
          ``ISA.RV64.Number.returns_small, ``ISA.RV64.StackMove.returns_first,
          ``ISA.RV64.Eval.retireStatus, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Eval.stepSeparator then
      for part in [``ISA.RV64.Eval.charge, ``ISA.RV64.Eval.separator,
          ``ISA.RV64.Eval.recordSeparator, ``ISA.RV64.Eval.separated_fields,
          ``ISA.RV64.Eval.separatorLimit, ``ISA.RV64.Eval.separatorChecked,
          ``ISA.RV64.Eval.separatorNext, ``ISA.RV64.Eval.advance,
          ``ISA.Spend.step_separator, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Eval.dispatchOpcode then
      for part in [``ISA.RV64.Eval.afterRead, ``ISA.RV64.Eval.charge,
          ``ISA.RV64.Eval.disabledBranch, ``ISA.RV64.Eval.separator,
          ``ISA.RV64.Eval.routeEnabled, ``ISA.RV64.Eval.tableTarget,
          ``ISA.RV64.Eval.handlerInside, ``ISA.dispatch_offset, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Eval.returns_afterReport then
      for part in [``ISA.RV64.Eval.retireStatus, ``ISA.RV64.Eval.retire,
          ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.checkedWindow then
      for part in [``ISA.region_mapped, ``ISA.RV64.checked_arrives_block,
          ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Eval.Dup.transfer then
      unless used.contains ``ISA.Core.Copy.Prefix.advance do
        throwError "{n} omits the inline byte copy"
    if n ∈ [``ISA.RV64.Eval.Dup.request, ``ISA.RV64.Eval.Dup.install, ``ISA.RV64.Eval.Dup.transfer,
        ``ISA.RV64.Eval.Dup.inlineEnd, ``ISA.RV64.Eval.Dup.bulkEnd, ``ISA.RV64.Eval.Dup.growCall,
        ``ISA.RV64.Eval.Dup.release, ``ISA.RV64.Eval.Dup.resume] then
      for part in [``ISA.RV64.checkedWindow, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.RV64.Eval.underflow then
      for part in [``ISA.RV64.checkedWindow, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Eval.AtHandler.returns_report then
      for part in [``ISA.RV64.Eval.retireStatus, ``ISA.RV64.Eval.retire,
          ``ISA.RV64.returnsC_block, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Eval.returns_nopProgram then
      for part in [``ISA.RV64.Eval.checkedNopLoop, ``ISA.RV64.Eval.firstReader,
          ``ISA.RV64.Eval.advanceNopCursor, ``ISA.RV64.Eval.NopProgram.action,
          ``ISA.RV64.Eval.readNopCursor, ``ISA.RV64.Eval.readAt, ``ISA.RV64.Eval.readToken,
          ``ISA.RV64.Eval.repeatNop, ``ISA.RV64.Eval.finishNop,
          ``ISA.RV64.Eval.returns_malformedAt, ``ISA.RV64.Eval.failCount,
          ``ISA.RV64.Eval.returns_countError, ``ISA.RV64.Eval.returns_last,
          ``ISA.RV64.Eval.retireStatus, ``ISA.Spend.stepNop, ``ISA.Spend.stepOverLimit,
          ``ISA.Spend.RunLoop.returns_evalState, ``ISA.Spend.RunLoop.returns_run,
          ``ISA.Spend.RunReturn.prepend, ``ISA.RV64.checked_of_decodeAt,
          ``ISA.RV64.returnsC_block] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Eval.returns_nops then
      for part in [``ISA.RV64.Eval.afterNops, ``ISA.RV64.Eval.nopToLimit,
          ``ISA.RV64.Eval.returns_last, ``ISA.RV64.Eval.returns_success,
          ``ISA.RV64.Eval.retireStatus, ``ISA.RV64.returnsC_block,
          ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Eval.handlerAfterNops then
      for part in [``ISA.RV64.Eval.readerAfterNops, ``ISA.RV64.Eval.readTokenKeeping,
          ``ISA.RV64.Eval.handlerAt, ``ISA.RV64.Eval.dispatchOpcode, ``ISA.RV64.Eval.charge,
          ``ISA.RV64.Eval.tableTarget, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Eval.returns_opcodeFailure then
      for part in [``ISA.RV64.Eval.handlerAfterNops, ``ISA.RV64.Eval.AtHandler.returns_failure,
          ``ISA.RV64.Eval.AtHandler.withRoom, ``ISA.RV64.Eval.returns_countError,
          ``ISA.RV64.Eval.returns_disabledError, ``ISA.RV64.Eval.AtHandler.returns_invalid,
          ``ISA.RV64.Eval.AtHandler.returns_underflow, ``ISA.RV64.Eval.AtHandler.returns_direct,
          ``ISA.RV64.Eval.AtHandler.returns_report, ``ISA.RV64.Eval.retireStatus,
          ``ISA.RV64.returnsC_block, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Eval.returns_direct then
      for part in [``ISA.RV64.Eval.firstHandler, ``ISA.RV64.Eval.opReturn,
          ``ISA.RV64.Eval.checkSigAdd, ``ISA.RV64.checkedWindow, ``ISA.RV64.Eval.retireStatus,
          ``ISA.RV64.returnsC_block, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Eval.returns_underflow then
      for part in [``ISA.RV64.Eval.firstHandler, ``ISA.RV64.Eval.underflow,
          ``ISA.RV64.Eval.Numeric.fieldAfterRead, ``ISA.RV64.Eval.retireStatus,
          ``ISA.RV64.returnsC_block, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Eval.Dup.returns_dup then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.RV64.Eval.Dup.invoke, ``ISA.RV64.Eval.Dup.Call.insert,
          ``ISA.RV64.Eval.Dup.Call.stored, ``ISA.RV64.Eval.Dup.Call.discard,
          ``ISA.RV64.Eval.Dup.Call.finish] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``ISA.RV64.Eval.Dup.release, ``ISA.RV64.Eval.Dup.resume,
          ``ISA.RV64.Eval.Dup.Call.exitReady, ``ISA.RV64.Eval.returns_last,
          ``ISA.RV64.Eval.Payload.Sequence.Store.success, ``ISA.RV64.StackCopy.returns_growth,
          ``ISA.RV64.Eval.Dup.Temporary.reachGrowth, ``ISA.RV64.Eval.Dup.enter] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.RV64.Eval.Dup.invoke then
      for part in [``ISA.RV64.Eval.Dup.enter, ``ISA.RV64.Eval.handlerAtWithCursor,
          ``ISA.RV64.Eval.firstTokenWithMask, ``ISA.RV64.Eval.Dup.Temporary.reachGrowth,
          ``ISA.RV64.Eval.Dup.temporaryAt, ``ISA.RV64.Eval.Payload.Sequence.Inherited.afterRead,
          ``ISA.RV64.Eval.Dup.inheritedAfter, ``ISA.RV64.Eval.Dup.exitAfter] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.RV64.Eval.Dup.Call.insert then
      for part in [``ISA.RV64.Eval.Dup.Call.growth, ``ISA.RV64.Eval.Dup.Call.bulk,
          ``ISA.RV64.Eval.Payload.Sequence.Context.growthAt, ``ISA.RV64.StackCopy.returns_growth,
          ``ISA.RV64.Eval.copyTarget] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.RV64.Eval.Dup.readHash then
      for (caller, parts) in [
          (n, [``ISA.RV64.Eval.readTokenFrame, ``ISA.RV64.Eval.Payload.CopiedReads.field,
            ``ISA.RV64.Eval.Payload.Sequence.Source.after, ``ISA.Core.ScriptRange.drop]),
          (``ISA.RV64.Eval.readTokenKeeping, [``ISA.RV64.Eval.readTokenFrame]),
          (``ISA.RV64.Eval.readTokenFrame, [``ISA.RV64.Eval.readOne]),
          (``ISA.RV64.Eval.Dup.Prefix.step,
            [``ISA.RV64.Eval.Dup.slotRead, ``ISA.RV64.Eval.Copy.slot,
             ``ISA.RV64.Eval.Payload.Full.Calls.mapped]),
          (``ISA.RV64.Eval.Dup.Call.discard, [``ISA.RV64.Eval.Dup.LoopRegs.resume])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
    if n == ``ISA.RV64.Eval.Dup.Prefix.step then
      for (caller, parts) in [
          (n, [``ISA.RV64.Eval.Dup.Prefix.call, ``ISA.RV64.Eval.Dup.Call.insert,
            ``ISA.RV64.Eval.Dup.Call.stored, ``ISA.RV64.Eval.Dup.Call.discard,
            ``ISA.RV64.Eval.Dup.Call.loop]),
          (``ISA.RV64.Eval.Dup.Prefix.call, [``ISA.RV64.Eval.Dup.Prefix.growth]),
          (``ISA.RV64.Eval.Dup.Call.loop, [``ISA.RV64.Eval.Dup.Call.placed,
            ``ISA.RV64.Eval.continueLoop, ``ISA.Core.ScriptRange.live]),
          (``ISA.RV64.Eval.Dup.Call.placed, [``ISA.RV64.Eval.Payload.Sequence.Store.afterReads,
            ``ISA.RV64.Eval.Dup.Call.exitReady, ``ISA.Core.ScriptRange.drop])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.RV64.StackCopy.returns_growth, ``ISA.RV64.Eval.Dup.release,
          ``ISA.RV64.Eval.Dup.resume, ``ISA.RV64.Eval.limit, ``ISA.RV64.Eval.advance,
          ``ISA.RV64.Eval.Dup.temporaryAtLast, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.RV64.Eval.Dup.Prefix.growth then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.RV64.Eval.Dup.temporaryAtLast, ``ISA.RV64.Eval.Dup.Temporary.reachGrowth,
          ``ISA.RV64.Eval.Dup.exitAfter, ``ISA.RV64.Eval.Dup.inheritedAfter,
          ``ISA.RV64.Eval.Dup.slotRead, ``ISA.Core.ScriptRange.drop] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``ISA.RV64.Eval.Dup.request, ``ISA.RV64.Eval.Dup.copy,
          ``ISA.RV64.Eval.Dup.inlineEnd, ``ISA.RV64.Eval.Dup.bulkEnd,
          ``ISA.RV64.Eval.Dup.growCall, ``ISA.RV64.Memmove.invoke,
          ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} omits {part}"
      let single := (env.find? ``ISA.RV64.Eval.Dup.temporaryAt).get!.getUsedConstantsAsSet
      unless single.contains ``ISA.RV64.Eval.Dup.temporaryAtLast do
        throwError "singleton OP_DUP bypasses the last-slot proof"
    if n == ``ISA.RV64.Eval.Dup.Temporary.reachGrowth then
      for part in [``ISA.RV64.Eval.Dup.Temporary.allocate, ``ISA.RV64.Eval.Dup.request,
          ``ISA.RV64.Eval.Dup.install, ``ISA.RV64.Eval.Dup.transfer, ``ISA.RV64.Eval.Dup.copy,
          ``ISA.RV64.Eval.Dup.inlineEnd, ``ISA.RV64.Eval.Dup.bulkEnd, ``ISA.RV64.Memmove.invoke,
          ``ISA.RV64.Eval.Dup.filled, ``ISA.RV64.Eval.Dup.growCall,
          ``ISA.Core.Copy.Prefix.advance, ``ISA.RV64.checkedWindow, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.RV64.Eval.Dup.enter then
      for part in [``ISA.RV64.Eval.firstTokenWithMask, ``ISA.RV64.Eval.handlerAtWithCursor,
          ``ISA.RV64.Eval.dispatchOpcode, ``ISA.RV64.Eval.tableTarget,
          ``ISA.RV64.Eval.charge, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Eval.firstHandler then
      for part in [``ISA.RV64.Eval.firstTokenWithMask, ``ISA.RV64.Eval.beginLoop,
          ``ISA.RV64.Eval.readTokenKeeping, ``ISA.RV64.Eval.readOne,
          ``ISA.RV64.Eval.dispatchOpcode, ``ISA.RV64.Eval.tableTarget,
          ``ISA.RV64.Eval.charge, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Eval.returns_invalid then
      for part in [``ISA.RV64.Eval.firstHandler, ``ISA.RV64.Eval.invalidOffset,
          ``ISA.RV64.Eval.recordInvalid, ``ISA.RV64.Eval.returns_invalidError,
          ``ISA.RV64.Eval.returns_afterReport, ``ISA.RV64.Eval.retireStatus,
          ``ISA.RV64.returnsC_block, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Eval.returns_disabled then
      for part in [``ISA.RV64.Eval.firstTokenWithMask, ``ISA.RV64.Eval.beginLoop,
          ``ISA.RV64.Eval.readTokenKeeping, ``ISA.RV64.Eval.readOne, ``ISA.RV64.Eval.charge,
          ``ISA.RV64.Eval.disabledBranch, ``ISA.RV64.Eval.disabled_iff,
          ``ISA.RV64.Eval.recordDisabled, ``ISA.RV64.Eval.returns_disabledError,
          ``ISA.RV64.Eval.returns_afterReport, ``ISA.RV64.Eval.retireStatus,
          ``ISA.RV64.returnsC_block, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Eval.readerAfterNops then
      for part in [``ISA.RV64.Eval.firstReader, ``ISA.RV64.Eval.readTokenKeeping,
          ``ISA.RV64.Eval.readOne, ``ISA.RV64.Eval.readerAt, ``ISA.RV64.Eval.repeatNopKeeping,
          ``ISA.RV64.Eval.nopNext, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Eval.returns_malformedNops then
      for part in [``ISA.RV64.Eval.readerAfterNops, ``ISA.RV64.Eval.returns_malformedAt,
          ``ISA.RV64.Eval.readFailed, ``ISA.RV64.Eval.ExitFrame.afterReader,
          ``ISA.RV64.Eval.returns_failedRead, ``ISA.RV64.Eval.retireStatus,
          ``ISA.RV64.returnsC_block, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Eval.returns_malformed then
      for part in [``ISA.RV64.Eval.firstReader, ``ISA.RV64.Eval.readFailed,
          ``ISA.RV64.Eval.ExitFrame.afterReader, ``ISA.RV64.Eval.recordFailedRead,
          ``ISA.RV64.Eval.returns_failedRead, ``ISA.RV64.Eval.retireStatus,
          ``ISA.RV64.returnsC_block, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Eval.readFailed then
      for part in [``ISA.RV64.Eval.callReader, ``ISA.RV64.Eval.vectorSpace,
          ``ISA.RV64.Eval.vectorAccess, ``ISA.RV64.GetOp.checked_withRoom,
          ``ISA.Core.Output.Preserved.empty, ``ISA.RV64.returnsC_block,
          ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Eval.returns_overCount then
      for part in [``ISA.RV64.Eval.afterNops, ``ISA.RV64.Eval.charge,
          ``ISA.RV64.Eval.recordCount, ``ISA.RV64.Eval.returns_countError,
          ``ISA.RV64.Eval.retireStatus, ``ISA.RV64.Eval.retire, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Eval.Numeric.returns_positive then
      for part in [``ISA.RV64.Eval.firstToken, ``ISA.RV64.Eval.Numeric.Positive.afterRead,
          ``ISA.RV64.Eval.Numeric.returns_afterRead, ``ISA.RV64.Eval.Numeric.effects,
          ``ISA.RV64.Number.returns_small, ``ISA.RV64.StackMove.returns_first,
          ``ISA.RV64.Eval.returns_last, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Eval.nopNext then
      for part in [``ISA.RV64.Eval.charge, ``ISA.RV64.Eval.routeNop, ``ISA.RV64.Eval.jumpNop,
          ``ISA.RV64.Eval.nopOffset, ``ISA.RV64.Eval.nopToLimit, ``ISA.RV64.Eval.continueLoop,
          ``ISA.RV64.Eval.limit, ``ISA.RV64.Eval.advance, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Eval.afterNops then
      for part in [``ISA.RV64.Eval.firstToken, ``ISA.RV64.Eval.repeatNop, ``ISA.RV64.Eval.nopNext,
          ``ISA.RV64.Eval.readAt, ``ISA.RV64.Eval.readToken, ``ISA.RV64.Eval.readOne,
          ``ISA.RV64.Eval.AfterRead.charge, ``ISA.RV64.Eval.ExitFrame.charge,
          ``ISA.RV64.Eval.waitingAfterNop, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Eval.firstToken then
      for part in [``ISA.RV64.Eval.firstIteration, ``ISA.RV64.Eval.readOne,
          ``ISA.RV64.Eval.ExitFrame.afterReader, ``ISA.RV64.GetOp.returns_one] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Eval.firstIteration then
      for part in [``ISA.RV64.Eval.initialized, ``ISA.RV64.Eval.bounds, ``ISA.RV64.Eval.vectors,
          ``ISA.RV64.Eval.testCursor, ``ISA.RV64.Eval.beginLoop, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Eval.readOne then
      for part in [``ISA.RV64.Eval.callReader, ``ISA.RV64.GetOp.returns_one,
          ``ISA.RV64.returnsC_block, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.GetOp.checked_getScriptOp then
      for part in [``ISA.RV64.GetOp.checkedEnter, ``ISA.RV64.GetOp.bodyWithAccess,
          ``ISA.RV64.GetOp.parseWithAccess, ``ISA.RV64.GetOp.parsePrefixedWithAccess,
          ``ISA.RV64.GetOp.ParseAccess.byte, ``ISA.RV64.GetOp.ParseAccess.store,
          ``ISA.RV64.GetOp.ParseAccess.half, ``ISA.RV64.GetOp.ParseAccess.full,
          ``ISA.RV64.GetOp.parsePayloadWithAccess, ``ISA.RV64.GetOp.publishAtWithAccess,
          ``ISA.RV64.GetOp.rejectAtWithAccess, ``ISA.RV64.GetOp.leaveWithAccess,
          ``ISA.RV64.returnsC_block, ``ISA.RV64.checked_of_decodeAt,
          ``ISA.Core.ReadResult.empty, ``ISA.Core.ReadResult.short, ``ISA.Core.ReadResult.single,
          ``ISA.Core.Payload.complete, ``ISA.Core.Payload.short] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.GetOp.returns_one then
      for part in [``ISA.RV64.GetOp.checkedEnter, ``ISA.RV64.GetOp.bodyOne,
          ``ISA.RV64.GetOp.readOne, ``ISA.RV64.GetOp.leaveWithAccess, ``ISA.RV64.returnsC_block,
          ``ISA.RV64.checked_of_decodeAt, ``ISA.Core.ReadResult.single, ``ISA.Core.Payload.complete] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Eval.Numeric.returns_afterRead then
      for part in [``ISA.RV64.Eval.afterRead, ``ISA.RV64.Eval.Numeric.returns_push,
          ``ISA.RV64.Eval.Numeric.Both.prepend, ``ISA.RV64.Eval.jumpNumber,
          ``ISA.RV64.returnsC_block] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Eval.Numeric.returns_push then
      for part in [``ISA.RV64.Eval.Numeric.push, ``ISA.RV64.Eval.Numeric.transfer,
          ``ISA.RV64.Eval.Numeric.handler_eq, ``ISA.RV64.Eval.Numeric.factor,
          ``ISA.RV64.Eval.returns_last, ``ISA.RV64.Eval.Numeric.clearNumber,
          ``ISA.RV64.returnsC_block, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Eval.returns_last then
      for part in [``ISA.RV64.Eval.exhausted, ``ISA.RV64.Eval.returns_success,
          ``ISA.RV64.Eval.chooseSuccess, ``ISA.RV64.Eval.recordSuccess,
          ``ISA.RV64.Eval.retire, ``ISA.RV64.returnsC_block, ``ISA.RV64.checked_of_decodeAt,
          ``ISA.RV64.Eval.limitCode_eq, ``ISA.RV64.Eval.successCode_eq] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Eval.exhausted then
      for part in [``ISA.RV64.Eval.limit, ``ISA.RV64.Eval.count, ``ISA.RV64.StackMove.inverse,
          ``ISA.RV64.Eval.advance] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Eval.Numeric.push then
      for part in [``ISA.RV64.Eval.Numeric.serialize, ``ISA.RV64.Eval.Numeric.insert,
          ``ISA.RV64.Eval.Numeric.ViaNew.restrict, ``ISA.RV64.Eval.Numeric.Serialized.release,
          ``ISA.RV64.Eval.Numeric.cleanup, ``ISA.RV64.Eval.callNumber, ``ISA.RV64.Eval.callMove,
          ``ISA.RV64.Number.returns_small, ``ISA.RV64.StackMove.returns_first,
          ``ISA.RV64.StackMove.Returned.holds, ``ISA.RV64.returnsC_block] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.StackCopy.startFull then
      for part in [``ISA.RV64.Eval.count, ``ISA.RV64.StackMove.inverse,
          ``ISA.RV64.StackMove.maximum, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.StackCopy.requestFull then
      unless used.contains ``ISA.RV64.checked_of_decodeAt do
        throwError "{n} does not check the linked call"
    if n == ``ISA.RV64.StackCopy.returns_growth then
      for part in [``ISA.RV64.StackCopy.allocateLarger, ``ISA.RV64.StackCopy.reserveArray,
          ``ISA.RV64.StackCopy.startFull, ``ISA.RV64.StackCopy.requestFull,
          ``ISA.RV64.StackCopy.requestDataAt, ``ISA.RV64.StackCopy.growthSlot,
          ``ISA.RV64.StackCopy.copyLarger, ``ISA.RV64.StackCopy.copyDataAt,
          ``ISA.RV64.StackCopy.transferAt, ``ISA.RV64.Memmove.invoke,
          ``ISA.RV64.StackCopy.moveLarger, ``ISA.RV64.StackCopy.moveExisting,
          ``ISA.RV64.StackCopy.relocate, ``ISA.RV64.StackCopy.moveOne,
          ``ISA.Core.Relocated.advance, ``ISA.RV64.StackCopy.releaseSpans,
          ``ISA.RV64.StackCopy.returns_rearranged, ``ISA.RV64.StackCopy.returns_moved,
          ``ISA.RV64.StackCopy.releaseOld, ``ISA.RV64.StackCopy.installMoved,
          ``ISA.RV64.StackCopy.cleanup, ``ISA.RV64.checked_of_decodeAt,
          ``ISA.RV64.returnsC_block] do
        unless used.contains part do throwError "{n} does not include {part}"
      if used.contains ``ISA.RV64.StackCopy.returns_payload then
        throwError "{n} unexpectedly uses the first insertion"
    if n == ``ISA.RV64.StackCopy.moveExisting then
      for part in [``ISA.RV64.StackCopy.beginMove, ``ISA.RV64.StackCopy.relocate,
          ``ISA.RV64.StackCopy.moveOne, ``ISA.Core.Relocated.advance,
          ``ISA.Core.Relocated.sameSlot, ``ISA.Core.Relocated.advanceSlot,
          ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.StackCopy.transferAt then
      for part in [``ISA.RV64.Memmove.invoke, ``ISA.RV64.StackCopy.CopyingAt.after,
          ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.StackCopy.returns_payload then
      for part in [``ISA.RV64.StackCopy.requestDataAt, ``ISA.RV64.StackCopy.copyDataAt,
          ``ISA.RV64.StackCopy.transferAt] do
        unless used.contains part do throwError "{n} does not include {part}"
      for part in [``ISA.RV64.StackCopy.start, ``ISA.RV64.StackCopy.request,
          ``ISA.RV64.StackCopy.reserve, ``ISA.RV64.StackCopy.requestData,
          ``ISA.RV64.StackCopy.allocate, ``ISA.RV64.StackCopy.copyData,
          ``ISA.RV64.StackCopy.copyPayload, ``ISA.RV64.StackCopy.transfer,
          ``ISA.Core.Copy.Prefix.advance, ``ISA.RV64.Memmove.arrives,
          ``ISA.RV64.Memmove.copy_address, ``ISA.RV64.Memmove.slot_address,
          ``ISA.RV64.Memmove.invoke, ``ISA.RV64.StackCopy.Bulk.after,
          ``ISA.RV64.StackCopy.publish, ``ISA.RV64.StackCopy.published_headers,
          ``ISA.RV64.StackCopy.returns_copied, ``ISA.RV64.StackCopy.cleanup,
          ``ISA.RV64.returnsC_block, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.StackCopy.returns_first then
      for part in [``ISA.RV64.StackCopy.start, ``ISA.RV64.StackCopy.request,
          ``ISA.RV64.StackMove.inverse, ``ISA.RV64.StackMove.maximum,
          ``ISA.RV64.StackCopy.insert, ``ISA.RV64.StackCopy.headers,
          ``ISA.RV64.StackCopy.cleanup, ``ISA.RV64.returnsC_block] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.StackMove.returns_first then
      for part in [``ISA.RV64.StackMove.start, ``ISA.RV64.StackMove.request,
          ``ISA.RV64.StackMove.inverse, ``ISA.RV64.StackMove.maximum,
          ``ISA.RV64.StackMove.insert, ``ISA.RV64.StackMove.headers,
          ``ISA.RV64.StackMove.cleanup, ``ISA.RV64.returnsC_block] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Eval.Dup.returns_dup || n == ``ISA.X86.Verify.SplitReady.duplicate then
      for part in [``ISA.X86.Eval.Dup.route, ``ISA.X86.Eval.Dup.request,
          ``ISA.X86.Eval.Dup.inlineCopy, ``ISA.X86.Memmove.arrives,
          ``ISA.X86.Eval.Dup.growCall, ``ISA.X86.StackCopy.returns_growth,
          ``ISA.X86.Eval.Dup.release, ``ISA.X86.Eval.Dup.resume, ``ISA.X86.Eval.limit,
          ``ISA.X86.Eval.returns_balanced, ``ISA.X86.checked_arrives_block,
          ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.Eval.Dup.depth then
      for part in [``ISA.X86.Eval.limit, ``ISA.X86.Eval.Dup.Source.slot] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.Verify.DupPrefix.copyKey then
      for part in [``ISA.X86.Eval.Dup.Source.occupied, ``ISA.X86.Eval.Dup.request,
          ``ISA.X86.Eval.Dup.acquire, ``ISA.X86.Eval.Dup.prepare,
          ``ISA.X86.Eval.Dup.inlineCopy, ``ISA.X86.Eval.Dup.call, ``ISA.X86.Memmove.invoke,
          ``ISA.X86.Eval.Dup.reload, ``ISA.X86.Eval.Dup.growCall,
          ``ISA.X86.Eval.Dup.Source.growth, ``ISA.X86.StackCopy.returns_growth,
          ``ISA.X86.Eval.Dup.relocated, ``ISA.X86.Eval.Dup.retire, ``ISA.X86.Eval.Dup.release,
          ``ISA.X86.Eval.Dup.resume, ``ISA.X86.Eval.limit, ``ISA.X86.Eval.Dup.Source.slot,
          ``ISA.Core.StackItems.Contents.append, ``ISA.Core.StackItems.Owned.appendWithArray,
          ``ISA.X86.checked_arrives_block, ``ISA.X86.checked_of_decodeAt,
          ``ISA.X86.returns_block] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.Eval.Dup.handlerToDepth then
      for part in [``ISA.X86.Eval.Dup.request, ``ISA.X86.Eval.Dup.prepare,
          ``ISA.X86.Eval.Dup.inlineCopy, ``ISA.X86.Eval.Dup.call, ``ISA.X86.Memmove.arrives,
          ``ISA.X86.Eval.Dup.reload, ``ISA.X86.Eval.Dup.growCall, ``ISA.X86.StackCopy.returns_growth,
          ``ISA.X86.Eval.Dup.release, ``ISA.X86.Eval.Dup.resume, ``ISA.X86.Eval.limit,
          ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Eval.Dup.enter || n == ``ISA.X86.Eval.Dup.enterPrefix then
      for part in [``ISA.X86.Eval.readOne, ``ISA.X86.GetOp.returns_one,
          ``ISA.X86.Eval.countActive, ``ISA.X86.Eval.chargeCounted,
          ``ISA.X86.Eval.jumpWithOpcode, ``ISA.dispatch_offset,
          ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Eval.Copy.returns_zeroRun then
      for part in [``ISA.X86.Eval.Copy.startNops, ``ISA.X86.Eval.Copy.itemLoop,
          ``ISA.X86.Eval.Copy.ItemSite.next, ``ISA.X86.Eval.Copy.ItemSite.readNop,
          ``ISA.X86.Eval.Copy.ItemSite.returns_run, ``ISA.X86.Eval.Copy.ItemSite.returns_end,
          ``ISA.X86.Eval.Copy.ItemSite.returns_excess,
          ``ISA.X86.Eval.Copy.ItemFrame.returns_excess, ``ISA.X86.Eval.returns_balanced,
          ``ISA.X86.Eval.returns_countError, ``ISA.Spend.RunLoop.returns_run,
          ``ISA.Spend.stepNop, ``ISA.Spend.stepOverLimit, ``ISA.X86.returns_block,
          ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Eval.Numeric.returns_numberRun then
      for part in [``ISA.X86.Eval.Numeric.startNumber, ``ISA.X86.Eval.Copy.itemLoop,
          ``ISA.X86.Eval.Copy.ItemSite.next, ``ISA.X86.Eval.Copy.ItemSite.readNop,
          ``ISA.X86.Eval.Copy.ItemSite.returns_run, ``ISA.X86.Eval.Copy.ItemSite.returns_end,
          ``ISA.X86.Eval.Copy.ItemSite.returns_excess,
          ``ISA.X86.Eval.Copy.ItemFrame.returns_excess, ``ISA.X86.Eval.returns_balanced,
          ``ISA.X86.Eval.returns_countError, ``ISA.Spend.RunLoop.returns_run,
          ``ISA.Spend.stepNop, ``ISA.Spend.stepOverLimit, ``ISA.X86.returns_block,
          ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Verify.returns_zeroOverLimit then
      for part in [``ISA.X86.Verify.reachPk, ``ISA.X86.Verify.Locking.program,
          ``ISA.X86.Verify.ZeroNopInputs.forCall,
          ``ISA.X86.Eval.Copy.ItemSite.returns_overLimit,
          ``ISA.X86.Eval.Copy.ItemSite.readOverLimit, ``ISA.X86.Eval.Copy.ItemSite.next,
          ``ISA.X86.Eval.Copy.ItemSite.readNop, ``ISA.X86.Eval.firstTokenCount,
          ``ISA.X86.Eval.firstIterationCount, ``ISA.X86.Eval.readOne,
          ``ISA.X86.GetOp.returns_one, ``ISA.X86.Eval.dispatchNop, ``ISA.X86.Eval.countNop,
          ``ISA.X86.Eval.jumpNop, ``ISA.X86.Eval.chargeNop, ``ISA.X86.Eval.returns_countError,
          ``ISA.X86.Eval.retireWith, ``ISA.X86.Verify.finishCount, ``ISA.X86.Verify.countFields,
          ``ISA.X86.Verify.Cleanup.afterCount, ``ISA.X86.Verify.routeCount,
          ``ISA.X86.Verify.returnDecision, ``ISA.X86.Verify.finishOne,
          ``ISA.X86.Verify.dropHeader, ``ISA.X86.Verify.retire, ``ISA.X86.returns_block,
          ``ISA.X86.checked_of_decodeAt, ``ISA.X86.Verify.Zero.arguments,
          ``ISA.X86.Eval.Copy.returns_zeroOverLimit, ``ISA.X86.Eval.Copy.startNops,
          ``ISA.X86.StackCopy.returns_first, ``ISA.Spend.scriptCheck_zeroOverLimit,
          ``ISA.Spend.eval_zeroOverLimit] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Verify.returns_numberOverLimit then
      for part in [``ISA.X86.Verify.reachPk, ``ISA.X86.Verify.Locking.program,
          ``ISA.X86.Verify.ZeroNopInputs.forCall,
          ``ISA.X86.Eval.Copy.ItemSite.returns_overLimit,
          ``ISA.X86.Eval.Copy.ItemSite.readOverLimit, ``ISA.X86.Eval.Copy.ItemSite.next,
          ``ISA.X86.Eval.Copy.ItemSite.readNop, ``ISA.X86.Eval.firstTokenCount,
          ``ISA.X86.Eval.firstIterationCount, ``ISA.X86.Eval.readOne,
          ``ISA.X86.GetOp.returns_one, ``ISA.X86.Eval.dispatchNop, ``ISA.X86.Eval.countNop,
          ``ISA.X86.Eval.jumpNop, ``ISA.X86.Eval.chargeNop, ``ISA.X86.Eval.returns_countError,
          ``ISA.X86.Eval.retireWith, ``ISA.X86.Verify.finishCount, ``ISA.X86.Verify.countFields,
          ``ISA.X86.Verify.Cleanup.afterCount, ``ISA.X86.Verify.routeCount,
          ``ISA.X86.Verify.returnDecision, ``ISA.X86.Verify.finishOne,
          ``ISA.X86.Verify.dropHeader, ``ISA.X86.Verify.retire, ``ISA.X86.returns_block,
          ``ISA.X86.checked_of_decodeAt, ``ISA.X86.Verify.PushInputs.positive,
          ``ISA.X86.Eval.Numeric.returns_numberOverLimit, ``ISA.X86.Eval.Numeric.startNumber,
          ``ISA.X86.Number.returns_small, ``ISA.X86.StackMove.returns_first,
          ``ISA.X86.Verify.Suffix.failureImage, ``ISA.X86.Verify.dropPayload,
          ``ISA.Spend.scriptCheck_numberOverLimit, ``ISA.Spend.eval_numberOverLimit] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Verify.returns_numberSuffix then
      for part in [``ISA.X86.Verify.reachPk, ``ISA.X86.Verify.Locking.program,
          ``ISA.X86.Verify.PushInputs.positive, ``ISA.X86.Eval.Numeric.helpersAfter,
          ``ISA.X86.Verify.ZeroNopInputs.forCall, ``ISA.X86.Eval.Numeric.returns_numberSuffix,
          ``ISA.X86.Eval.firstTokenCount, ``ISA.X86.Eval.firstIterationCount,
          ``ISA.X86.Eval.readOne, ``ISA.X86.GetOp.returns_one,
          ``ISA.X86.Eval.Numeric.startNumber, ``ISA.X86.Eval.Numeric.dispatchNumber,
          ``ISA.X86.Eval.afterRead, ``ISA.X86.Eval.Numeric.pushAtLimit,
          ``ISA.X86.Eval.Numeric.push, ``ISA.X86.Number.returns_small,
          ``ISA.X86.StackMove.returns_first, ``ISA.X86.Eval.Numeric.numberFrame,
          ``ISA.X86.Eval.Numeric.Positive.loopAccess, ``ISA.X86.Eval.Copy.ItemSite.loop,
          ``ISA.X86.Eval.Copy.ItemSite.next, ``ISA.X86.Eval.Copy.ItemSite.readNop,
          ``ISA.X86.Eval.dispatchNop, ``ISA.X86.Eval.jumpNop, ``ISA.X86.Eval.countNop,
          ``ISA.X86.Eval.limit, ``ISA.X86.Eval.Copy.ItemFrame.effects,
          ``ISA.X86.Eval.returns_balanced, ``ISA.X86.Eval.Numeric.clearNumber,
          ``ISA.X86.Verify.Suffix.numberChecks, ``ISA.X86.Verify.Suffix.lockingBytes,
          ``ISA.X86.Verify.numberP2SH, ``ISA.X86.Verify.numberWitness,
          ``ISA.X86.Verify.callP2SHWith, ``ISA.X86.Verify.callWitnessWith,
          ``ISA.X86.Verify.invokeP2SH, ``ISA.X86.Verify.invokeWitness,
          ``ISA.X86.Verify.Suffix.finishNumber, ``ISA.X86.Verify.testPositive,
          ``ISA.X86.Verify.positiveItem, ``ISA.X86.Verify.positiveElement,
          ``ISA.X86.Verify.lockingRead, ``ISA.X86.Verify.Suffix.cleanup,
          ``ISA.X86.Verify.TemplateInputs.afterEval, ``ISA.X86.Verify.finishMiss,
          ``ISA.X86.Verify.chooseMiss, ``ISA.X86.Verify.chooseP2SHMiss,
          ``ISA.X86.Verify.afterP2SH, ``ISA.X86.Verify.inspectWitness,
          ``ISA.X86.Verify.missedWitness, ``ISA.X86.Verify.publish,
          ``ISA.X86.Verify.returnDecision, ``ISA.X86.Verify.finishOne,
          ``ISA.X86.Verify.dropPayload, ``ISA.X86.Verify.dropHeader, ``ISA.X86.Verify.retire,
          ``ISA.X86.checked_of_decodeAt, ``ISA.X86.returns_block,
          ``ISA.Spend.scriptCheck_numberSuffix, ``ISA.Spend.eval_numberSuffix,
          ``ISA.Spend.noTemplates_numberSuffix, ``ISA.Spend.verifyScript_numberSuffix] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Verify.returns_zeroNops then
      for part in [``ISA.X86.Verify.reachPk, ``ISA.X86.Verify.Locking.program,
          ``ISA.X86.Verify.Zero.arguments, ``ISA.X86.Verify.Zero.evaluateNops,
          ``ISA.X86.Eval.Copy.returns_zeroNops, ``ISA.X86.Eval.firstIterationCount,
          ``ISA.X86.Eval.firstTokenCount, ``ISA.X86.Eval.beginLoop, ``ISA.X86.Eval.readOne,
          ``ISA.X86.GetOp.returns_one, ``ISA.X86.Eval.Copy.dispatchWithScript,
          ``ISA.X86.Eval.afterRead, ``ISA.X86.Eval.Copy.insertWithScript,
          ``ISA.X86.Eval.Copy.callCopyWithScript, ``ISA.X86.StackCopy.returns_first,
          ``ISA.X86.Eval.Copy.copiedWithScript, ``ISA.X86.Eval.Copy.copyLimitWithScript,
          ``ISA.X86.Eval.Copy.copiedToLoop, ``ISA.X86.Eval.Copy.startNops,
          ``ISA.X86.Eval.Copy.NopSite.readNop, ``ISA.X86.Eval.Copy.NopSite.next,
          ``ISA.X86.Eval.Copy.NopSite.loop, ``ISA.X86.Eval.advance, ``ISA.X86.Eval.countNop,
          ``ISA.X86.Eval.jumpNop, ``ISA.X86.Eval.dispatchNop, ``ISA.X86.Eval.limit,
          ``ISA.X86.Eval.returns_balanced, ``ISA.X86.Eval.Copy.clearStack,
          ``ISA.X86.Verify.Zero.finish, ``ISA.X86.Verify.Cleanup.locking,
          ``ISA.X86.Verify.finishZero, ``ISA.X86.Verify.lockingRead, ``ISA.X86.returns_block,
          ``ISA.X86.checked_of_decodeAt, ``ISA.Spend.scriptCheck_zeroNops,
          ``ISA.Spend.eval_zeroNops] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Verify.pairTest then
      for part in [``ISA.X86.Verify.startPair, ``ISA.X86.Verify.reachPk,
          ``ISA.X86.Verify.Zero.pushInputs, ``ISA.X86.Verify.PushLibrary.after,
          ``ISA.X86.Verify.PairPushed.test, ``ISA.X86.Verify.PairPushed.mapped,
          ``ISA.X86.Verify.pairLength, ``ISA.X86.Verify.ownedPair, ``ISA.X86.Verify.topItem,
          ``ISA.X86.Verify.scanItem, ``ISA.X86.Verify.truthPrefix,
          ``ISA.X86.Eval.Payload.returns_pair, ``ISA.X86.Eval.Payload.secondReturned,
          ``ISA.X86.Eval.Payload.pairAllocations, ``ISA.X86.Eval.Payload.pairStorage,
          ``ISA.X86.Eval.Payload.pairFreeFrame, ``ISA.X86.Eval.Payload.Installed.finish,
          ``ISA.X86.Eval.Payload.PairSuccess.refines, ``ISA.X86.checked_arrives_block,
          ``ISA.X86.returns_block, ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
      for part in [``ISA.X86.Verify.Pushed.test, ``ISA.X86.Verify.singleItem,
          ``ISA.X86.Eval.Payload.returns_single, ``ISA.X86.Eval.Copy.returns_zero,
          ``ISA.X86.Verify.Suffix.finishPush] do
        if used.contains part then throwError "{n} unexpectedly uses {part}"
    if n == ``ISA.X86.Verify.Suffix.pushChecksFrom then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.X86.Verify.p2shMissWith, ``ISA.X86.Verify.witnessMissWith,
          ``ISA.X86.Verify.Suffix.lockingBytes] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``ISA.Spend.pushBounds, ``ISA.X86.Verify.callP2SHWith,
          ``ISA.X86.Verify.callWitnessWith] do
        unless used.contains part do throwError "{n} missing transitive edge to {part}"
    if n == ``ISA.X86.Verify.finishFalsePair then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.X86.Verify.routeFalse, ``ISA.X86.Verify.returnPairDecision] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``ISA.X86.Verify.finishPair, ``ISA.X86.Verify.retire,
          ``ISA.X86.returns_block] do
        unless used.contains part do throwError "{n} missing transitive edge to {part}"
    if n == ``ISA.X86.Verify.finishTruePair then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.X86.Verify.chooseMiss, ``ISA.X86.Verify.publish,
          ``ISA.X86.Verify.returnPairDecision] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``ISA.X86.Verify.finishPair, ``ISA.X86.Verify.retire,
          ``ISA.X86.returns_block] do
        unless used.contains part do throwError "{n} missing transitive edge to {part}"
    if n == ``ISA.X86.Verify.Suffix.pairChecks then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.X86.Verify.Suffix.pushChecksFrom, ``ISA.X86.Verify.PairPushed.mapped] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``ISA.X86.Verify.p2shMissWith, ``ISA.X86.Verify.witnessMissWith] do
        unless used.contains part do throwError "{n} missing transitive edge to {part}"
    if n == ``ISA.X86.Verify.Suffix.finishPair then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.X86.Verify.PairPushed.test, ``ISA.X86.Verify.TemplateInputs.afterMain,
          ``ISA.X86.Verify.PairPushed.mapped, ``ISA.X86.Verify.finishFalsePair,
          ``ISA.X86.Verify.finishTruePair] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``ISA.X86.Verify.lockingRead, ``ISA.X86.Verify.routeFalse,
          ``ISA.X86.Verify.chooseMiss, ``ISA.X86.Verify.publish,
          ``ISA.X86.Verify.returnPairDecision, ``ISA.X86.Verify.finishPair,
          ``ISA.X86.Verify.destroySecond, ``ISA.X86.Verify.dropArray, ``ISA.X86.Verify.retire,
          ``ISA.X86.checked_of_decodeAt, ``ISA.X86.returns_block] do
        unless used.contains part do throwError "{n} missing transitive edge to {part}"
    if n == ``ISA.X86.Verify.MainStack.test then
      for part in [``ISA.X86.Verify.MainStack.last, ``ISA.X86.Verify.topItem,
          ``ISA.Core.StackItems.Owned.fresh] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Verify.returns_sequenceOverLimit then
      for part in [``ISA.X86.Verify.reachSequence, ``ISA.X86.Verify.ExcessRuntime.returned,
          ``ISA.X86.Verify.Suffix.finishExcess, ``ISA.X86.Verify.excessFields,
          ``ISA.X86.Verify.Cleanup.afterCount, ``ISA.X86.Verify.routeFailure,
          ``ISA.X86.Verify.returnStackDecision, ``ISA.X86.Verify.finishStack,
          ``ISA.X86.Eval.Payload.returns_sequenceOverLimit,
          ``ISA.Spend.scriptCheck_pushSequenceOverLimit, ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
      for part in [``ISA.X86.Verify.returns_sequence, ``ISA.X86.Verify.MainStack.test] do
        if used.contains part then throwError "{n} unexpectedly uses {part}"
    if n == ``ISA.X86.Verify.returns_sequence then
      for part in [``ISA.X86.Verify.reachSequence, ``ISA.X86.Eval.Payload.returns_sequence,
          ``ISA.X86.Verify.SequenceRuntime.returned, ``ISA.X86.Verify.Suffix.finishSequence,
          ``ISA.X86.Verify.sequenceStack, ``ISA.X86.Verify.testSequence,
          ``ISA.X86.Verify.MainStack.test, ``ISA.X86.Verify.finishStackChoice,
          ``ISA.X86.Verify.finishStack, ``ISA.Spend.scriptCheck_pushSequence,
          ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
      for part in [``ISA.X86.Verify.returns_pair, ``ISA.X86.Verify.finishPair,
          ``ISA.X86.Verify.finishOne, ``ISA.X86.Eval.Payload.returns_pair] do
        if used.contains part then throwError "{n} unexpectedly uses {part}"
    if n == ``ISA.X86.Verify.finishStackChoice then
      for part in [``ISA.X86.Verify.routeFalse, ``ISA.X86.Verify.chooseMiss,
          ``ISA.X86.Verify.publish, ``ISA.X86.Verify.returnStackDecision,
          ``ISA.X86.Verify.MainStack.routed, ``ISA.X86.Verify.finishStack] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Verify.finishStack then
      for part in [``ISA.X86.Verify.Pending.first, ``ISA.X86.Verify.Pending.finish,
          ``ISA.X86.Verify.Pending.advance, ``ISA.X86.Verify.Pending.access,
          ``ISA.X86.Verify.Pending.after, ``ISA.X86.Verify.Pending.release,
          ``ISA.X86.Verify.finishStackArray, ``ISA.X86.Verify.stackEnd_cons,
          ``ISA.X86.Verify.StackDeleted, ``ISA.X86.Verify.StackReleases,
          ``ISA.X86.Verify.Cleanup.releaseLive, ``ISA.X86.Verify.Cleanup.finishArray,
          ``ISA.X86.Verify.destroyFirst, ``ISA.X86.Verify.dropPayloadAt,
          ``ISA.X86.Verify.dropArray, ``ISA.X86.Verify.retire,
          ``ISA.Core.StackItems.Owned.extended, ``ISA.Core.StackItems.Contents.after,
          ``ISA.Core.StackItems.Contents.head, ``ISA.Core.StackItems.Contents.tail,
          ``ISA.Core.StackItems.headersOfReads, ``ISA.Core.Heap.Preserved.byte,
          ``ISA.X86.checked_arrives_block, ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
      for part in [``ISA.X86.Verify.finishOne, ``ISA.X86.Verify.finishPair,
          ``ISA.X86.Verify.destroySecond, ``ISA.X86.Verify.releaseBoth,
          ``ISA.X86.Verify.dropPair, ``ISA.X86.Verify.PairReleases] do
        if used.contains part then throwError "{n} unexpectedly uses {part}"
    if n == ``ISA.X86.Verify.returns_pair then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.X86.Verify.reachPk, ``ISA.X86.Verify.startPair,
          ``ISA.X86.Verify.Suffix.pairChecks, ``ISA.X86.Verify.Suffix.finishPair,
          ``ISA.Spend.PushSequence.cons, ``ISA.Spend.scriptCheck_pushSequence] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``ISA.X86.Verify.Zero.pushInputs, ``ISA.X86.Verify.PushLibrary.after,
          ``ISA.X86.Eval.Payload.returns_pair, ``ISA.X86.StackCopy.returns_payload,
          ``ISA.X86.Eval.Payload.secondGrowth, ``ISA.X86.StackCopy.allocateGrowth,
          ``ISA.X86.StackCopy.returns_relocated, ``ISA.X86.StackCopy.copyGrowth,
          ``ISA.X86.StackCopy.relocateGrowth, ``ISA.X86.StackCopy.releaseOld,
          ``ISA.X86.StackCopy.installMoved, ``ISA.X86.Eval.Payload.Installed.finish,
          ``ISA.X86.Verify.PairPushed.test, ``ISA.X86.Verify.scanItem,
          ``ISA.X86.Verify.p2shMissWith, ``ISA.X86.Verify.witnessMissWith,
          ``ISA.X86.Verify.finishFalsePair, ``ISA.X86.Verify.finishTruePair,
          ``ISA.X86.Verify.chooseMiss, ``ISA.X86.Verify.routeFalse,
          ``ISA.X86.Verify.releaseBoth, ``ISA.X86.Verify.Cleanup.finishArray,
          ``ISA.X86.Verify.dropPayloadAt, ``ISA.X86.Verify.dropArray, ``ISA.X86.Verify.retire,
          ``ISA.X86.checked_of_decodeAt, ``ISA.X86.returns_block] do
        unless used.contains part do throwError "{n} missing transitive edge to {part}"
      for part in [``ISA.X86.Verify.returns_payload, ``ISA.X86.Verify.finishOne] do
        if used.contains part then throwError "{n} unexpectedly uses {part}"
    if n == ``ISA.X86.Verify.returns_payload then
      unless used.contains ``ISA.X86.Verify.Suffix.pushChecksFrom do
        throwError "{n} bypasses the common template checks"
      for part in [``ISA.X86.Verify.reachPk, ``ISA.X86.Verify.Zero.pushInputs,
          ``ISA.X86.Verify.PushLibrary.after, ``ISA.X86.Eval.Payload.returns_single,
          ``ISA.X86.StackCopy.returns_payload, ``ISA.X86.Verify.Pushed.test,
          ``ISA.X86.Verify.scanItem, ``ISA.X86.Verify.Suffix.pushChecks,
          ``ISA.X86.Verify.p2shMissWith, ``ISA.X86.Verify.witnessMissWith,
          ``ISA.X86.Verify.Suffix.finishPush, ``ISA.X86.Verify.finishFalsePush,
          ``ISA.X86.Verify.routeFalse, ``ISA.X86.Verify.chooseMiss, ``ISA.X86.Verify.finishMiss,
          ``ISA.X86.Verify.finishOne, ``ISA.X86.Verify.dropPayload, ``ISA.X86.Verify.dropHeader,
          ``ISA.X86.Verify.retire, ``ISA.Spend.scriptCheck_payload, ``ISA.X86.returns_block,
          ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Verify.returns_zero then
      for part in [``ISA.X86.Verify.reachPk, ``ISA.X86.Verify.Locking.program,
          ``ISA.X86.Verify.Zero.evaluate, ``ISA.X86.Eval.Copy.returns_zero,
          ``ISA.X86.Verify.Cleanup.locking, ``ISA.X86.Verify.finishZero, ``ISA.X86.Verify.lockingRead,
          ``ISA.X86.returns_block, ``ISA.X86.checked_of_decodeAt, ``ISA.Spend.scriptCheck_zero] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Verify.finishZero then
      for part in [``ISA.X86.Verify.singleItem, ``ISA.X86.Verify.routeFalse, ``ISA.X86.Verify.setError,
          ``ISA.X86.Verify.returnDecision, ``ISA.X86.Verify.finishOne, ``ISA.X86.Verify.retire] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Eval.Payload.finishAfterLimit then
      for part in [``ISA.X86.Eval.reportBalanced, ``ISA.X86.Eval.Payload.release,
          ``ISA.X86.Eval.Payload.callDelete, ``ISA.X86.Eval.retireAfter,
          ``ISA.X86.returns_block, ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Eval.Payload.finishBounded then
      for part in [``ISA.X86.Eval.Copy.passBounded, ``ISA.X86.Eval.Copy.copiedDepth,
          ``ISA.X86.Eval.Copy.copyLimitBounded, ``ISA.RV64.Eval.count,
          ``ISA.X86.Eval.reportBalanced, ``ISA.X86.Eval.Payload.release,
          ``ISA.X86.Eval.Payload.callDelete, ``ISA.X86.Eval.retireAfter,
          ``ISA.X86.checked_of_decodeAt, ``ISA.X86.returns_block] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Eval.Payload.returns_single then
      for part in [``ISA.X86.Eval.Payload.ready, ``ISA.X86.Eval.Payload.insert,
          ``ISA.X86.Eval.Payload.freeReader, ``ISA.X86.Eval.Payload.freeFrame,
          ``ISA.X86.GetOp.checked_vector, ``ISA.X86.StackCopy.returns_payload,
          ``ISA.X86.Memmove.arrives, ``ISA.X86.Eval.Payload.resume,
          ``ISA.X86.Eval.Copy.passLimit, ``ISA.X86.Eval.reportBalanced,
          ``ISA.X86.Eval.Payload.callDelete, ``ISA.X86.Eval.Payload.release,
          ``ISA.X86.Eval.Payload.finish, ``ISA.X86.Eval.retireAfter, ``ISA.X86.returns_block,
          ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
      if used.contains ``ISA.X86.Eval.Copy.returns_zero then
        throwError "{n} unexpectedly uses the empty push"
    if n == ``ISA.X86.Eval.Payload.ready then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      unless direct.contains ``ISA.X86.Eval.Payload.readyWithCounters do
        throwError "{n} bypasses the linked preparation"
      for part in [``ISA.X86.Eval.Reader.enter, ``ISA.X86.GetOp.checked_vector,
          ``ISA.X86.Eval.firstIterationCounters, ``ISA.X86.Eval.afterRead,
          ``ISA.X86.Eval.Copy.callCopyWithScript, ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} missing transitive edge to {part}"
    if n == ``ISA.X86.Eval.Payload.readyWithCounters then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.X86.Eval.Payload.firstWithCounters, ``ISA.X86.Eval.Payload.call,
          ``ISA.X86.Eval.Copy.layout] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
    if n == ``ISA.X86.Eval.Payload.firstWithCounters then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.X86.Eval.firstIterationCounters, ``ISA.X86.Eval.Payload.read] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
    if n == ``ISA.X86.Eval.Payload.first then
      unless (env.find? n).get!.getUsedConstantsAsSet.contains
          ``ISA.X86.Eval.Payload.firstWithCounters do
        throwError "{n} bypasses the first linked read"
    if n == ``ISA.X86.Eval.firstIterationCount then
      unless (env.find? n).get!.getUsedConstantsAsSet.contains
          ``ISA.X86.Eval.firstIterationCounters do
        throwError "{n} bypasses the linked counter initialization"
    if n == ``ISA.X86.Eval.Payload.AtAppend.grow then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.X86.Eval.Payload.AtAppend.request, ``ISA.X86.StackCopy.fromRequest] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``ISA.X86.StackCopy.requestFull, ``ISA.X86.StackCopy.requestDataAt,
          ``ISA.X86.StackCopy.inlineByteAt, ``ISA.X86.StackCopy.bulkCopyAt,
          ``ISA.X86.StackCopy.relocate] do
        unless used.contains part do throwError "{n} missing transitive edge to {part}"
    if n == ``ISA.X86.Eval.Payload.AtAppend.retire then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.X86.Eval.Payload.AtAppend.inputs, ``ISA.X86.Eval.Payload.appending_eq,
          ``ISA.X86.StackCopy.returns_relocated, ``ISA.X86.StackCopy.releaseSpans] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``ISA.X86.Eval.Payload.oldHeader, ``ISA.X86.StackCopy.releaseOld,
          ``ISA.X86.StackCopy.installMoved, ``ISA.X86.StackCopy.cleanup,
          ``ISA.X86.checked_of_decodeAt, ``ISA.X86.returns_block] do
        unless used.contains part do throwError "{n} missing transitive edge to {part}"
    if n == ``ISA.X86.Eval.Payload.fullPush then
      for part in [``ISA.X86.Eval.Payload.FullInputs.call,
          ``ISA.X86.Eval.Payload.FullInputs.insert, ``ISA.X86.Eval.Payload.FullInputs.resume,
          ``ISA.X86.Eval.Payload.dispatch, ``ISA.X86.Eval.Payload.push,
          ``ISA.X86.Eval.Payload.FullInputs.helper, ``ISA.X86.Eval.Payload.FullInputs.payload,
          ``ISA.X86.Eval.Payload.FullInputs.result, ``ISA.X86.Eval.Payload.FullEffects.mapped,
          ``ISA.X86.Eval.Payload.FullInputs.oldLink, ``ISA.X86.Eval.Payload.FullEffects.byte,
          ``ISA.X86.Eval.afterRead, ``ISA.X86.Memmove.invoke, ``ISA.X86.Memmove.arrives,
          ``ISA.X86.StackCopy.returns_growth, ``ISA.X86.StackCopy.toRelease,
          ``ISA.X86.StackCopy.returns_relocated, ``ISA.X86.returns_block,
          ``ISA.X86.Eval.Copy.callCopyFull, ``ISA.X86.Eval.Copy.copiedDepth,
          ``ISA.X86.checked_arrives_block, ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
      for part in [``ISA.X86.Eval.Payload.sparePush, ``ISA.X86.Eval.Payload.sparePublish,
          ``ISA.X86.Eval.Payload.returns_pair, ``ISA.X86.Eval.Payload.secondInsertion] do
        if used.contains part then throwError "{n} unexpectedly uses {part}"
    if n == ``ISA.X86.Eval.Payload.fullLimit then
      for part in [``ISA.X86.Eval.Payload.SpareReady.check,
          ``ISA.X86.Eval.Payload.FullEffects.mapped, ``ISA.X86.Eval.Copy.copyLimitBounded,
          ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Eval.Payload.sparePush then
      for part in [``ISA.X86.Eval.Payload.SpareInputs.dispatch, ``ISA.X86.Eval.afterRead,
          ``ISA.X86.Eval.Payload.push, ``ISA.X86.Eval.Payload.lengthAt,
          ``ISA.X86.Eval.Payload.spareFill, ``ISA.X86.Eval.Payload.sparePlace,
          ``ISA.X86.Eval.Payload.SpareCalls.append, ``ISA.X86.Eval.Payload.spareAcquire,
          ``ISA.X86.Eval.Payload.sparePrepare, ``ISA.X86.Eval.Payload.spareMove,
          ``ISA.X86.Eval.Payload.spareByte_eq, ``ISA.X86.Eval.Payload.spareInitial,
          ``ISA.X86.Eval.Payload.spareRequest, ``ISA.X86.Eval.Payload.SpareInputs.handler,
          ``ISA.X86.Eval.Payload.spareBulk, ``ISA.X86.Eval.Payload.spareInline,
          ``ISA.X86.Eval.Payload.spareCall, ``ISA.X86.Eval.Payload.spareResume,
          ``ISA.X86.Eval.Payload.sparePublish, ``ISA.X86.Memmove.invoke,
          ``ISA.X86.Memmove.arrives, ``ISA.RV64.Eval.count, ``ISA.X86.Eval.Payload.spareResult,
          ``ISA.X86.Eval.Payload.spareOuter, ``ISA.X86.Eval.Payload.spareInner,
          ``ISA.X86.Eval.Payload.SpareEffects.reader, ``ISA.X86.Eval.Payload.SpareEffects.prior,
          ``ISA.X86.Eval.Payload.SpareKept.published, ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
      for part in [``ISA.X86.StackCopy.returns_growth, ``ISA.X86.Eval.Copy.callCopyFull,
          ``ISA.X86.Eval.Payload.returns_pair, ``ISA.X86.Eval.Payload.secondInsertion] do
        if used.contains part then throwError "{n} unexpectedly uses {part}"
    if n == ``ISA.X86.Eval.Payload.returns_sequenceOverLimit then
      for part in [``ISA.X86.Eval.Payload.firstExcess, ``ISA.X86.Eval.Payload.Excess.insert,
          ``ISA.X86.Eval.Payload.Excess.limit, ``ISA.X86.Eval.Payload.Excess.finish,
          ``ISA.X86.Eval.Payload.Excess.Cleanup, ``ISA.X86.Eval.Payload.Excess.Trigger,
          ``ISA.X86.Eval.Payload.Excess.Reached, ``ISA.X86.Eval.Payload.Sequence.begin,
          ``ISA.X86.Eval.Payload.Sequence.runPrefix,
          ``ISA.X86.Eval.Payload.Sequence.Current.load,
          ``ISA.X86.Eval.Payload.Sequence.Current.step, ``ISA.X86.Eval.Payload.Sequence.place,
          ``ISA.X86.Eval.Payload.fullPush, ``ISA.X86.Eval.Payload.sparePush,
          ``ISA.X86.Eval.Payload.Sequence.readToken, ``ISA.X86.Eval.Payload.Excess.mark,
          ``ISA.X86.Eval.Payload.Excess.release, ``ISA.X86.Eval.Payload.Excess.Stable.stack,
          ``ISA.X86.Eval.Payload.Excess.Stable.reported,
          ``ISA.X86.Eval.Payload.Excess.Stable.effects,
          ``ISA.X86.Eval.Payload.SpareReady.excess,
          ``ISA.X86.Eval.Payload.Sequence.SpillRuntime.fresh, ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
      for part in [``ISA.X86.Eval.Payload.returns_sequence, ``ISA.X86.Eval.Payload.returns_pair,
          ``ISA.X86.Eval.Payload.Sequence.finish] do
        if used.contains part then throwError "{n} unexpectedly uses {part}"
    if n == ``ISA.X86.Eval.Payload.returns_sequence then
      for part in [``ISA.X86.Eval.Payload.Sequence.begin,
          ``ISA.X86.Eval.Payload.Sequence.firstPoint, ``ISA.X86.Eval.Payload.Sequence.runPrefix,
          ``ISA.X86.Eval.Payload.Sequence.Current.step,
          ``ISA.X86.Eval.Payload.Sequence.Stack.free, ``ISA.X86.Eval.Payload.Sequence.finish,
          ``ISA.X86.Eval.Payload.Sequence.Frame.returned,
          ``ISA.X86.Eval.Payload.Sequence.Stack.returned,
          ``ISA.X86.Eval.Payload.finishAfterLimit, ``ISA.X86.Eval.Payload.release,
          ``ISA.X86.Eval.retireAfter, ``ISA.X86.checked_of_decodeAt, ``ISA.X86.returns_block] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Eval.Payload.Sequence.linkedResponse then
      for part in [``ISA.X86.checked_arrives_block, ``ISA.X86.returns_block,
          ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Eval.Payload.Sequence.place then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.X86.Eval.Payload.Sequence.spareInputs,
          ``ISA.X86.Eval.Payload.Sequence.keepItems, ``ISA.X86.Eval.Payload.Sequence.keepCaller,
          ``ISA.X86.Eval.Payload.Sequence.SpillRuntime.fresh,
          ``ISA.X86.Eval.Payload.Sequence.keepSpan, ``ISA.X86.Eval.Payload.sparePush] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
    if n == ``ISA.X86.Eval.Payload.Sequence.Current.step then
      for part in [``ISA.X86.Eval.Payload.Sequence.Current.load,
          ``ISA.X86.Eval.Payload.Sequence.Point.invoke,
          ``ISA.X86.Eval.Payload.Sequence.readToken, ``ISA.X86.Eval.Payload.SecondCall.read,
          ``ISA.X86.GetOp.checked_vector, ``ISA.X86.Eval.Payload.Sequence.place,
          ``ISA.X86.Eval.Payload.Sequence.Point.check,
          ``ISA.X86.Eval.Payload.Sequence.Point.full,
          ``ISA.X86.Eval.Payload.Sequence.Point.spare, ``ISA.X86.Eval.Payload.fullPush,
          ``ISA.X86.Eval.Payload.sparePush, ``ISA.X86.Eval.Payload.FullStack.appendItems,
          ``ISA.X86.Eval.Payload.SpareStack.appendItems,
          ``ISA.X86.Eval.Payload.Sequence.Stack.inserted, ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Eval.Payload.spareLimit then
      for part in [``ISA.X86.Eval.Payload.SpareReady.check,
          ``ISA.X86.Eval.Payload.SpareCalls.mapped, ``ISA.X86.Eval.Copy.copyLimitBounded,
          ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Eval.Payload.returns_pair then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.X86.Eval.Payload.secondReturned,
          ``ISA.X86.Eval.Payload.pairAllocations, ``ISA.X86.Eval.Payload.pairStorage,
          ``ISA.X86.Eval.Payload.pairFreeFrame, ``ISA.X86.Eval.Payload.Installed.finish,
          ``ISA.X86.Eval.Payload.PairSuccess.refines] do
        unless direct.contains part do throwError "{n} must directly use {part}"
      for part in [``ISA.X86.Eval.Payload.secondGrowth, ``ISA.X86.Eval.Payload.secondInsertion,
          ``ISA.X86.Eval.Payload.AtAppend.retire, ``ISA.X86.Eval.Payload.AtAppend.installed,
          ``ISA.X86.Eval.Payload.Installed.remaining,
          ``ISA.X86.Eval.Payload.Installed.pairResult, ``ISA.X86.StackCopy.releaseSpans,
          ``ISA.X86.StackCopy.returns_relocated, ``ISA.X86.StackCopy.allocateGrowth,
          ``ISA.X86.StackCopy.copyGrowth, ``ISA.X86.StackCopy.relocateGrowth,
          ``ISA.X86.StackCopy.moveOne, ``ISA.Core.Relocated.advance, ``ISA.X86.Memmove.invoke,
          ``ISA.X86.StackCopy.releaseOld, ``ISA.X86.StackCopy.installMoved,
          ``ISA.X86.StackCopy.cleanup, ``ISA.X86.GetOp.checked_vector,
          ``ISA.X86.GetOp.checkedGrowth, ``ISA.X86.StackCopy.returns_payload,
          ``ISA.X86.Eval.Payload.pairPrior, ``ISA.X86.Eval.Payload.finishBounded,
          ``ISA.X86.Eval.Copy.passBounded, ``ISA.X86.Eval.Copy.copiedDepth,
          ``ISA.X86.Eval.Copy.copyLimitBounded, ``ISA.X86.Eval.reportBalanced,
          ``ISA.X86.Eval.Payload.callDelete, ``ISA.X86.Eval.Payload.release,
          ``ISA.X86.Eval.retireAfter, ``ISA.Spend.eval_pushSequence,
          ``ISA.X86.checked_of_decodeAt, ``ISA.X86.returns_block] do
        unless used.contains part do throwError "{n} does not include {part}"
      for part in [``ISA.X86.Eval.Copy.returns_zero, ``ISA.X86.Eval.Payload.returns_single,
          ``ISA.X86.Eval.Payload.resume, ``ISA.X86.Eval.Payload.finish,
          ``ISA.X86.Eval.Copy.passLimit, ``ISA.X86.Eval.Payload.Cleanup] do
        if used.contains part then throwError "{n} unexpectedly includes {part}"
    if n == ``ISA.X86.Eval.Payload.secondReturned then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.X86.Eval.Payload.secondGrowth, ``ISA.X86.Eval.Payload.AtAppend.retire,
          ``ISA.X86.Eval.Payload.AtAppend.installed,
          ``ISA.X86.Eval.Payload.Installed.remaining, ``ISA.X86.Eval.Payload.firstWithCounters] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``ISA.X86.Eval.Payload.secondInsertion, ``ISA.X86.Eval.Payload.secondReader,
          ``ISA.X86.Eval.Payload.AtAppend.grow, ``ISA.X86.Eval.Payload.AtAppend.pair,
          ``ISA.X86.StackCopy.fromRequest, ``ISA.X86.StackCopy.allocateGrowth,
          ``ISA.X86.StackCopy.copyGrowth, ``ISA.X86.StackCopy.inlineByteAt,
          ``ISA.X86.StackCopy.bulkCopyAt, ``ISA.X86.StackCopy.relocateGrowth,
          ``ISA.X86.StackCopy.moveOne, ``ISA.Core.Relocated.advance,
          ``ISA.X86.StackCopy.releaseOld, ``ISA.X86.StackCopy.installMoved,
          ``ISA.X86.StackCopy.cleanup, ``ISA.X86.Memmove.invoke, ``ISA.X86.GetOp.Resumes,
          ``ISA.X86.Eval.Payload.Copied.byte, ``ISA.X86.Eval.Payload.Copied.mapped,
          ``ISA.X86.checked_of_decodeAt, ``ISA.X86.returns_block] do
        unless used.contains part do throwError "{n} missing transitive edge to {part}"
    if n == ``ISA.X86.Eval.Payload.secondGrowth then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.X86.Eval.Payload.secondInsertion,
          ``ISA.X86.Eval.Payload.AtAppend.grow, ``ISA.X86.Eval.Payload.AtAppend.pair,
          ``ISA.X86.Eval.Payload.LoopFrame.suffix] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``ISA.X86.StackCopy.allocateGrowth, ``ISA.X86.StackCopy.copyGrowth,
          ``ISA.X86.StackCopy.relocateGrowth, ``ISA.X86.StackCopy.moveOne,
          ``ISA.X86.Memmove.invoke, ``ISA.X86.checked_of_decodeAt,
          ``ISA.Core.Relocated.advance] do
        unless used.contains part do throwError "{n} missing transitive edge to {part}"
    if n == ``ISA.X86.Eval.Payload.secondInsertion then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.X86.Eval.Payload.second, ``ISA.X86.Eval.Payload.ReadBack.restore,
          ``ISA.X86.Eval.Payload.ReadBack.appendCall, ``ISA.X86.Eval.Payload.ReadBack.atAppend,
          ``ISA.X86.Eval.Payload.LoopFrame.suffix] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``ISA.X86.Eval.Payload.SecondPath.mapped,
          ``ISA.X86.Eval.Payload.LoopFrame.after, ``ISA.X86.Eval.Payload.payloadAfterAt,
          ``ISA.X86.GetOp.checked_vector, ``ISA.X86.GetOp.checkedGrowth,
          ``ISA.X86.StackCopy.returns_payload, ``ISA.X86.Eval.afterRead,
          ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} missing transitive edge to {part}"
    if n == ``ISA.X86.Eval.Payload.ReadBack.appendCall then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.X86.Eval.Payload.dispatch, ``ISA.X86.Eval.Copy.callCopyFull] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
    if n == ``ISA.X86.Eval.Payload.dispatch then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.X86.Eval.afterRead, ``ISA.X86.Eval.Payload.lengthAt] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
    if n == ``ISA.X86.Eval.Payload.AtAppend.request then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.X86.Eval.Payload.requestGrowth,
          ``ISA.X86.Eval.Payload.LoopFrame.after, ``ISA.X86.StackCopy.link_apart] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``ISA.X86.StackCopy.startFull, ``ISA.X86.StackCopy.requestFull,
          ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} missing transitive edge to {part}"
    if n == ``ISA.X86.Eval.Payload.requestGrowth then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.X86.StackCopy.startFull, ``ISA.X86.StackCopy.requestFull,
          ``ISA.X86.Eval.preserve] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
    if n == ``ISA.X86.StackCopy.startFull then
      for part in [``ISA.RV64.Eval.count, ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} missing transitive edge to {part}"
    if n == ``ISA.X86.StackCopy.requestFull then
      for part in [``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} missing transitive edge to {part}"
    if n == ``ISA.X86.Eval.Payload.second then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.X86.Eval.Payload.secondReader, ``ISA.X86.Eval.Payload.Inputs.forNext,
          ``ISA.X86.Eval.Payload.Following.readSecond] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``ISA.X86.Eval.Payload.liveStack, ``ISA.X86.Eval.Payload.readKeeps,
          ``ISA.X86.Eval.Payload.LoopFrame.after, ``ISA.X86.Eval.Payload.Growth.replacement,
          ``ISA.X86.Eval.Payload.SecondCall.read, ``ISA.X86.GetOp.checked_vector,
          ``ISA.X86.GetOp.checked_withRoom, ``ISA.X86.GetOp.checkedGrowth,
          ``ISA.X86.GetOp.checkedReleaseOld, ``ISA.X86.GetOp.leaveWithAccess,
          ``ISA.X86.returns_block, ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Eval.Payload.Following.readSecond then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.X86.Eval.Payload.SecondCall.read, ``ISA.X86.Eval.Payload.LoopFrame.after,
          ``ISA.X86.Eval.Payload.Growth.replacement, ``ISA.X86.Eval.Payload.readKeeps] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
    if n == ``ISA.X86.Eval.Payload.SecondCall.read then
      unless (env.find? n).get!.getUsedConstantsAsSet.contains ``ISA.X86.GetOp.checked_vector do
        throwError "{n} bypasses the checked vector reader"
    if n == ``ISA.X86.Eval.Payload.secondReader then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.X86.Eval.Payload.readyWithCounters, ``ISA.X86.Eval.Payload.insert,
          ``ISA.X86.Eval.Payload.following, ``ISA.X86.Eval.Payload.LoopFrame.suffix,
          ``ISA.X86.Eval.Payload.Following.invoke] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``ISA.X86.Eval.firstIterationCounters, ``ISA.X86.Eval.beginLoop,
          ``ISA.X86.GetOp.checked_vector, ``ISA.X86.StackCopy.returns_payload,
          ``ISA.X86.Memmove.arrives, ``ISA.X86.Eval.Copy.copiedAt,
          ``ISA.X86.Eval.Copy.copyLimitWithScript, ``ISA.X86.Eval.advance,
          ``ISA.X86.Eval.Payload.afterPosition, ``ISA.X86.Eval.Payload.copiedReader,
          ``ISA.X86.Eval.Reader.enterWith, ``ISA.X86.Eval.callReader,
          ``ISA.X86.returns_block, ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
      if used.contains ``ISA.X86.Eval.Payload.returns_single ||
          used.contains ``ISA.X86.Eval.Payload.callDelete then
        throwError "{n} unexpectedly uses the final cleanup"
    if n == ``ISA.X86.Eval.Copy.returns_zero then
      for part in [``ISA.X86.Eval.firstToken, ``ISA.X86.Eval.afterRead,
          ``ISA.X86.Eval.Copy.insert, ``ISA.X86.Eval.Copy.copied, ``ISA.X86.Eval.Copy.copyLimit,
          ``ISA.X86.Eval.returns_balanced, ``ISA.X86.Eval.Copy.clearStack,
          ``ISA.X86.Eval.Numeric.effects, ``ISA.X86.returns_block, ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Eval.Copy.insert then
      for part in [``ISA.X86.Eval.Copy.callCopy, ``ISA.X86.StackCopy.returns_first,
          ``ISA.X86.returns_block, ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Memmove.invoke then
      for part in [``ISA.X86.Memmove.arrives, ``ISA.X86.Memmove.slot_address,
          ``ISA.SpendImages.coreAMD64MemmovePLT, ``ISA.SpendImages.coreAMD64MemmoveSlot,
          ``ISA.X86.Memmove.Request, ``ISA.X86.Memmove.Moved, ``ISA.X86.GetOp.Resumes,
          ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} missing {part}"
    if n == ``ISA.X86.StackCopy.requestData then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.X86.StackCopy.requestDataAt] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
    if n == ``ISA.X86.StackCopy.prepareData then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.X86.StackCopy.prepareDataAt] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
    if n == ``ISA.X86.StackCopy.inlineByte then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.X86.StackCopy.inlineByteAt] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
    if n == ``ISA.X86.StackCopy.callCopy then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.X86.StackCopy.callCopyAt] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
    if n == ``ISA.X86.StackCopy.resumeCopy then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.X86.StackCopy.resumeCopyAt] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
    if n == ``ISA.X86.StackCopy.bulkCopy then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.X86.StackCopy.bulkCopyAt] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
    if n == ``ISA.X86.StackCopy.allocateGrowth then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.X86.StackCopy.allocateArray, ``ISA.X86.StackCopy.requestDataAt,
          ``ISA.X86.StackCopy.requested_slotsAt, ``ISA.X86.StackCopy.WaitingAt.after] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} missing transitive edge to {part}"
    if n == ``ISA.X86.StackCopy.copyGrowth then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.X86.StackCopy.prepareDataAt, ``ISA.X86.StackCopy.inlineByteAt,
          ``ISA.X86.StackCopy.bulkCopyAt, ``ISA.X86.StackCopy.GrowBulk.after] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``ISA.X86.StackCopy.callCopyAt, ``ISA.X86.StackCopy.resumeCopyAt,
          ``ISA.X86.Memmove.invoke, ``ISA.X86.Memmove.arrives, ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} missing transitive edge to {part}"
    if n == ``ISA.X86.StackCopy.relocate then
      for part in [``ISA.X86.StackCopy.moveOne, ``ISA.X86.checked_of_decodeAt,
          ``ISA.Core.Relocated.advance] do
        unless used.contains part do throwError "{n} missing transitive edge to {part}"
    if n == ``ISA.X86.StackCopy.relocateGrowth then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.X86.StackCopy.filledGrowth, ``ISA.X86.StackCopy.beginMove,
          ``ISA.X86.StackCopy.relocate] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
    if n == ``ISA.X86.StackCopy.releaseOld then
      for part in [``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} missing transitive edge to {part}"
    if n == ``ISA.X86.StackCopy.installMoved then
      for part in [``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} missing transitive edge to {part}"
    if n == ``ISA.X86.StackCopy.resumeDelete then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.X86.StackCopy.releaseOld] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``ISA.X86.GetOp.Resumes] do
        unless used.contains part do throwError "{n} missing transitive edge to {part}"
    if n == ``ISA.X86.StackCopy.returns_moved then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.X86.StackCopy.resumeDelete, ``ISA.X86.StackCopy.installMoved,
          ``ISA.X86.StackCopy.cleanup] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``ISA.X86.checked_of_decodeAt, ``ISA.X86.returns_block] do
        unless used.contains part do throwError "{n} missing transitive edge to {part}"
    if n == ``ISA.X86.StackCopy.toRelease then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.X86.Eval.Payload.requestGrowth, ``ISA.X86.StackCopy.fromRequest] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``ISA.X86.StackCopy.startFull, ``ISA.X86.StackCopy.requestFull,
          ``ISA.X86.StackCopy.requestDataAt, ``ISA.X86.StackCopy.moveOne] do
        unless used.contains part do throwError "{n} missing transitive edge to {part}"
    if n == ``ISA.X86.StackCopy.returns_relocated then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.X86.StackCopy.returns_moved, ``ISA.X86.StackCopy.releaseSpans] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``ISA.X86.StackCopy.cleanup] do
        unless used.contains part do throwError "{n} missing transitive edge to {part}"
    if n == ``ISA.X86.StackCopy.returns_growth then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.X86.StackCopy.toRelease, ``ISA.X86.StackCopy.releaseSpans,
          ``ISA.X86.StackCopy.returns_relocated] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``ISA.X86.StackCopy.startFull, ``ISA.X86.StackCopy.requestFull,
          ``ISA.X86.StackCopy.allocateGrowth, ``ISA.X86.StackCopy.requestDataAt,
          ``ISA.X86.StackCopy.copyGrowth, ``ISA.X86.StackCopy.inlineByteAt,
          ``ISA.X86.StackCopy.bulkCopyAt, ``ISA.X86.StackCopy.relocateGrowth,
          ``ISA.X86.StackCopy.moveOne, ``ISA.Core.Relocated.advance,
          ``ISA.X86.Memmove.invoke, ``ISA.X86.StackCopy.releaseOld,
          ``ISA.X86.StackCopy.installMoved, ``ISA.X86.StackCopy.cleanup,
          ``ISA.X86.GetOp.Resumes, ``ISA.X86.checked_of_decodeAt, ``ISA.X86.returns_block] do
        unless used.contains part do throwError "{n} missing transitive edge to {part}"
    if n == ``ISA.X86.StackCopy.fromRequest then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.X86.StackCopy.allocateGrowth, ``ISA.X86.StackCopy.copyGrowth,
          ``ISA.X86.StackCopy.relocateGrowth] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``ISA.X86.StackCopy.requestDataAt, ``ISA.X86.StackCopy.inlineByteAt,
          ``ISA.X86.StackCopy.bulkCopyAt, ``ISA.X86.StackCopy.beginMove,
          ``ISA.X86.StackCopy.moveOne, ``ISA.X86.Memmove.invoke, ``ISA.X86.checked_of_decodeAt,
          ``ISA.Core.Relocated.advance] do
        unless used.contains part do throwError "{n} missing transitive edge to {part}"
    if n == ``ISA.X86.StackCopy.returns_payload then
      for part in [``ISA.X86.StackCopy.start, ``ISA.X86.StackCopy.request,
          ``ISA.X86.StackCopy.requestHeader, ``ISA.X86.StackCopy.allocateHeader,
          ``ISA.X86.StackCopy.requestData, ``ISA.X86.StackCopy.allocate,
          ``ISA.X86.StackCopy.prepareData, ``ISA.X86.StackCopy.inlineByte,
          ``ISA.X86.StackCopy.Bulk.after, ``ISA.X86.StackCopy.callCopyAt,
          ``ISA.X86.Memmove.arrives, ``ISA.X86.Memmove.invoke, ``ISA.X86.StackCopy.resumeCopyAt,
          ``ISA.X86.StackCopy.bulkCopy, ``ISA.X86.StackCopy.bulkCopyAt,
          ``ISA.X86.StackCopy.copyPayload,
          ``ISA.X86.StackCopy.publish, ``ISA.X86.StackCopy.filled,
          ``ISA.X86.StackCopy.returns_copied, ``ISA.X86.StackCopy.cleanup,
          ``ISA.X86.checked_of_decodeAt, ``ISA.X86.returns_block] do
        unless used.contains part do throwError "{n} does not include {part}"
      if used.contains ``ISA.X86.StackCopy.returns_first then
        throwError "{n} unexpectedly uses the empty item"
    if n == ``ISA.X86.StackCopy.returns_first then
      for part in [``ISA.X86.StackCopy.start, ``ISA.X86.StackCopy.request,
          ``ISA.X86.StackCopy.insert, ``ISA.X86.StackCopy.cleanup,
          ``ISA.X86.returns_block, ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.VerifyWitness.agrees then
      for part in [``ISA.X86.VerifyWitness.positiveEntry, ``ISA.X86.VerifyWitness.ordered,
          ``ISA.X86.VerifyWitness.context, ``ISA.X86.VerifyWitness.locking,
          ``ISA.X86.VerifyWitness.push, ``ISA.X86.VerifyWitness.suffix,
          ``ISA.X86.VerifyWitness.allocations, ``ISA.X86.VerifyWitness.releases,
          ``ISA.X86.VerifyWitness.pointers, ``ISA.X86.VerifyWitness.buffer,
          ``ISA.X86.VerifyWitness.header, ``ISA.X86.VerifyWitness.heap,
          ``ISA.RV64.EngineWitness.Segment.mapped, ``ISA.RV64.EngineWitness.Segment.installed,
          ``ISA.Spend.PositiveExample.selected, ``ISA.Spend.PositiveExample.spent,
          ``ISA.Spend.PositiveExample.ordered, ``ISA.X86.Verify.returns_positive,
          ``ISA.X86.Eval.Numeric.returns_positive, ``ISA.X86.checked_arrives_block,
          ``ISA.X86.returns_block] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Verify.SequencePool.Dup.agrees then
      for part in [``ISA.X86.Verify.SequencePool.Dup.prepared,
          ``ISA.X86.Verify.SequencePool.Supply.delete,
          ``ISA.X86.Verify.SequencePool.Supply.moved, ``ISA.X86.Verify.SequencePool.readAt,
          ``ISA.X86.Verify.SequencePool.duplicateAt, ``ISA.X86.Verify.SequencePool.headerAt,
          ``ISA.X86.Verify.SequencePool.payloadAt, ``ISA.X86.Verify.SequencePool.library,
          ``ISA.X86.Verify.SequencePool.readerRelease,
          ``ISA.X86.Verify.SequencePool.arrayRelease,
          ``ISA.X86.Verify.SequencePool.stackReleases, ``ISA.X86.Verify.SequencePool.fullAt,
          ``ISA.X86.Verify.SequencePool.Split.inherited, ``ISA.Core.SplitScript.frame,
          ``ISA.Core.SplitScript.scripts] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.Verify.returns_dup || n == ``ISA.X86.Verify.SequencePool.Dup.agrees then
      for part in [``ISA.Spend.scriptCheck_dup, ``ISA.Spend.eval_dup,
          ``ISA.X86.Verify.reachSplitPush, ``ISA.X86.Eval.Payload.returns_single,
          ``ISA.X86.Eval.Dup.enter, ``ISA.X86.Eval.Dup.handlerToDepth,
          ``ISA.X86.Eval.Dup.returns_dup, ``ISA.X86.Eval.returns_balanced,
          ``ISA.X86.Verify.SplitReady.finishPair, ``ISA.X86.Verify.SplitCall.disabled,
          ``ISA.X86.Verify.MainStack.test, ``ISA.X86.Verify.topItem,
          ``ISA.X86.Verify.finishPlainChoice, ``ISA.X86.Verify.routeFalse,
          ``ISA.X86.Verify.clearProgram, ``ISA.X86.Verify.selectP2SH, ``ISA.X86.Verify.plain,
          ``ISA.X86.Verify.publish, ``ISA.X86.Verify.returnStackDecision,
          ``ISA.X86.Verify.finishStack, ``ISA.X86.Verify.Pending.first,
          ``ISA.X86.Verify.Pending.release, ``ISA.X86.Verify.Pending.finish,
          ``ISA.X86.Verify.finishStackArray, ``ISA.X86.Verify.DupRuntime.returned,
          ``ISA.X86.Verify.SplitReady.duplicate, ``ISA.X86.Eval.Dup.grow,
          ``ISA.X86.StackCopy.returns_growth, ``ISA.X86.Verify.LockPair.main,
          ``ISA.X86.Verify.LockPair.test, ``ISA.X86.checked_of_decodeAt,
          ``ISA.X86.returns_block] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.Verify.returns_dup || n == ``ISA.X86.Verify.SequencePool.Dup.agrees then
      for part in [``ISA.Spend.scriptCheck_splitPush, ``ISA.X86.Verify.returns_splitPush,
          ``ISA.X86.Eval.Payload.Split.returns_full] do
        if used.contains part then throwError "{n} unexpectedly uses {part}"
    if n == ``ISA.X86.Verify.SequencePool.Dup.agrees then
      for part in [``ISA.X86.Verify.SequencePool.Dup.allocatorAt,
          ``ISA.Core.SequencePool.reader_fresh, ``ISA.X86.Verify.SequencePool.duplicateAt,
          ``ISA.X86.Verify.SequencePool.Dup.growthAt,
          ``ISA.X86.Verify.SequencePool.Dup.prepared, ``ISA.X86.Verify.SequencePool.fullAt] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.Eval.Dup.route then
      for part in [``ISA.X86.Eval.countActive, ``ISA.X86.Eval.jumpWithOpcode,
          ``ISA.dispatch_offset] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.Verify.SequencePool.KeyHash.existsBoundSigCall then
      for part in [``ISA.X86.Verify.SequencePool.KeyHash.reachBoundSigCall,
          ``ISA.X86.Verify.SequencePool.KeyHash.ComparedThrough.witness,
          ``ISA.X86.Verify.SequencePool.KeyHash.reachSigCall,
          ``ISA.X86.Verify.SequencePool.KeyHash.AtCheckSig.invoke,
          ``ISA.X86.Verify.SequencePool.KeyHash.AtSigCall.bind,
          ``ISA.X86.Verify.SequencePool.KeyHash.AtCompare.possible,
          ``ISA.X86.Verify.SequencePool.KeyHash.Source.program,
          ``ISA.X86.Verify.SequencePool.KeyHash.Writing.inputs,
          ``ISA.X86.Verify.SequencePool.KeyHash.HashComplete.inputs,
          ``ISA.X86.Verify.SequencePool.KeyHash.AtCheckSig.inputs,
          ``ISA.X86.Verify.SequencePool.KeyHash.AtEqualVerify.inputs,
          ``ISA.X86.Eval.versionSlots, ``ISA.X86.Eval.beginLoop,
          ``ISA.X86.Eval.firstIterationCounters, ``ISA.X86.Eval.firstTokenCount,
          ``ISA.X86.Eval.Dup.enterPrefix, ``ISA.X86.Verify.LockStack.dup,
          ``ISA.X86.Verify.DupPrefix.copyKey, ``ISA.X86.Eval.CheckSig.arguments,
          ``ISA.Core.Memcmp.Response.possible, ``ISA.X86.checked_arrives_block,
          ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.Verify.SequencePool.KeyHash.reachSigCall then
      for part in [``ISA.X86.Verify.SequencePool.KeyHash.reachCheckSig,
          ``ISA.X86.Verify.SequencePool.KeyHash.passComparison,
          ``ISA.X86.Verify.SequencePool.KeyHash.compareCommitment,
          ``ISA.X86.Verify.SequencePool.KeyHash.AtCheckSig.invoke,
          ``ISA.X86.Verify.SequencePool.KeyHash.Source.checkSigCode,
          ``ISA.X86.Eval.CheckSig.locate, ``ISA.X86.Eval.CheckSig.prepare,
          ``ISA.X86.Eval.CheckSig.invoke, ``ISA.X86.Eval.CheckSig.arguments,
          ``ISA.EvalImages.coreAMD64EvalCheckSig, ``ISA.EvalImages.coreAMD64EvalCheckSigBase,
          ``ISA.X86.Eval.Dup.routeWithReader, ``ISA.Core.Memcmp.Response.zero,
          ``ISA.X86.checked_arrives_block, ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.Verify.SequencePool.KeyHash.reachCheckSig then
      for part in [``ISA.X86.Verify.SequencePool.KeyHash.passComparison,
          ``ISA.X86.Verify.SequencePool.KeyHash.placeBoolean,
          ``ISA.X86.Verify.SequencePool.KeyHash.afterOperands,
          ``ISA.X86.Verify.SequencePool.KeyHash.compareCommitment,
          ``ISA.X86.Verify.SequencePool.KeyHash.SigReady.dispatch, ``ISA.X86.Eval.Equal.popStack,
          ``ISA.X86.Eval.Equal.popLimit, ``ISA.X86.Eval.Reader.enterWith,
          ``ISA.X86.Eval.Payload.SecondCall.read, ``ISA.X86.GetOp.checked_vector,
          ``ISA.X86.Eval.Dup.routeWithReader, ``ISA.X86.Eval.countActive,
          ``ISA.X86.Eval.jumpWithOpcode, ``ISA.Core.Memcmp.Response.zero,
          ``ISA.X86.checked_arrives_block, ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.Verify.SequencePool.KeyHash.passComparison then
      for part in [``ISA.X86.Verify.SequencePool.KeyHash.placeBoolean,
          ``ISA.X86.Verify.SequencePool.KeyHash.selectWithCaller,
          ``ISA.X86.Verify.SequencePool.KeyHash.afterOperands,
          ``ISA.X86.Verify.SequencePool.KeyHash.compareCommitment,
          ``ISA.X86.Verify.SequencePool.KeyHash.BooleanResult.choose,
          ``ISA.X86.Verify.SequencePool.KeyHash.Source.globals, ``ISA.X86.Eval.Equal.popCall,
          ``ISA.X86.Eval.Equal.popSave, ``ISA.X86.Eval.Equal.popEnd,
          ``ISA.X86.Eval.Equal.popDelete, ``ISA.X86.Eval.Equal.popResume,
          ``ISA.X86.Eval.Equal.popLimit, ``ISA.X86.Verify.SequencePool.deleteAt,
          ``ISA.X86.Verify.SequencePool.respond, ``ISA.Core.Memcmp.Response.zero,
          ``ISA.X86.checked_of_decodeAt, ``ISA.X86.checked_arrives_block] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.Verify.SequencePool.KeyHash.reject then
      for part in [``ISA.Spend.scriptCheck_keyHashReject,
          ``ISA.X86.Verify.SequencePool.KeyHash.failComparison,
          ``ISA.X86.Verify.SequencePool.KeyHash.placeBoolean,
          ``ISA.X86.Verify.SequencePool.KeyHash.compareCommitment,
          ``ISA.X86.Verify.SequencePool.KeyHash.afterOperands,
          ``ISA.X86.Verify.SequencePool.KeyHash.BooleanResult.release,
          ``ISA.X86.Verify.routeFailure, ``ISA.X86.Verify.releaseAt,
          ``ISA.X86.Verify.Cleanup.advanceSlot, ``ISA.X86.Verify.finishStackArray,
          ``ISA.X86.Verify.SequencePool.deleteAt, ``ISA.X86.Verify.SequencePool.respond,
          ``ISA.X86.Eval.retireAfter, ``ISA.Core.Memcmp.Response.zero,
          ``ISA.X86.checked_of_decodeAt, ``ISA.X86.checked_arrives_block] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.Verify.SequencePool.KeyHash.failComparison then
      for part in [``ISA.X86.Verify.SequencePool.KeyHash.placeBoolean,
          ``ISA.X86.Verify.SequencePool.KeyHash.prepareBoolean,
          ``ISA.X86.Verify.SequencePool.KeyHash.selectWithCaller,
          ``ISA.X86.Verify.SequencePool.KeyHash.afterOperands,
          ``ISA.X86.Verify.SequencePool.KeyHash.compareCommitment,
          ``ISA.X86.Verify.SequencePool.KeyHash.BooleanResult.mismatch,
          ``ISA.X86.Verify.SequencePool.KeyHash.BooleanResult.release,
          ``ISA.X86.Eval.Equal.branch, ``ISA.X86.Eval.Equal.mismatch,
          ``ISA.X86.Eval.Payload.Excess.call, ``ISA.X86.Verify.SequencePool.deleteAt,
          ``ISA.X86.Verify.SequencePool.respond, ``ISA.X86.Eval.retireAfter,
          ``ISA.Core.Memcmp.Response.zero, ``ISA.X86.checked_of_decodeAt,
          ``ISA.X86.checked_arrives_block] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.Verify.SequencePool.KeyHash.placeBoolean then
      for part in [``ISA.X86.Verify.SequencePool.KeyHash.prepareBoolean,
          ``ISA.X86.Verify.SequencePool.KeyHash.selectWithCaller,
          ``ISA.X86.Verify.SequencePool.KeyHash.afterOperands,
          ``ISA.X86.Verify.SequencePool.KeyHash.compareCommitment,
          ``ISA.X86.Verify.SequencePool.KeyHash.BooleanRequest.prepare,
          ``ISA.X86.Eval.Equal.selectVector, ``ISA.X86.Eval.Equal.sizeSlot,
          ``ISA.X86.Eval.Equal.prepareSlot, ``ISA.X86.Eval.Equal.inlineCopy,
          ``ISA.X86.Eval.Equal.publish, ``ISA.X86.Verify.SequencePool.booleanAt,
          ``ISA.X86.Verify.SequencePool.respond, ``ISA.Core.Memcmp.Response.zero,
          ``ISA.X86.checked_of_decodeAt, ``ISA.X86.checked_arrives_block] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.Verify.SequencePool.KeyHash.prepareBoolean then
      for part in [``ISA.X86.Verify.SequencePool.KeyHash.selectWithCaller,
          ``ISA.X86.Verify.SequencePool.KeyHash.selectBoolean,
          ``ISA.X86.Verify.SequencePool.KeyHash.afterOperands,
          ``ISA.X86.Verify.SequencePool.KeyHash.compareCommitment,
          ``ISA.X86.Verify.SequencePool.KeyHash.Compared.popDigest,
          ``ISA.X86.Verify.SequencePool.KeyHash.Selected.request,
          ``ISA.X86.Verify.SequencePool.KeyHash.BooleanRequest.prepare,
          ``ISA.X86.Eval.Equal.selectVector, ``ISA.X86.Eval.Equal.sizeSlot,
          ``ISA.X86.Eval.Equal.pickup, ``ISA.X86.Verify.SequencePool.booleanAt,
          ``ISA.X86.Verify.SequencePool.respond, ``ISA.TokenizerImages.coreAMD64OperatorNew,
          ``ISA.X86.checked_of_decodeAt, ``ISA.X86.checked_arrives_block] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.Verify.SequencePool.KeyHash.selectWithCaller then
      for part in [``ISA.X86.Verify.SequencePool.KeyHash.selectBoolean,
          ``ISA.X86.Verify.SequencePool.KeyHash.afterOperands,
          ``ISA.X86.Verify.SequencePool.KeyHash.compareCommitment,
          ``ISA.X86.Verify.SequencePool.KeyHash.ComparedThrough.caller,
          ``ISA.X86.Verify.SequencePool.KeyHash.Writing.caller,
          ``ISA.X86.Verify.SequencePool.KeyHash.HashComplete.callerReads,
          ``ISA.X86.Verify.SequencePool.KeyHash.AtEqualVerify.caller,
          ``ISA.X86.Verify.SequencePool.KeyHash.ReleasedOperands.caller,
          ``ISA.Core.Memcmp.Response.zero, ``ISA.X86.Eval.Equal.selectVector,
          ``ISA.X86.Eval.Equal.popLiteral, ``ISA.X86.Eval.Equal.popDigest,
          ``ISA.X86.checked_of_decodeAt, ``ISA.X86.checked_arrives_block] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.Verify.SequencePool.KeyHash.selectBoolean then
      for part in [``ISA.X86.Verify.SequencePool.KeyHash.afterOperands,
          ``ISA.X86.Verify.SequencePool.KeyHash.Compared.released,
          ``ISA.X86.Verify.SequencePool.KeyHash.compareCommitment,
          ``ISA.X86.Verify.SequencePool.KeyHash.CompareReply.zero,
          ``ISA.X86.Verify.SequencePool.KeyHash.Source.globals,
          ``ISA.X86.Verify.SequencePool.KeyHash.booleanData, ``ISA.Core.Memcmp.Response.zero,
          ``ISA.X86.Eval.Equal.selectVector, ``ISA.EvalImages.coreAMD64EvalScript,
          ``ISA.EvalImages.coreAMD64PopStack, ``ISA.EvalImages.coreAMD64TrueVector,
          ``ISA.EvalImages.coreAMD64FalseVector, ``ISA.X86.Verify.SequencePool.truthByte,
          ``ISA.X86.checked_of_decodeAt, ``ISA.X86.checked_arrives_block] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.Verify.SequencePool.KeyHash.afterOperands then
      for part in [``ISA.X86.Verify.SequencePool.KeyHash.compareCommitment,
          ``ISA.X86.Verify.SequencePool.KeyHash.reachCompare,
          ``ISA.X86.Verify.SequencePool.KeyHash.AtCompare.test,
          ``ISA.X86.Verify.SequencePool.KeyHash.CompareReply.zero,
          ``ISA.X86.Verify.SequencePool.KeyHash.Compared.released,
          ``ISA.X86.Verify.SequencePool.KeyHash.releaseOperand,
          ``ISA.X86.Verify.SequencePool.KeyHash.ComparedReads.after,
          ``ISA.X86.Verify.SequencePool.KeyHash.Source.loaded,
          ``ISA.X86.Verify.SequencePool.KeyHash.popStack,
          ``ISA.X86.Verify.SequencePool.KeyHash.popReader, ``ISA.Core.Memcmp.Response.zero,
          ``ISA.X86.Eval.Equal.popLiteral, ``ISA.X86.Eval.Equal.popDigest,
          ``ISA.X86.Verify.SequencePool.deleteAt, ``ISA.EvalImages.coreAMD64EvalScript,
          ``ISA.TokenizerImages.coreAMD64SizedDelete, ``ISA.X86.checked_of_decodeAt,
          ``ISA.X86.checked_arrives_block] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.Verify.SequencePool.KeyHash.compareCommitment then
      for part in [``ISA.X86.Verify.SequencePool.KeyHash.reachEqualVerify,
          ``ISA.X86.Verify.SequencePool.KeyHash.AtEqualVerify.request,
          ``ISA.X86.Eval.Equal.request, ``ISA.X86.Eval.Equal.throughStub,
          ``ISA.X86.Verify.SequencePool.KeyHash.CompareReply.zero,
          ``ISA.Core.Memcmp.Response.zero,
          ``ISA.X86.Verify.SequencePool.KeyHash.compareReturn,
          ``ISA.X86.Verify.SequencePool.KeyHash.hashReturn,
          ``ISA.X86.Verify.SequencePool.KeyHash.scratchFrame,
          ``ISA.X86.Verify.SequencePool.KeyHash.AtCompare.test, ``ISA.X86.Eval.Equal.test,
          ``ISA.EvalImages.coreAMD64EvalScript, ``ISA.X86.CheckedTrace.direction,
          ``ISA.X86.firstDecode_bounded, ``ISA.X86.execute_slot,
          ``ISA.X86.decodeExact_bounded, ``ISA.X86.checked_of_decodeAt,
          ``ISA.X86.checked_arrives_block] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.Verify.SequencePool.KeyHash.reachCompare then
      for part in [``ISA.X86.Verify.SequencePool.KeyHash.pushCommitment,
          ``ISA.X86.Verify.SequencePool.KeyHash.stackHash,
          ``ISA.X86.Verify.SequencePool.KeyHash.Source.comparison, ``ISA.X86.Eval.Equal.route,
          ``ISA.X86.Eval.Equal.mask, ``ISA.X86.Instruction.btReg,
          ``ISA.X86.Eval.Equal.request, ``ISA.X86.Eval.Equal.throughStub,
          ``ISA.EvalImages.coreAMD64EvalScript, ``ISA.SpendImages.coreAMD64MemcmpPLT,
          ``ISA.SpendImages.coreAMD64MemcmpSlot, ``ISA.Core.Memcmp.Response.zero,
          ``ISA.Core.Memcmp.reads, ``ISA.X86.checked_of_decodeAt,
          ``ISA.X86.checked_arrives_block] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.Verify.SequencePool.KeyHash.reachEqualVerify then
      for part in [``ISA.X86.Verify.SequencePool.KeyHash.readCommitment,
          ``ISA.X86.Verify.SequencePool.KeyHash.stackHash,
          ``ISA.X86.Verify.SequencePool.KeyHash.copyResult, ``ISA.Core.Sha.Buffered.digest,
          ``ISA.Core.Ripemd.Buffered.digest, ``BtcLean.Hash160.hash160,
          ``ISA.EvalImages.coreAMD64EvalScript, ``ISA.EvalImages.coreAMD64EvalDispatch,
          ``ISA.TokenizerImages.coreAMD64GetOp, ``ISA.X86.GetOp.checked_vector,
          ``ISA.X86.Eval.Payload.SecondCall.read, ``ISA.X86.checked_of_decodeAt,
          ``ISA.X86.checked_arrives_block, ``ISA.X86.Verify.SequencePool.respond,
          ``ISA.X86.Eval.Payload.sparePush, ``ISA.X86.Eval.Payload.SpareReady.check,
          ``ISA.X86.Eval.chargeCounted, ``ISA.X86.Eval.jumpWithOpcode,
          ``ISA.X86.Eval.Equal.mask, ``ISA.X86.Instruction.btReg, ``ISA.X86.Flags.tested] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.Verify.SequencePool.KeyHash.pushCommitment then
      for part in [``ISA.X86.Verify.SequencePool.KeyHash.reachCommitment,
          ``ISA.X86.Verify.SequencePool.KeyHash.stackHash,
          ``ISA.X86.Verify.SequencePool.KeyHash.copyResult,
          ``ISA.X86.Verify.SequencePool.KeyHash.LiteralPush.kept,
          ``ISA.Core.Sha.Buffered.digest, ``ISA.Core.Ripemd.Buffered.digest,
          ``BtcLean.Hash160.hash160, ``ISA.EvalImages.coreAMD64EvalScript,
          ``ISA.TokenizerImages.coreAMD64OperatorNew, ``ISA.TokenizerImages.coreAMD64GetOp,
          ``ISA.X86.GetOp.checked_vector, ``ISA.X86.checked_of_decodeAt,
          ``ISA.X86.checked_arrives_block, ``ISA.X86.Verify.SequencePool.respond,
          ``ISA.X86.Eval.Payload.sparePush, ``ISA.X86.Eval.Payload.SpareReady.check] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.Verify.SequencePool.KeyHash.readCommitment then
      for part in [``ISA.X86.Verify.SequencePool.KeyHash.stackHash,
          ``ISA.X86.Verify.SequencePool.KeyHash.hashReturned,
          ``ISA.X86.Verify.SequencePool.KeyHash.afterDrop,
          ``ISA.X86.Verify.SequencePool.KeyHash.copyResult, ``ISA.Core.Sha.Buffered.digest,
          ``ISA.Core.Ripemd.Buffered.digest, ``BtcLean.Hash160.hash160,
          ``ISA.EvalImages.coreAMD64EvalScript, ``ISA.TokenizerImages.coreAMD64OperatorNew,
          ``ISA.TokenizerImages.coreAMD64GetOp, ``ISA.X86.Eval.Reader.enter,
          ``ISA.X86.GetOp.checked_vector, ``ISA.X86.checked_of_decodeAt,
          ``ISA.X86.checked_arrives_block, ``ISA.X86.Verify.SequencePool.respond] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.Verify.SequencePool.KeyHash.stackHash then
      for part in [``ISA.X86.Verify.SequencePool.KeyHash.reach,
          ``ISA.X86.Verify.SequencePool.KeyHash.duplicate,
          ``ISA.X86.Verify.SequencePool.KeyHash.enterHash,
          ``ISA.X86.Verify.SequencePool.KeyHash.hashReturned,
          ``ISA.X86.Verify.SequencePool.KeyHash.afterDrop,
          ``ISA.X86.Verify.SequencePool.KeyHash.copyResult,
          ``ISA.X86.Verify.SequencePool.KeyHash.AtTransfer.moveHash,
          ``ISA.X86.Verify.SequencePool.KeyHash.Removed.allocate,
          ``ISA.X86.Verify.SequencePool.KeyHash.Writing.drop, ``ISA.X86.Eval.Hash.pop,
          ``ISA.X86.Eval.Hash.reserve, ``ISA.X86.Eval.Hash.transfer,
          ``ISA.Core.Sha.Buffered.digest, ``ISA.Core.Ripemd.Buffered.digest,
          ``BtcLean.Hash160.hash160, ``ISA.EvalImages.coreAMD64EvalScript,
          ``ISA.TokenizerImages.coreAMD64OperatorNew,
          ``ISA.TokenizerImages.coreAMD64SizedDelete, ``ISA.X86.Memmove.arrives,
          ``ISA.X86.checked_of_decodeAt, ``ISA.X86.checked_arrives_block,
          ``ISA.X86.Verify.SequencePool.respond, ``ISA.X86.Verify.SequencePool.copy] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.Verify.SequencePool.KeyHash.copyResult then
      for part in [``ISA.X86.Verify.SequencePool.KeyHash.dropCopy,
          ``ISA.X86.Verify.SequencePool.KeyHash.hashReturned,
          ``ISA.X86.Verify.SequencePool.KeyHash.Writing.pool,
          ``ISA.X86.Verify.SequencePool.KeyHash.Writing.drop,
          ``ISA.X86.Verify.SequencePool.KeyHash.Hashed.pop, ``ISA.X86.Eval.Hash.pop,
          ``ISA.Core.SequencePool.Earlier.reserve, ``ISA.Core.SequencePool.Reserved.array,
          ``ISA.Core.SequencePool.Reserved.payloadFresh, ``BtcLean.Hash160.hash160,
          ``ISA.EvalImages.coreAMD64EvalScript, ``ISA.TokenizerImages.coreAMD64OperatorNew,
          ``ISA.TokenizerImages.coreAMD64SizedDelete, ``ISA.X86.Memmove.arrives,
          ``ISA.X86.checked_of_decodeAt, ``ISA.X86.checked_arrives_block,
          ``ISA.X86.Verify.SequencePool.respond, ``ISA.X86.Verify.SequencePool.copy] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.Verify.SequencePool.KeyHash.afterDrop then
      for part in [``ISA.X86.Verify.SequencePool.KeyHash.hashReturned,
          ``ISA.X86.Verify.SequencePool.KeyHash.enterHash,
          ``ISA.X86.Verify.SequencePool.KeyHash.duplicate,
          ``ISA.X86.Verify.SequencePool.KeyHash.callSha,
          ``ISA.X86.Verify.SequencePool.KeyHash.writeSha,
          ``ISA.X86.Verify.SequencePool.KeyHash.callRipemd,
          ``ISA.X86.Verify.SequencePool.KeyHash.ripemdFinishReply,
          ``ISA.Core.Sha.Buffered.digest, ``ISA.Core.Ripemd.Buffered.digest,
          ``BtcLean.Hash160.hash160, ``ISA.EvalImages.coreAMD64EvalScript,
          ``ISA.TokenizerImages.coreAMD64SizedDelete, ``ISA.X86.checked_of_decodeAt,
          ``ISA.X86.checked_arrives_block, ``ISA.X86.Verify.SequencePool.respond] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.Verify.SequencePool.KeyHash.hashReturned then
      for part in [``ISA.X86.Verify.SequencePool.KeyHash.reach,
          ``ISA.X86.Verify.SequencePool.KeyHash.duplicate,
          ``ISA.X86.Verify.SequencePool.KeyHash.enterHash,
          ``ISA.X86.Verify.SequencePool.KeyHash.callSha,
          ``ISA.X86.Verify.SequencePool.KeyHash.writeSha,
          ``ISA.X86.Verify.SequencePool.KeyHash.Writing.initial,
          ``ISA.X86.Eval.Hash.returns_ctor, ``ISA.X86.Eval.Hash.invokeWrite,
          ``ISA.X86.Eval.Hash.invokeFinalize, ``ISA.X86.Eval.Hash.invokeRipemd,
          ``ISA.X86.Verify.SequencePool.KeyHash.writeReply,
          ``ISA.X86.Verify.SequencePool.KeyHash.finalizeReply,
          ``ISA.X86.Verify.SequencePool.KeyHash.scratchFrame, ``ISA.Core.Sha.written,
          ``ISA.Core.Sha.Buffered.digest, ``ISA.Core.Sha.rounds_append, ``ISA.Core.Sha.resume,
          ``BtcLean.Sha256.sha256, ``BtcLean.Sha256.sha256State,
          ``ISA.EvalImages.coreAMD64Sha256Write, ``ISA.EvalImages.coreAMD64Sha256Finalize,
          ``ISA.EvalImages.coreAMD64Ripemd160Ctor, ``ISA.X86.checked_of_decodeAt,
          ``ISA.X86.checked_arrives_block, ``ISA.X86.returns_block,
          ``ISA.X86.Eval.Hash.readHalves, ``ISA.X86.Eval.Hash.returns_ripemd,
          ``ISA.X86.Eval.Hash.ripemdInitial, ``ISA.X86.Eval.Hash.invokeRipemdWrite,
          ``ISA.X86.Eval.Hash.invokeRipemdFinish, ``ISA.EvalImages.coreAMD64Ripemd160IV,
          ``ISA.EvalImages.coreAMD64Ripemd160Write,
          ``ISA.EvalImages.coreAMD64Ripemd160Finalize, ``ISA.Core.Ripemd.written,
          ``ISA.Core.Ripemd.Buffered.digest, ``ISA.Core.Ripemd.Buffered.input,
          ``ISA.Core.Ripemd.finalizeRead, ``BtcLean.Ripemd160.initialHash,
          ``BtcLean.Ripemd160.ripemd160, ``BtcLean.Hash160.hash160] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.Verify.SequencePool.KeyHash.callRipemd then
      for part in [``ISA.X86.Verify.SequencePool.KeyHash.reach,
          ``ISA.X86.Verify.SequencePool.KeyHash.duplicate,
          ``ISA.X86.Verify.SequencePool.KeyHash.enterHash,
          ``ISA.X86.Verify.SequencePool.KeyHash.callSha,
          ``ISA.X86.Verify.SequencePool.KeyHash.writeSha,
          ``ISA.X86.Verify.SequencePool.KeyHash.Writing.initial,
          ``ISA.X86.Eval.Hash.returns_ctor, ``ISA.X86.Eval.Hash.invokeWrite,
          ``ISA.X86.Eval.Hash.invokeFinalize, ``ISA.X86.Eval.Hash.invokeRipemd,
          ``ISA.X86.Verify.SequencePool.KeyHash.writeReply,
          ``ISA.X86.Verify.SequencePool.KeyHash.finalizeReply,
          ``ISA.X86.Verify.SequencePool.KeyHash.scratchFrame, ``ISA.Core.Sha.written,
          ``ISA.Core.Sha.Buffered.digest, ``ISA.Core.Sha.rounds_append, ``ISA.Core.Sha.resume,
          ``BtcLean.Sha256.sha256, ``BtcLean.Sha256.sha256State,
          ``ISA.EvalImages.coreAMD64Sha256Write, ``ISA.EvalImages.coreAMD64Sha256Finalize,
          ``ISA.EvalImages.coreAMD64Ripemd160Ctor, ``ISA.X86.checked_of_decodeAt,
          ``ISA.X86.checked_arrives_block, ``ISA.X86.returns_block] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.Verify.SequencePool.KeyHash.writeSha then
      for part in [``ISA.X86.Verify.SequencePool.KeyHash.reach,
          ``ISA.X86.Verify.SequencePool.KeyHash.duplicate,
          ``ISA.X86.Verify.SequencePool.KeyHash.enterHash,
          ``ISA.X86.Verify.SequencePool.KeyHash.acquire,
          ``ISA.X86.Verify.SequencePool.KeyHash.callSha,
          ``ISA.X86.Verify.SequencePool.KeyHash.ShaCall.constants,
          ``ISA.X86.Verify.SequencePool.KeyHash.ShaCall.construct,
          ``ISA.X86.Eval.Hash.returns_ctor, ``ISA.X86.Eval.Hash.initialWords,
          ``ISA.X86.Eval.Hash.ivPair, ``ISA.X86.Eval.Hash.initialAt,
          ``ISA.X86.Eval.Hash.invokeWrite, ``ISA.X86.Eval.Hash.writeCode_eq,
          ``ISA.X86.Verify.SequencePool.KeyHash.WriteAt.input, ``ISA.Core.ScriptRange.after,
          ``ISA.X86.Verify.MainStack.shaInput, ``ISA.X86.VerifyWitness.resume_direction,
          ``ISA.X86.repeatWord_read, ``ISA.EvalImages.coreAMD64Sha256Ctor,
          ``ISA.EvalImages.coreAMD64Sha256IV, ``ISA.EvalImages.coreAMD64Sha256Write,
          ``BtcLean.Sha256.initialHash, ``ISA.X86.checked_arrives_block,
          ``ISA.X86.checked_of_decodeAt, ``ISA.X86.returns_block] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.Verify.SequencePool.KeyHash.callSha then
      for part in [``ISA.X86.Verify.SequencePool.KeyHash.reach,
          ``ISA.X86.Verify.SequencePool.KeyHash.duplicate,
          ``ISA.X86.Verify.SequencePool.KeyHash.enterHash,
          ``ISA.X86.Verify.SequencePool.KeyHash.acquire,
          ``ISA.X86.Verify.SequencePool.KeyHash.beginSha,
          ``ISA.X86.Verify.SequencePool.KeyHash.ShaPrefix.invoke,
          ``ISA.X86.Verify.SequencePool.KeyHash.HashText.initial,
          ``ISA.X86.Verify.SequencePool.KeyHash.direction,
          ``ISA.X86.VerifyWitness.resume_direction, ``ISA.X86.Eval.Hash.prepare,
          ``ISA.X86.Eval.Hash.invoke, ``ISA.X86.Eval.Hash.callCode_eq,
          ``ISA.X86.Eval.Hash.Ready.constructor, ``ISA.X86.Eval.Hash.Constructor.readAt,
          ``ISA.X86.Eval.Hash.Constructor.zeros, ``ISA.X86.repeatWord_read,
          ``ISA.X86.repeatWord_outside, ``ISA.Core.ScriptRange.after,
          ``ISA.Core.Output.Header.after, ``ISA.X86.StackCopy.returns_growth,
          ``ISA.X86.checked_arrives_block, ``ISA.X86.checked_of_decodeAt,
          ``ISA.X86.returns_block] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.Verify.SequencePool.KeyHash.beginSha then
      for part in [``ISA.X86.Verify.SequencePool.KeyHash.reach,
          ``ISA.X86.Verify.SequencePool.KeyHash.duplicate,
          ``ISA.X86.Verify.SequencePool.KeyHash.enterHash, ``ISA.X86.Eval.Dup.handlerItems,
          ``ISA.X86.StackCopy.returns_growth, ``ISA.X86.Eval.Hash.enter,
          ``ISA.X86.Eval.jumpWithOpcode, ``ISA.X86.Eval.Hash.request,
          ``ISA.X86.Eval.Hash.Entered.call, ``ISA.X86.Verify.SequencePool.digestAt,
          ``ISA.Core.SequencePool.reader_fresh, ``ISA.X86.Verify.SequencePool.Supply.grew,
          ``ISA.X86.Eval.Hash.fill, ``ISA.X86.Eval.Hash.publish, ``ISA.X86.Eval.Hash.header,
          ``ISA.X86.Eval.Hash.zero, ``ISA.X86.Eval.Hash.outside, ``ISA.Core.ScriptRange.after,
          ``ISA.X86.checked_arrives_block, ``ISA.X86.checked_of_decodeAt,
          ``ISA.X86.returns_block] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.Verify.SequencePool.KeyHash.acquire then
      for part in [``ISA.X86.Verify.SequencePool.KeyHash.reach,
          ``ISA.X86.Verify.SequencePool.KeyHash.duplicate,
          ``ISA.X86.Verify.SequencePool.KeyHash.runtime, ``ISA.X86.Verify.CopiedKey.hashEntry,
          ``ISA.X86.Eval.Dup.handlerItems, ``ISA.X86.StackCopy.returns_growth,
          ``ISA.X86.Eval.Dup.retire, ``ISA.X86.Eval.Hash.enter, ``ISA.X86.Eval.Dup.routeBy,
          ``ISA.X86.Eval.jumpWithOpcode, ``ISA.X86.Eval.Hash.request,
          ``ISA.X86.Eval.Hash.Entered.call, ``ISA.X86.Eval.Hash.Requested.readAt,
          ``ISA.Core.SequencePool.reader_fresh, ``ISA.X86.Verify.SequencePool.Supply.grew,
          ``ISA.X86.Verify.SequencePool.headerAt, ``ISA.X86.Verify.SequencePool.payloadAt,
          ``ISA.X86.Verify.SequencePool.deleteAt, ``ISA.X86.Verify.MainStack.after,
          ``ISA.X86.checked_arrives_block, ``ISA.X86.checked_of_decodeAt,
          ``ISA.X86.returns_block] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.Verify.SequencePool.KeyHash.enterHash then
      for part in [``ISA.X86.Verify.SequencePool.KeyHash.reach,
          ``ISA.X86.Verify.SequencePool.KeyHash.runtime, ``ISA.X86.Eval.Dup.enterPrefix,
          ``ISA.X86.Eval.Dup.handlerItems, ``ISA.X86.StackCopy.returns_growth,
          ``ISA.X86.Eval.Dup.retire, ``ISA.X86.Eval.Dup.depthAt, ``ISA.X86.Eval.limit,
          ``ISA.X86.Eval.advance, ``ISA.X86.Eval.readOne, ``ISA.X86.GetOp.returns_one,
          ``ISA.X86.Eval.countActive, ``ISA.X86.Eval.jumpWithOpcode,
          ``ISA.X86.Verify.MainStack.after, ``ISA.X86.checked_arrives_block,
          ``ISA.X86.checked_of_decodeAt, ``ISA.X86.returns_block, ``ISA.dispatch_offset] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.Eval.jumpIndexed then
      for part in [``ISA.dispatch_offset, ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.Verify.SequencePool.KeyHash.duplicate then
      for part in [``ISA.Spend.keyHashEncoding, ``ISA.Spend.eval_pushSequence,
          ``ISA.X86.Verify.reachDupPrefix, ``ISA.X86.Verify.unlock_sequence,
          ``ISA.X86.Verify.LockStack.dup, ``ISA.X86.Eval.Payload.returns_sequence,
          ``ISA.X86.Eval.Dup.enterPrefix, ``ISA.X86.Eval.Dup.route,
          ``ISA.X86.Eval.Dup.handlerItems, ``ISA.X86.Eval.Dup.invoke, ``ISA.X86.Eval.Dup.grow,
          ``ISA.X86.StackCopy.returns_growth, ``ISA.X86.Eval.Dup.retire,
          ``ISA.X86.Eval.Dup.depthAt, ``ISA.X86.Eval.limit,
          ``ISA.Core.StackItems.Owned.appendWithArray, ``ISA.Core.SequencePool.reader_fresh,
          ``ISA.X86.Verify.SequencePool.duplicateAt,
          ``ISA.X86.Verify.SequencePool.Dup.prepared, ``ISA.X86.Verify.SequencePool.fullAt,
          ``ISA.X86.Verify.SequencePool.headerAt, ``ISA.X86.Verify.SequencePool.payloadAt,
          ``ISA.X86.Verify.SequencePool.readerRelease, ``ISA.X86.Verify.SequencePool.deleteAt,
          ``ISA.X86.Verify.SequencePool.library, ``ISA.X86.checked_arrives_block,
          ``ISA.X86.checked_of_decodeAt, ``ISA.X86.returns_block] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.Verify.SequencePool.KeyHash.reach then
      for part in [``ISA.Core.SplitScript.scriptsInPage, ``ISA.Core.SplitScript.frame,
          ``ISA.Core.SequenceScript.readSize, ``ISA.Core.SequenceScript.script,
          ``ISA.X86.Verify.SequencePool.Split.resources,
          ``ISA.X86.Verify.SequencePool.Supply.allocations,
          ``ISA.X86.Verify.SequencePool.Supply.firstLibraryAt,
          ``ISA.X86.Verify.SequencePool.Supply.added, ``ISA.X86.Verify.SequencePool.history,
          ``ISA.X86.Verify.SequencePool.Layout.insert, ``ISA.X86.Verify.SequencePool.readAt,
          ``ISA.X86.Verify.SequencePool.headerAt, ``ISA.X86.Verify.SequencePool.payloadAt,
          ``ISA.X86.Verify.SequencePool.library, ``ISA.X86.Verify.SequencePool.readerRelease,
          ``ISA.Spend.keyHashEncoding, ``ISA.Spend.eval_pushSequence,
          ``ISA.X86.Verify.reachDupPrefix, ``ISA.X86.Verify.reachUnlockSequence,
          ``ISA.X86.Eval.Payload.returns_sequence, ``ISA.X86.Eval.Dup.enterPrefix,
          ``ISA.X86.Eval.Dup.route, ``ISA.X86.Verify.LockStack.dup,
          ``ISA.X86.Verify.LockStack.afterRead, ``ISA.X86.checked_arrives_block,
          ``ISA.X86.checked_of_decodeAt, ``ISA.X86.returns_block] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.Verify.reachKeyHashDup then
      for part in [``ISA.Spend.keyHashEncoding, ``ISA.Spend.PushSequence.pairLength,
          ``ISA.X86.Verify.reachDupPrefix] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.Verify.reachDupPrefix || n == ``ISA.X86.Verify.reachKeyHashDup then
      for part in [``ISA.X86.Verify.reachUnlockSequence, ``ISA.X86.Verify.unlock_sequence,
          ``ISA.X86.Verify.reachUnlocking, ``ISA.X86.Verify.Zero.unlockInputs,
          ``ISA.X86.Eval.Payload.returns_sequence, ``ISA.X86.Eval.Payload.Sequence.runPrefix,
          ``ISA.X86.Eval.Payload.Sequence.finish, ``ISA.Spend.eval_pushSequence,
          ``ISA.X86.Verify.Unlocked.passHeaders, ``ISA.X86.Verify.skipBackup,
          ``ISA.X86.Verify.secondWithHeaders, ``ISA.X86.Verify.DupTable.atCall,
          ``ISA.X86.Eval.Dup.enterPrefix, ``ISA.X86.Eval.firstTokenCount,
          ``ISA.X86.Eval.Dup.route, ``ISA.X86.Eval.countActive,
          ``ISA.X86.Eval.jumpWithOpcode, ``ISA.dispatch_offset,
          ``ISA.X86.Verify.MainStack.after, ``ISA.X86.Verify.LockStack.afterRead,
          ``ISA.X86.Verify.LockStack.dup, ``ISA.X86.checked_arrives_block,
          ``ISA.X86.checked_of_decodeAt, ``ISA.X86.returns_block] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.Verify.reachSplitPush then
      for part in [``ISA.X86.Verify.SplitPath.frame, ``ISA.X86.Verify.LockFrame.context,
          ``ISA.X86.Verify.LockFrame.inputs, ``ISA.X86.Verify.LockFrame.locking,
          ``ISA.X86.Verify.Unlocked.passHeaders, ``ISA.X86.Verify.UnlockPushed.pass,
          ``ISA.X86.Verify.UnlockPushed.restored, ``ISA.X86.Verify.UnlockPushed.holds,
          ``ISA.X86.Verify.SplitCall.program] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.Verify.SequencePool.Split.agrees then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.Core.SplitScript.single, ``ISA.X86.Verify.SequencePool.Split.context,
          ``ISA.X86.Verify.SequencePool.Split.original,
          ``ISA.X86.Verify.SequencePool.Split.supply,
          ``ISA.X86.Verify.SequencePool.Split.locking,
          ``ISA.X86.Verify.SequencePool.Split.unlocking,
          ``ISA.X86.Verify.SequencePool.Split.caller,
          ``ISA.X86.Verify.SequencePool.Split.guards,
          ``ISA.X86.Verify.SequencePool.Split.unlockLibrary,
          ``ISA.X86.Verify.SequencePool.Split.unlockHeap,
          ``ISA.X86.Verify.SequencePool.Split.runtime, ``ISA.X86.Verify.returns_splitPush] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``ISA.Core.SplitScript.frame, ``ISA.Core.SplitScript.apart,
          ``ISA.Core.SplitScript.scripts, ``ISA.Core.SequenceScript.readSize,
          ``ISA.Core.SequenceScript.script, ``ISA.X86.Verify.SequencePool.Split.resources,
          ``ISA.X86.Verify.SequencePool.Split.inherited,
          ``ISA.X86.Verify.SequencePool.secondPush,
          ``ISA.X86.Verify.SequencePool.Supply.allocations,
          ``ISA.X86.Verify.SequencePool.Supply.reader,
          ``ISA.X86.Verify.SequencePool.Supply.first,
          ``ISA.X86.Verify.SequencePool.Supply.give,
          ``ISA.X86.Verify.SequencePool.Supply.delete, ``ISA.X86.Verify.SequencePool.firstRead,
          ``ISA.X86.Verify.SequencePool.library, ``ISA.X86.Verify.SequencePool.readerRelease,
          ``ISA.X86.Verify.SequencePool.arrayRelease,
          ``ISA.X86.Verify.SequencePool.stackReleases, ``ISA.X86.Verify.SequencePool.payloadAt,
          ``ISA.X86.Verify.SequencePool.readAt, ``ISA.X86.Verify.SequencePool.headerAt,
          ``ISA.X86.Verify.SequencePool.deleteAt] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.Verify.returns_splitPush ||
        n == ``ISA.X86.Verify.SequencePool.Split.agrees then
      for part in [``ISA.Spend.scriptCheck_splitPush, ``ISA.Spend.scriptCheck_splitPushes,
          ``ISA.X86.Verify.reachSplitPush, ``ISA.X86.Verify.skipBackup,
          ``ISA.X86.Verify.UnlockPushed.pass, ``ISA.X86.Eval.Payload.returns_single,
          ``ISA.X86.Verify.SplitRuntime.returned, ``ISA.X86.Verify.SplitReady.push,
          ``ISA.X86.Verify.SplitReady.finish, ``ISA.X86.Verify.SplitPushed.main,
          ``ISA.X86.Verify.SplitPushed.test, ``ISA.X86.Verify.SplitCall.disabled,
          ``ISA.X86.Eval.Payload.Split.returns_full, ``ISA.X86.Eval.Payload.firstWithCounters,
          ``ISA.X86.Eval.Payload.fullPush, ``ISA.X86.StackCopy.returns_growth,
          ``ISA.X86.Eval.Payload.SpareReady.check, ``ISA.X86.Eval.Payload.Sequence.finish,
          ``ISA.X86.Verify.MainStack.test, ``ISA.X86.Verify.topItem,
          ``ISA.X86.Verify.finishPlainChoice, ``ISA.X86.Verify.routeFalse,
          ``ISA.X86.Verify.clearProgram, ``ISA.X86.Verify.selectP2SH,
          ``ISA.X86.Verify.plain, ``ISA.X86.Verify.publish,
          ``ISA.X86.Verify.returnStackDecision, ``ISA.X86.Verify.finishStack,
          ``ISA.X86.Verify.Pending.first, ``ISA.X86.Verify.Pending.release,
          ``ISA.X86.Verify.Pending.finish, ``ISA.X86.Verify.finishStackArray] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.Verify.SplitReady.push then
      for part in [``ISA.X86.Verify.SplitReady.prior, ``ISA.X86.Eval.Payload.Split.returns_full,
          ``ISA.X86.Eval.Payload.Split.read, ``ISA.X86.Eval.Payload.Split.readStack,
          ``ISA.X86.Eval.Payload.Split.readFrame, ``ISA.X86.Eval.Payload.Split.grow,
          ``ISA.X86.Eval.Payload.fullPush, ``ISA.X86.Eval.Payload.firstWithCounters,
          ``ISA.X86.Eval.Payload.Sequence.finish, ``ISA.X86.Eval.Payload.SpareReady.check,
          ``ISA.X86.Eval.Payload.Sequence.Point.updated, ``ISA.X86.StackCopy.returns_growth] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.Verify.reachSplitPush then
      for part in [``ISA.X86.Verify.reachUnlocking, ``ISA.X86.Verify.skipBackup,
          ``ISA.X86.Verify.secondWithHeaders, ``ISA.X86.Verify.firstSaved,
          ``ISA.X86.Verify.Locking.forCall, ``ISA.X86.Verify.PushLibrary.unlocking,
          ``ISA.X86.Verify.Zero.unlockInputs, ``ISA.X86.Verify.UnlockPushed.mapped,
          ``ISA.X86.Verify.unlock_payload, ``ISA.X86.Verify.UnlockPushed.restored,
          ``ISA.X86.Verify.UnlockPushed.holds, ``ISA.X86.Verify.UnlockPushed.pass,
          ``ISA.X86.Verify.SplitPath.passed, ``ISA.X86.Verify.SplitPath.mapped,
          ``ISA.X86.Verify.SplitPath.locking, ``ISA.X86.Verify.SplitCall.link,
          ``ISA.X86.Verify.SplitPath.context, ``ISA.X86.Verify.SplitCall.program,
          ``ISA.X86.Verify.SplitCall.outside, ``ISA.X86.Verify.SplitPath.inputs,
          ``ISA.X86.Eval.Payload.returns_single, ``ISA.X86.Eval.Payload.ready,
          ``ISA.X86.Eval.Payload.firstWithCounters, ``ISA.X86.StackCopy.returns_payload,
          ``ISA.X86.Eval.Payload.resume] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.VerifySequenceExample.readbacks then
      for part in [``ISA.X86.VerifySequenceExample.agrees,
          ``ISA.X86.VerifySequenceExample.accepted, ``ISA.X86.VerifySequenceExample.entry,
          ``ISA.X86.VerifySequenceExample.sequenceRuntime,
          ``ISA.X86.VerifySequenceExample.stackReleases,
          ``ISA.X86.VerifySequenceExample.interpreter, ``ISA.X86.VerifySequenceExample.storage,
          ``ISA.X86.VerifySequenceExample.history, ``ISA.X86.VerifyPairExample.allocations,
          ``ISA.X86.VerifyPairExample.growth, ``ISA.X86.VerifyPairExample.tagFrame,
          ``ISA.X86.Verify.returns_sequence, ``ISA.X86.Eval.Payload.returns_sequence,
          ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
      for part in [``ISA.X86.Verify.returns_pair, ``ISA.X86.VerifyPairExample.entry,
          ``ISA.X86.Eval.Payload.returns_pair, ``ISA.X86.VerifyPairExample.accepted] do
        if used.contains part then throwError "{n} unexpectedly uses {part}"
    if n == ``ISA.X86.VerifyPairExample.readbacks then
      for part in [``ISA.X86.VerifyPairExample.entry, ``ISA.X86.VerifyPairExample.agrees,
          ``ISA.X86.VerifyPairExample.accepted, ``ISA.X86.VerifyPairExample.decoded,
          ``ISA.X86.VerifyPairExample.headerAddress, ``ISA.X86.VerifyPairExample.readerAddress,
          ``ISA.X86.VerifyPairExample.tagFrame, ``ISA.X86.VerifyPairExample.releases,
          ``ISA.X86.Verify.returns_pair, ``ISA.X86.Eval.Payload.returns_pair,
          ``ISA.X86.Verify.PairPushed.test, ``ISA.X86.checked_of_decodeAt,
          ``ISA.X86.VerifyPairExample.privateTag, ``ISA.X86.VerifyPairExample.runtime,
          ``ISA.X86.VerifyPairExample.allocations, ``ISA.X86.VerifyPairExample.growth,
          ``ISA.X86.VerifyPairExample.beforeGrowth, ``ISA.X86.VerifyPairExample.afterGrowth,
          ``ISA.X86.VerifyPairExample.releaseOld, ``ISA.X86.VerifyPairExample.releaseReader,
          ``ISA.X86.VerifyPairExample.resourcesHeap, ``ISA.X86.Verify.finishPair,
          ``ISA.X86.returns_block] do
        unless used.contains part do throwError "{n} does not include {part}"
      for part in [``ISA.X86.VerifyWitness.positiveRun, ``ISA.X86.Verify.returns_payload,
          ``ISA.X86.Verify.singleItem, ``ISA.X86.Eval.Payload.returns_single] do
        if used.contains part then throwError "{n} unexpectedly uses {part}"
    if n == ``ISA.X86.VerifyWitness.positiveRun then
      for part in [``ISA.X86.VerifyWitness.agrees, ``ISA.Spend.PositiveExample.accepted] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Verify.returns_positive then
      for part in [``ISA.X86.Verify.reachPk, ``ISA.X86.Verify.Locking.program,
          ``ISA.X86.Verify.PushInputs.positive, ``ISA.X86.Eval.Numeric.helpersAfter,
          ``ISA.X86.Verify.Suffix.continuation, ``ISA.X86.Verify.fromPositivePk,
          ``ISA.X86.Verify.lockingRead, ``ISA.X86.Verify.finishOne, ``ISA.X86.returns_block,
          ``ISA.X86.checked_of_decodeAt, ``ISA.Spend.scriptCheck_positive] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Verify.reachPk then
      for part in [``ISA.X86.Verify.enter, ``ISA.X86.Verify.unlock,
          ``ISA.X86.Verify.firstSaved, ``ISA.X86.Verify.evaluateSaved,
          ``ISA.X86.Verify.witnessAfter, ``ISA.X86.Verify.copySaved, ``ISA.X86.Verify.secondSaved,
          ``ISA.X86.Eval.returns_empty, ``ISA.X86.returns_block, ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Verify.fromPositivePk then
      for part in [``ISA.X86.Verify.runPositive, ``ISA.X86.Verify.Continuation.finish,
          ``ISA.X86.Eval.Numeric.returns_positive, ``ISA.X86.Verify.finishOne,
          ``ISA.X86.returns_block, ``ISA.X86.checked_of_decodeAt,
          ``ISA.Spend.scriptCheck_positive] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Verify.Continuation.finish then
      for part in [``ISA.X86.Verify.Continuation.inputsAfter,
          ``ISA.X86.Verify.Continuation.testsAfter, ``ISA.X86.Verify.Continuation.cleanupAfter,
          ``ISA.X86.Verify.positiveElement, ``ISA.X86.Verify.lockingFixed,
          ``ISA.X86.Verify.finishShort, ``ISA.X86.returns_block] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Verify.finishShort then
      for part in [``ISA.X86.Verify.chooseShort, ``ISA.X86.Verify.publish,
          ``ISA.X86.Verify.returnDecision, ``ISA.X86.Verify.finishOne,
          ``ISA.X86.returns_block, ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.VerifySavedWitness.savedRun then
      for part in [``ISA.X86.VerifySavedWitness.agrees, ``ISA.X86.VerifySavedWitness.allocations,
          ``ISA.X86.VerifySavedWitness.copyHeap, ``ISA.X86.VerifySavedWitness.deletes,
          ``ISA.X86.VerifySavedWitness.copied, ``ISA.Spend.SavedExample.accepted,
          ``ISA.Spend.SavedExample.ordered, ``ISA.Spend.SavedExample.selected,
          ``ISA.Spend.SavedExample.spent, ``ISA.Spend.SavedExample.sig, ``ISA.Spend.SavedExample.pk,
          ``ISA.Spend.SavedExample.emptyWitness, ``ISA.X86.Verify.returns_savedEmpty,
          ``ISA.X86.Verify.decideSavedNumber, ``ISA.X86.Verify.saveByte, ``ISA.X86.Verify.releaseSaved,
          ``ISA.X86.Verify.retire, ``ISA.X86.returns_block, ``ISA.X86.checked_of_decodeAt,
          ``ISA.RV64.EngineWitness.Segment.mapped, ``ISA.RV64.EngineWitness.Segment.installed] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Verify.returns_savedEmpty then
      for part in [``ISA.X86.Verify.decideSavedNumber, ``ISA.X86.Verify.returnSavedNumber,
          ``ISA.X86.Verify.publishSavedNumber, ``ISA.X86.Verify.publishStack,
          ``ISA.X86.Verify.TemplateFrame.routedBy, ``ISA.X86.Verify.Routed.savedItem,
          ``ISA.X86.Verify.releaseSaved, ``ISA.X86.Verify.releaseSavedPayload,
          ``ISA.X86.Verify.dropSavedHeader, ``ISA.X86.Verify.dropSavedPayload,
          ``ISA.X86.Verify.afterSavedHeader, ``ISA.X86.Verify.Suffix.savedCleanup,
          ``ISA.X86.Verify.Retained.mainItem, ``ISA.X86.Verify.finishOne,
          ``ISA.X86.Verify.dropPayload, ``ISA.X86.Verify.dropHeader, ``ISA.X86.Verify.retire,
          ``ISA.X86.returns_block, ``ISA.X86.checked_of_decodeAt, ``ISA.Spend.scriptCheck_savedEmpty] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Verify.decideSavedNumber then
      for part in [``ISA.X86.Verify.reachSavedNumber, ``ISA.X86.Verify.evaluateEmpty,
          ``ISA.X86.Verify.emptySlot, ``ISA.X86.Verify.savedImage, ``ISA.X86.Verify.SavedCall.context,
          ``ISA.X86.Verify.SavedCall.empty, ``ISA.X86.Verify.ViaCopies.storage,
          ``ISA.X86.Verify.savedOutside, ``ISA.X86.Verify.evaluateSavedEmpty,
          ``ISA.X86.Verify.testSavedNumber, ``ISA.X86.Verify.runSavedEmpty,
          ``ISA.X86.Verify.Suffix.savedInputs, ``ISA.X86.Verify.Suffix.savedTests,
          ``ISA.X86.Verify.chooseSavedNumber, ``ISA.X86.Verify.positiveItem,
          ``ISA.X86.Verify.chooseShort, ``ISA.X86.Verify.callP2SH, ``ISA.X86.Verify.callWitness,
          ``ISA.X86.returns_block, ``ISA.X86.Eval.returns_empty, ``ISA.Spend.scriptCheck_savedEmpty,
          ``ISA.Spend.eval_positive] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Verify.reachSavedNumber then
      for part in [``ISA.X86.Verify.unlock_numeric, ``ISA.X86.Verify.reachUnlocking,
          ``ISA.X86.Verify.saveNumber, ``ISA.X86.Verify.saveByte, ``ISA.X86.Verify.copyNumber,
          ``ISA.X86.Verify.PushInputs.allocator, ``ISA.X86.Verify.PushInputs.forCall,
          ``ISA.X86.Verify.Locking.forCall, ``ISA.X86.Verify.callRead, ``ISA.X86.Verify.callFixed,
          ``ISA.X86.Verify.Copied.slot, ``ISA.X86.Verify.Copied.preserved,
          ``ISA.X86.Verify.savedPayload, ``ISA.X86.Verify.passSavedNumber,
          ``ISA.X86.Verify.secondWithHeaders, ``ISA.X86.Verify.firstSaved, ``ISA.X86.Verify.enter,
          ``ISA.X86.Eval.Numeric.returns_positive, ``ISA.X86.checked_arrives_block] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Verify.saveByte then
      for part in [``ISA.X86.Verify.requestStackCopy, ``ISA.X86.Verify.requestCopyPayload,
          ``ISA.X86.Verify.copySingle, ``ISA.X86.Verify.installCopy,
          ``ISA.X86.Verify.reachCopyPayload, ``ISA.X86.Verify.finishCopyByte,
          ``ISA.X86.Verify.publishCopy, ``ISA.X86.Verify.CopyFields.source,
          ``ISA.X86.Verify.CopyFields.clear, ``ISA.X86.Verify.CopyFields.byte,
          ``ISA.X86.checked_arrives_block] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Verify.returnDecision then
      for part in [``ISA.X86.Verify.finishOne, ``ISA.X86.Verify.Routed.status,
          ``ISA.X86.Verify.Cleanup.routed, ``ISA.X86.Verify.Routed.one,
          ``ISA.X86.returns_block, ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Verify.releaseBoth then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.X86.Verify.destroyFirst, ``ISA.X86.Verify.destroySecond,
          ``ISA.X86.Verify.PairOwned.spans] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``ISA.X86.Verify.dropPayloadAt, ``ISA.X86.Verify.Cleanup.releaseLive,
          ``ISA.X86.Verify.Cleanup.request, ``ISA.X86.Verify.Request.resume] do
        unless used.contains part do throwError "{n} missing transitive edge to {part}"
    if n == ``ISA.X86.Verify.finishPair then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.X86.Verify.releaseBoth, ``ISA.X86.Verify.dropPair,
          ``ISA.X86.Verify.Cleanup.finishArray] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``ISA.X86.Verify.dropArray, ``ISA.X86.Verify.Cleanup.after,
          ``ISA.X86.Verify.retire, ``ISA.X86.returns_block, ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} missing transitive edge to {part}"
    if n == ``ISA.X86.Verify.returnPairDecision then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.X86.Verify.finishPair, ``ISA.X86.Verify.Routed.pair,
          ``ISA.X86.Verify.Routed.status, ``ISA.X86.Verify.Cleanup.routed] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``ISA.X86.Verify.destroySecond, ``ISA.X86.Verify.dropPayloadAt,
          ``ISA.X86.Verify.dropArray, ``ISA.X86.Verify.retire, ``ISA.X86.returns_block] do
        unless used.contains part do throwError "{n} missing transitive edge to {part}"
    if n == ``ISA.X86.Verify.returnPairPublished then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.X86.Verify.publish, ``ISA.X86.Verify.returnPairDecision] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``ISA.X86.Verify.destroyFirst, ``ISA.X86.Verify.destroySecond,
          ``ISA.X86.Verify.dropPayloadAt, ``ISA.X86.Verify.dropPair, ``ISA.X86.Verify.retire,
          ``ISA.X86.returns_block, ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} missing transitive edge to {part}"
    if n == ``ISA.X86.Verify.finishOne then
      for part in [``ISA.X86.Verify.destroyOne, ``ISA.X86.Verify.dropPayload,
          ``ISA.X86.Verify.dropHeader, ``ISA.X86.Verify.retire,
          ``ISA.X86.returns_block, ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Verify.cleanup then
      unless used.contains ``ISA.X86.Verify.retire do
        throwError "{n} bypasses the verifier epilogue"
    if n == ``ISA.X86.Verify.chooseShort then
      for part in [``ISA.X86.Verify.clearProgram, ``ISA.X86.Verify.selectP2SH,
          ``ISA.X86.Verify.plain, ``ISA.X86.Verify.callWitness, ``ISA.X86.Verify.callP2SH,
          ``ISA.X86.Verify.afterP2SH, ``ISA.X86.Verify.inspectWitness, ``ISA.X86.returns_block,
          ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Verify.afterP2SH then
      unless used.contains ``ISA.X86.Verify.inspectWitness do
        throwError "{n} omits the witness cursor comparison"
    if n == ``ISA.X86.Verify.callP2SH then
      for part in [``ISA.X86.Verify.invokeP2SH, ``ISA.X86.Verify.shortP2SH,
          ``ISA.X86.returns_block, ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Verify.callWitness then
      for part in [``ISA.X86.Verify.invokeWitness, ``ISA.X86.Verify.shortWitness,
          ``ISA.X86.Verify.missedWitness, ``ISA.X86.returns_block, ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Verify.clearProgram then
      unless used.contains ``ISA.X86.require_movaps do
        throwError "{n} does not include vector alignment"
    if n == ``ISA.X86.Verify.numberP2SH then
      for part in [``ISA.X86.Verify.p2shMiss, ``ISA.X86.returns_block,
          ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Verify.numberWitness then
      for part in [``ISA.X86.Verify.witnessMiss, ``ISA.X86.returns_block,
          ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Verify.shortP2SH || n == ``ISA.X86.Verify.shortWitness then
      for part in [``ISA.X86.returns_block, ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Verify.runPositive then
      for part in [``ISA.X86.Eval.Numeric.returns_positive, ``ISA.X86.Verify.testPositive,
          ``ISA.X86.Verify.topItem, ``ISA.X86.Verify.scanItem, ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Verify.topItem || n == ``ISA.X86.Verify.singleItem then
      for part in [``ISA.X86.Verify.scanItem, ``ISA.X86.Verify.restoreWord,
          ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Eval.Numeric.returns_positive then
      for part in [``ISA.X86.Eval.firstToken, ``ISA.X86.Eval.Numeric.Positive.afterRead,
          ``ISA.X86.Eval.Numeric.returns_afterRead, ``ISA.X86.Eval.Numeric.effects,
          ``ISA.X86.Number.returns_small, ``ISA.X86.StackMove.returns_first,
          ``ISA.X86.Eval.returns_last, ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Eval.firstToken then
      for part in [``ISA.X86.Eval.firstIteration, ``ISA.X86.Eval.readOne,
          ``ISA.X86.Eval.ExitFrame.afterReader, ``ISA.X86.GetOp.returns_one] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Eval.firstIteration then
      for part in [``ISA.X86.Eval.initialized, ``ISA.X86.Eval.versionSlots, ``ISA.X86.Eval.position,
          ``ISA.X86.Eval.testLoop, ``ISA.X86.Eval.beginLoop, ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Eval.skip then
      unless used.contains ``ISA.X86.Eval.testLoop do throwError "{n} bypasses the loop test"
    if n == ``ISA.X86.Eval.readOne then
      for part in [``ISA.X86.Eval.callReader, ``ISA.X86.GetOp.returns_one,
          ``ISA.X86.returns_block, ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.GetOp.checked_getScriptOp then
      for part in [``ISA.X86.GetOp.checkedEnter, ``ISA.X86.GetOp.bodyWithAccess,
          ``ISA.X86.GetOp.parseWithAccess, ``ISA.X86.GetOp.parsePrefixedWithAccess,
          ``ISA.X86.GetOp.parsePayloadWithAccess, ``ISA.X86.GetOp.withoutCopyWithAccess,
          ``ISA.X86.GetOp.publishAtWithAccess, ``ISA.X86.GetOp.rejectAtWithAccess,
          ``ISA.X86.GetOp.leaveWithAccess, ``ISA.X86.arrivesWith_block,
          ``ISA.X86.returns_block, ``ISA.X86.checked_of_decodeAt,
          ``ISA.Core.ReadResult.empty, ``ISA.Core.ReadResult.short, ``ISA.Core.ReadResult.single,
          ``ISA.Core.Payload.complete, ``ISA.Core.Payload.short] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.GetOp.checked_vector then
      for part in [``ISA.X86.GetOp.checked_withRoom, ``ISA.X86.GetOp.checkedExpand,
          ``ISA.X86.GetOp.checkedGrowth, ``ISA.X86.GetOp.checkedGrow,
          ``ISA.X86.GetOp.allocWithAccess, ``ISA.X86.GetOp.afterAllocWithAccess,
          ``ISA.X86.GetOp.copyGrowthWithAccess, ``ISA.X86.GetOp.checkedReleaseOld,
          ``ISA.X86.GetOp.skipReleaseWithAccess, ``ISA.X86.GetOp.releaseWithAccess,
          ``ISA.X86.GetOp.afterReleaseWithAccess, ``ISA.X86.GetOp.installWithAccess,
          ``ISA.X86.GetOp.writeResultWithAccess, ``ISA.X86.GetOp.leaveWithAccess,
          ``ISA.X86.returns_block, ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.GetOp.checked_withRoom then
      for part in [``ISA.X86.GetOp.checkedEnter, ``ISA.X86.GetOp.bodyWithAccessAndRoom,
          ``ISA.X86.GetOp.parseVectorWithAccess, ``ISA.X86.GetOp.parseWithAccess,
          ``ISA.X86.GetOp.capacityWithAccess, ``ISA.X86.GetOp.reuseWithAccess,
          ``ISA.X86.GetOp.copyReuseWithAccess, ``ISA.X86.GetOp.writeResultWithAccess,
          ``ISA.X86.GetOp.publishAtWithAccess, ``ISA.X86.GetOp.rejectAtWithAccess,
          ``ISA.X86.GetOp.leaveWithAccess, ``ISA.X86.arrivesWith_block,
          ``ISA.X86.returns_block, ``ISA.X86.checked_of_decodeAt,
          ``ISA.Core.Payload.complete, ``ISA.Core.Payload.short] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.GetOp.returns_one then
      for part in [``ISA.X86.GetOp.checkedEnter, ``ISA.X86.GetOp.bodyOne,
          ``ISA.X86.GetOp.readOne, ``ISA.X86.GetOp.leaveWithAccess, ``ISA.X86.returns_block,
          ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Eval.Numeric.returns_afterRead then
      for part in [``ISA.X86.Eval.afterRead, ``ISA.X86.Eval.Numeric.returns_push,
          ``ISA.X86.Eval.Numeric.Both.prepend, ``ISA.X86.returns_block] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Eval.Numeric.returns_push then
      for part in [``ISA.X86.Eval.Numeric.push, ``ISA.X86.Eval.Numeric.transfer,
          ``ISA.X86.Eval.Numeric.clearNumber, ``ISA.X86.Eval.returns_last,
          ``ISA.X86.returns_block, ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Eval.returns_last then
      unless used.contains ``ISA.X86.Eval.returns_balanced do
        throwError "{n} does not include the shared last iteration"
      for part in [``ISA.X86.Eval.limit, ``ISA.RV64.Eval.count, ``ISA.X86.Eval.advance,
          ``ISA.X86.Eval.succeed, ``ISA.X86.Eval.retire, ``ISA.X86.returns_block,
          ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Eval.Numeric.push then
      for part in [``ISA.X86.Eval.Numeric.serialize, ``ISA.X86.Eval.Numeric.insert,
          ``ISA.X86.Eval.Numeric.cleanup, ``ISA.X86.Eval.Numeric.Serialized.release,
          ``ISA.X86.Eval.callNumber, ``ISA.X86.Eval.callMove, ``ISA.X86.Number.returns_small,
          ``ISA.X86.StackMove.returns_first, ``ISA.X86.StackMove.Returned.holds] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.StackMove.returns_first then
      for part in [``ISA.X86.StackMove.start, ``ISA.X86.StackMove.request, ``ISA.X86.StackMove.insert,
          ``ISA.X86.StackMove.headers, ``ISA.X86.StackMove.cleanup, ``ISA.X86.returns_block] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Number.returns_small then
      for part in [``ISA.X86.Number.start, ``ISA.X86.Number.request, ``ISA.X86.Number.payload,
          ``ISA.X86.Number.sign, ``ISA.X86.Number.install, ``ISA.X86.Number.encoded,
          ``ISA.X86.Number.cleanup, ``ISA.X86.returns_block] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Number.returns_small then
      for part in [``ISA.RV64.Number.start, ``ISA.RV64.Number.request, ``ISA.RV64.Number.payload,
          ``ISA.RV64.Number.sign, ``ISA.RV64.Number.install, ``ISA.RV64.Number.encoded,
          ``ISA.RV64.Number.cleanup, ``ISA.RV64.returnsC_block] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Eval.callNumber && !used.contains ``ISA.RV64.Eval.jumpNumber then
      throwError "{n} does not include the linked dispatch"
    if n == ``ISA.X86.Eval.callNumber && !used.contains ``ISA.X86.Eval.jumpNumber then
      throwError "{n} does not include the linked dispatch"
    if n == ``ISA.X86.Opcode.jump then
      for part in [``ISA.X86.Opcode.read_target, ``ISA.X86.Opcode.target_low,
          ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Eval.jumpOpcode || n == ``ISA.RV64.Eval.tableTarget ||
        n == ``ISA.RV64.Eval.uncountedTarget then
      for part in [``ISA.dispatch_offset, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Eval.tableTarget || n == ``ISA.RV64.Eval.uncountedTarget then
      for part in [``ISA.RV64.Eval.jumpOpcode, ``ISA.RV64.Eval.handlerInside] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Eval.uncountedTarget then
      for part in [``ISA.RV64.Eval.afterRead, ``ISA.RV64.Eval.tableTarget] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Eval.jumpNumber || n == ``ISA.X86.Eval.jumpNumber then
      unless used.contains ``ISA.dispatch_offset do
        throwError "{n} does not load the mapped table entry"
    if n == ``ISA.RV64.Eval.initialized then
      for part in [``ISA.RV64.Eval.start, ``ISA.RV64.Guard.returns_initialized,
          ``ISA.region_mapped, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Eval.returns_empty then
      for part in [``ISA.RV64.Eval.initialized, ``ISA.RV64.Eval.cursors,
          ``ISA.RV64.Eval.setup, ``ISA.RV64.Eval.skip, ``ISA.RV64.Eval.cleanup,
          ``ISA.RV64.returnsC_block, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.NewEngine.enterLoop then
      for part in [``ISA.RV64.NewEngine.requestScripts, ``ISA.RV64.NewEngine.AtPair.toLoop,
          ``ISA.RV64.NewEngine.installHeaders, ``ISA.RV64.NewEngine.writtenHeaders,
          ``ISA.RV64.NewEngine.Initialized.afterCall, ``ISA.RV64.NewEngine.Initialized.afterHeaders] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.NewEngine.enterParser then
      for part in [``ISA.RV64.NewEngine.enterLoop, ``ISA.RV64.NewEngine.AtLoop.first,
          ``ISA.RV64.NewEngine.requestParse] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Parse.firstNext then
      for part in [``ISA.RV64.Parse.start] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Parse.returns_empty then
      for part in [``ISA.RV64.Parse.firstNext, ``ISA.RV64.Parse.receiver, ``ISA.RV64.Parse.links,
          ``ISA.RV64.Parse.exhausted, ``ISA.RV64.Next.checked_stopped, ``ISA.RV64.Parse.finish] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Next.checked_one then
      for part in [``ISA.RV64.Next.checked_of_lookup, ``ISA.RV64.Next.checked_width,
          ``ISA.RV64.Next.checked_testOne, ``ISA.RV64.Next.checked_finishOne,
          ``ISA.RV64.Next.checked_arrives_one, ``ISA.RV64.returns_block] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Next.checked_stopped then
      for part in [``ISA.RV64.Next.checked_of_lookup, ``ISA.RV64.returns_block] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Parse.consume then
      for part in [``ISA.RV64.Next.checked_one, ``ISA.RV64.Parse.repeatCall] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Parse.returns_widthOne then
      for part in [``ISA.RV64.Parse.firstNext, ``ISA.RV64.Parse.receiver, ``ISA.RV64.Parse.loop,
          ``ISA.RV64.Parse.consume, ``ISA.RV64.Next.checked_one,
          ``ISA.RV64.Parse.exhausted, ``ISA.RV64.Next.checked_stopped] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Next.checked_failed_read then
      for part in [``ISA.RV64.Next.checked_direct_bounds, ``ISA.RV64.Next.checked_header,
          ``ISA.RV64.Next.checked_length, ``ISA.RV64.Next.checked_payload_bounds,
          ``ISA.RV64.Next.checked_error, ``ISA.RV64.Next.checked_concat,
          ``ISA.RV64.Next.checked_box, ``ISA.RV64.Next.checked_box_of_concat,
          ``ISA.RV64.Next.checked_publish_error, ``ISA.RV64.returns_block] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Scan.returns_malformed then
      for part in [``ISA.RV64.Scan.reach_malformed, ``ISA.RV64.Scan.start,
          ``ISA.RV64.Scan.callNext, ``ISA.RV64.Next.checked_of_read,
          ``ISA.RV64.Next.checked_failed_read, ``ISA.RV64.Scan.returnFalse,
          ``ISA.RV64.checked_of_decodeAt, ``BtcLean.Impl.Btcd.RiscV.Tokenizer.ScriptView] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Parse.returns_malformed_at then
      for part in [``ISA.RV64.Parse.startLoop, ``ISA.RV64.Parse.reach_failure,
          ``ISA.RV64.Parse.AtNext, ``ISA.RV64.Parse.consume_read,
          ``ISA.RV64.Parse.ErrorSupport.after, ``ISA.RV64.Next.checked_failed_read,
          ``ISA.RV64.Parse.returnError, ``BtcLean.Impl.Btcd.RiscV.Tokenizer.ScriptView] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Parse.returns_malformed then
      unless used.contains ``ISA.RV64.Parse.returns_malformed_at do
        throwError "{n} omits the cursor at failure"
      for part in [``ISA.RV64.Parse.startLoop, ``ISA.RV64.Parse.reach_failure,
          ``ISA.RV64.Parse.consume_read, ``ISA.RV64.Parse.ErrorSupport.after,
          ``ISA.RV64.Next.checked_failed_read, ``ISA.RV64.Parse.returnError] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.PushOnly.returns_all then
      for part in [``ISA.RV64.PushOnly.reachOrReturn, ``ISA.RV64.PushOnly.start,
          ``ISA.RV64.PushOnly.advance, ``ISA.RV64.PushOnly.testOpcode,
          ``ISA.RV64.PushOnly.returnTrue, ``ISA.RV64.PushOnly.returnError,
          ``ISA.RV64.PushOnly.failed, ``ISA.RV64.PushOnly.ErrorSupport.after,
          ``ISA.RV64.PushOnly.incomingAway, ``ISA.RV64.Scan.incomingLink,
          ``ISA.RV64.Next.checked_stopped, ``ISA.RV64.Next.checked_of_read,
          ``ISA.RV64.Next.checked_failed_read, ``ISA.RV64.Next.checked_concat,
          ``ISA.RV64.Next.checked_box_of_concat, ``ISA.RV64.Next.checked_publish_error,
          ``ISA.Spend.isPushOnly_read, ``ISA.Spend.parses_of_isPushOnly,
          ``ISA.RV64.checked_arrives_block, ``ISA.RV64.checked_of_decodeAt,
          ``ISA.RV64.returns_block] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.PushOnly.returns_complete then
      for part in [``ISA.RV64.PushOnly.start, ``ISA.RV64.PushOnly.callNext,
          ``ISA.RV64.PushOnly.returnTrue, ``ISA.RV64.PushOnly.testOpcode,
          ``ISA.RV64.Scan.savedAfter, ``ISA.RV64.Scan.NextAccess.entry,
          ``ISA.RV64.Scan.initial_input, ``ISA.RV64.Scan.NextAccess.push,
          ``ISA.RV64.Next.checked_stopped, ``ISA.RV64.Next.checked_of_read,
          ``ISA.Spend.Parses.read, ``ISA.Spend.isPushOnly_read, ``ISA.RV64.checked_of_decodeAt,
          ``ISA.RV64.returns_block] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.PushOnly.returns_pushOnly then
      for part in [``ISA.RV64.PushOnly.returns_complete, ``ISA.Spend.parses_of_isPushOnly] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Scan.returns_checked then
      for part in [``ISA.RV64.Scan.start, ``ISA.RV64.Scan.callNext, ``ISA.RV64.Scan.testSuccess,
          ``ISA.RV64.Scan.returnFalse, ``ISA.RV64.Next.checked_of_read,
          ``ISA.RV64.Next.checked_stopped, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Execute.returns_payloadAbsent then
      for part in [``ISA.RV64.NewEngine.returns_witnessAbsent, ``ISA.RV64.Execute.firstPush,
          ``ISA.RV64.Execute.FirstPush.finish, ``ISA.Spend.pushNoTemplates,
          ``ISA.Spend.scriptCheck_payload, ``ISA.RV64.checked_of_decodeAt,
          ``ISA.RV64.returns_block] do
        unless used.contains part do throwError "{n} does not include {part}"
      if used.contains ``ISA.RV64.NewEngine.returnUnexpected then
        throwError "{n} unexpectedly uses the rejection path"
    if n == ``ISA.RV64.Execute.returns_payloadUnexpected then
      for part in [``ISA.RV64.NewEngine.returns_unexpected, ``ISA.RV64.NewEngine.returnUnexpected,
          ``ISA.Spend.pushNoTemplates, ``ISA.Spend.scriptCheck_payload,
          ``ISA.RV64.checked_of_decodeAt, ``ISA.RV64.returns_block] do
        unless used.contains part do throwError "{n} does not include {part}"
      for part in [``ISA.RV64.Execute.firstPush, ``ISA.RV64.Execute.FirstPush.finish] do
        if used.contains part then throwError "{n} unexpectedly enters Execute"
    if n == ``ISA.RV64.Execute.returns_pushSequenceAbsent then
      for part in [``ISA.RV64.NewEngine.returns_witnessAbsent,
          ``ISA.RV64.Execute.executePushVerdict, ``ISA.Spend.PushSequence.noTemplates,
          ``ISA.Spend.scriptCheck_pushSequence, ``ISA.RV64.checked_of_decodeAt,
          ``ISA.RV64.returns_block] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Execute.returns_pushSequenceUnexpected then
      for part in [``ISA.RV64.NewEngine.returns_unexpected,
          ``ISA.RV64.NewEngine.returnUnexpected, ``ISA.Spend.PushSequence.noTemplates,
          ``ISA.Spend.scriptCheck_pushSequence, ``ISA.RV64.checked_of_decodeAt,
          ``ISA.RV64.returns_block] do
        unless used.contains part do throwError "{n} does not include {part}"
      if used.contains ``ISA.RV64.Execute.executePushVerdict ||
          used.contains ``ISA.RV64.Execute.firstPush then
        throwError "{n} unexpectedly calls Execute"
    if n == ``ISA.RV64.Execute.returns_pushLimitAbsent then
      for part in [``ISA.RV64.NewEngine.returns_witnessAbsent,
          ``ISA.RV64.Execute.executePushOverLimit,
          ``ISA.Spend.scriptCheck_pushSequenceOverLimit, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Execute.returns_pushLimitUnexpected then
      for part in [``ISA.RV64.NewEngine.returns_unexpected,
          ``ISA.Spend.scriptCheck_pushSequenceOverLimit, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Execute.returns_pushSequenceOverLimit then
      for part in [``ISA.RV64.checked_of_decodeAt, ``ISA.RV64.returns_block,
          ``ISA.RV64.checked_arrives_block, ``ISA.RV64.Execute.firstPush,
          ``ISA.RV64.Execute.FirstPush.afterControl, ``ISA.RV64.Execute.PushAfter.loopUntil,
          ``ISA.RV64.Execute.PushAfter.resumeControl, ``ISA.RV64.Execute.PushReady.pushControl,
          ``ISA.RV64.Execute.stackLimitPush, ``ISA.RV64.Execute.PushAfter.nextStep,
          ``ISA.RV64.Execute.PushAfter.updated, ``ISA.RV64.Execute.moreBytes,
          ``ISA.RV64.Execute.leaveMore, ``ISA.RV64.Execute.again,
          ``ISA.RV64.Execute.PushItem.keep, ``ISA.RV64.Execute.PushItems.keep,
          ``ISA.RV64.Execute.PushItems.append, ``ISA.RV64.Execute.PushItem.singleton,
          ``ISA.RV64.Execute.readStepOfRead, ``ISA.RV64.Execute.ReadPath.push,
          ``ISA.RV64.Execute.dispatchPush, ``ISA.RV64.Execute.ReadEffects.priorSlots,
          ``ISA.StackPush.previous, ``ISA.Spend.PushSequence.read,
          ``ISA.Spend.PushSequence.nil_iff, ``ISA.Spend.pushBounds,
          ``ISA.RV64.NewEngine.returns_unlessHash, ``ISA.RV64.Execute.executePushOverLimit,
          ``ISA.RV64.Execute.executePushLimit, ``ISA.RV64.Execute.PushAfter.boxDepth,
          ``ISA.RV64.Execute.stackExcess, ``ISA.RV64.Execute.depthStores_fields,
          ``ISA.RV64.Execute.depthStores_framed, ``ISA.RV64.Execute.PushAfter.depthFrame,
          ``ISA.RV64.Execute.DepthLive.kept, ``ISA.RV64.Execute.convert,
          ``ISA.RV64.Execute.DepthCopy.finish, ``ISA.RV64.Execute.leaveDepthError,
          ``ISA.RV64.Execute.leaveLoopError, ``ISA.RV64.Execute.leaveWrapper,
          ``ISA.Spend.scriptCheck_pushSequenceOverLimit,
          ``ISA.Spend.verifyScript_pushSequenceOverLimit,
          ``ISA.Spend.eval_pushSequenceOverLimit, ``ISA.Spend.PushSequence.runOverLimit,
          ``ISA.Spend.step_pushFull] do
        unless used.contains part do throwError "{n} does not include {part}"
      for part in [``ISA.RV64.Execute.DropAt.run, ``ISA.RV64.Execute.castScan,
          ``ISA.RV64.Execute.executePushVerdict, ``ISA.RV64.Execute.countOverLimit,
          ``ISA.Spend.scriptCheck_pushSequence] do
        if used.contains part then throwError "{n} unexpectedly uses {part}"
    if n == ``ISA.RV64.Execute.returns_splitPush then
      for (caller, part) in [
          (``ISA.RV64.Execute.PushAfter.splitStack, ``ISA.RV64.Execute.PushAfter.splitStackAt),
          (``ISA.RV64.Execute.SplitStack.check, ``ISA.RV64.Execute.SplitStack.checkAt),
          (``ISA.RV64.Execute.SplitCondition.observe,
           ``ISA.RV64.Execute.SplitCondition.observeAt)] do
        unless (env.find? caller).get!.getUsedConstantsAsSet.contains part do
          throwError "{caller} missing direct edge to {part}"
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.RV64.NewEngine.returns_unlessHash, ``ISA.Spend.scriptCheck_splitPush,
          ``ISA.RV64.Execute.executeSplitPush] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``ISA.RV64.Execute.firstPush, ``ISA.RV64.Execute.FirstPush.switch,
          ``ISA.RV64.Execute.PushReady.splitPush, ``ISA.RV64.Execute.SplitStack.returns,
          ``ISA.RV64.Execute.SplitStack.check, ``ISA.RV64.Execute.SplitCondition.observe,
          ``ISA.RV64.Execute.PoppedStack.finish, ``ISA.Spend.PushSequence.singleRead] do
        unless used.contains part do throwError "{n} omits {part}"
      for part in [``ISA.RV64.Execute.returns_pushSequence, ``ISA.RV64.Execute.executePushVerdict] do
        if used.contains part then throwError "{n} unexpectedly uses {part}"
    if n == ``ISA.RV64.Execute.executeSplitPush then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.RV64.Execute.firstPush, ``ISA.RV64.Execute.FirstPush.switch,
          ``ISA.RV64.Execute.PushReady.splitPush, ``ISA.RV64.Execute.SplitStack.returns] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``ISA.RV64.Execute.PushReady.pushControl, ``ISA.RV64.Execute.PushAfter.drop,
          ``ISA.RV64.Execute.SplitStack.dropped, ``ISA.RV64.Execute.SplitStack.finished,
          ``ISA.RV64.Execute.resumeStep, ``ISA.RV64.Execute.toPopTop] do
        unless used.contains part do throwError "{n} omits {part}"
      for part in [``ISA.RV64.Execute.PushAfter.condition] do
        if used.contains part then throwError "{n} unexpectedly uses {part}"
    if n == ``ISA.RV64.Execute.SplitStack.returns then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.RV64.Execute.PushAfter.drop, ``ISA.RV64.Execute.DropAt.run,
          ``ISA.RV64.Execute.SplitStack.dropped, ``ISA.RV64.Execute.SplitStack.check,
          ``ISA.RV64.Execute.SplitCondition.observe, ``ISA.RV64.Execute.PoppedStack.finish] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``ISA.RV64.Execute.SplitStack.finished, ``ISA.RV64.Execute.resumeStep] do
        unless used.contains part do throwError "{n} omits {part}"
      for part in [``ISA.RV64.Execute.PushCondition.observe] do
        if used.contains part then throwError "{n} unexpectedly uses {part}"
    if n == ``ISA.RV64.Execute.executePairDupHolding then
      for (caller, parts) in [
          (``ISA.RV64.Execute.AfterPush.lockFields,
            [``ISA.RV64.Execute.afterPayload_read, ``ISA.RV64.Execute.ReadEffects.keep,
             ``ISA.RV64.Execute.LockRead.apart]),
          (``ISA.RV64.Execute.LockFields.dropped,
            [``ISA.RV64.Execute.LockRead.held, ``ISA.RV64.Execute.LockRead.apart]),
          (``ISA.RV64.Execute.LockFields.switched,
            [``ISA.RV64.Execute.installed_only, ``ISA.RV64.Execute.readyTemporary_framed]),
          (``ISA.RV64.Execute.SwitchInputs.resumeEffect,
            [``ISA.RV64.Execute.SwitchInputs.run, ``ISA.RV64.Execute.again]),
          (``ISA.RV64.Execute.PushAfter.resumeEffect, [``ISA.RV64.Execute.PushAfter.nextStep]),
          (``ISA.RV64.Execute.Locked.dup, [``ISA.RV64.Execute.Locked.after,
            ``ISA.RV64.Execute.FixedRead.clear, ``ISA.RV64.Execute.FixedRead.away]),
          (``ISA.RV64.Execute.DupReturned.keep,
            [``ISA.RV64.Execute.dupMemory_read, ``ISA.RV64.Execute.ReadEffects.keep])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.RV64.Execute.executeSwitchHolding, ``ISA.RV64.Execute.LockFields.dropped,
          ``ISA.RV64.Execute.LockFields.switched, ``ISA.RV64.Execute.DupReturned.keep,
          ``ISA.RV64.Execute.PushAfter.resumeEffect, ``ISA.RV64.Execute.Locked.dup,
          ``ISA.RV64.Execute.Locked.ordinalStore, ``ISA.RV64.Execute.selectLocking,
          ``ISA.RV64.Execute.convert, ``ISA.RV64.Execute.dupOne, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.RV64.Execute.executeSwitchSequence then
      for (caller, parts) in [
          (``ISA.RV64.Execute.PushPath.afterControl,
            [``ISA.RV64.Execute.PushPath.afterEffects]),
          (``ISA.RV64.Execute.PushReady.pushControl,
            [``ISA.RV64.Execute.PushReady.pushEffects]),
          (``ISA.RV64.Execute.PushReady.pushEffects,
            [``ISA.RV64.Execute.PushPath.afterEffects,
             ``ISA.RV64.Execute.ReadPath.push]),
          (``ISA.RV64.Execute.PushAfter.loopUntil,
            [``ISA.RV64.Execute.PushAfter.loopKeeping,
             ``ISA.RV64.Execute.PushReady.pushControl]),
          (``ISA.RV64.Execute.AfterPush.switchInputs,
            [``ISA.RV64.Execute.AfterPush.switchStored]),
          (``ISA.RV64.Execute.FirstPush.beforeSwitch,
            [``ISA.RV64.Execute.FirstPush.beginSwitch]),
          (``ISA.RV64.Execute.FirstPush.beginSwitch,
            [``ISA.RV64.Execute.FirstPush.beginHolding]),
          (``ISA.RV64.Execute.FirstPush.beforeSwitchSequence,
            [``ISA.RV64.Execute.FirstPush.beforeSwitchHolding]),
          (``ISA.RV64.Execute.SwitchInputs.resume,
            [``ISA.RV64.Execute.SwitchInputs.resumeEffect]),
          (``ISA.RV64.Execute.executeSwitchSequence,
            [``ISA.RV64.Execute.executeSwitchHolding]),
          (``ISA.RV64.Execute.executeSwitchDup,
            [``ISA.RV64.Execute.executeSwitchDupHolding]),
          (``ISA.RV64.Execute.executePairDup,
            [``ISA.RV64.Execute.executePairDupHolding]),
          (``ISA.RV64.Execute.PushAfter.resumeControl,
            [``ISA.RV64.Execute.PushAfter.resumeEffect]),
          (``ISA.RV64.Execute.FirstPush.beginHolding,
            [``ISA.RV64.Execute.PushPath.afterEffects,
             ``ISA.RV64.Execute.AfterPush.switchInputs,
             ``ISA.RV64.Execute.AfterPush.lockFields]),
          (``ISA.RV64.Execute.FirstPush.beforeSwitchHolding,
            [``ISA.RV64.Execute.FirstPush.beginHolding,
             ``ISA.RV64.Execute.PushAfter.loopKeeping,
             ``ISA.RV64.Execute.PushAfter.nextStep,
             ``ISA.RV64.Execute.PushReady.pushEffects,
             ``ISA.RV64.Execute.AfterPush.switchStored,
             ``ISA.RV64.Execute.AfterPush.lockFields,
             ``ISA.RV64.Execute.LockFields.trans]),
          (``ISA.RV64.Execute.executeSwitchHolding,
            [``ISA.RV64.Execute.firstPush,
             ``ISA.RV64.Execute.FirstPush.beforeSwitchHolding,
             ``ISA.RV64.Execute.PushAfter.drop,
             ``ISA.RV64.Execute.DropAt.run,
             ``ISA.RV64.Execute.PushData.dropped,
             ``ISA.RV64.Execute.SwitchInputs.dropped,
             ``ISA.RV64.Execute.SwitchInputs.resumeEffect,
             ``ISA.RV64.Execute.LockFields.dropped,
             ``ISA.RV64.Execute.LockFields.switched]),
          (``ISA.RV64.Execute.executeSwitchDupHolding,
            [``ISA.RV64.Execute.executeSwitchHolding,
             ``ISA.RV64.Execute.PushItems.last,
             ``ISA.RV64.Execute.PushReady.dupHolding,
             ``ISA.RV64.Execute.PushItems.keep,
             ``ISA.RV64.Execute.Locked.dup]),
          (``ISA.RV64.Execute.executePairDupHolding,
            [``ISA.RV64.Execute.executeSwitchDupHolding,
             ``ISA.RV64.Execute.PushAfter.resumeEffect,
             ``ISA.RV64.Execute.PushItem.keep,
             ``ISA.RV64.Execute.Locked.ordinalStore])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
    if n == ``ISA.RV64.Execute.executeSwitchSequence ||
        n == ``ISA.RV64.Execute.executeSwitchDup || n == ``ISA.RV64.Execute.executePairDup then
      for part in [``ISA.RV64.Execute.PushAfter.loopKeeping, ``ISA.RV64.Execute.PushItems.append,
          ``ISA.RV64.Execute.AfterPush.switchStored, ``ISA.RV64.Execute.SwitchInputs.run,
          ``ISA.RV64.Execute.stackLimitPush, ``ISA.RV64.Execute.moreBytes,
          ``ISA.RV64.Execute.leaveMore, ``ISA.RV64.Execute.again,
          ``ISA.RV64.Execute.readStepOfRead, ``ISA.RV64.Execute.dispatchPush,
          ``ISA.RV64.Execute.selectLocking, ``ISA.RV64.Execute.copyLocking,
          ``ISA.RV64.Execute.convert, ``ISA.Spend.PushSequence.read,
          ``ISA.RV64.checked_of_decodeAt, ``ISA.RV64.returns_block] do
        unless used.contains part do throwError "{n} omits {part}"
      for part in [``ISA.RV64.Execute.FirstPush.switch, ``ISA.RV64.Execute.executeSplitPush,
          ``ISA.RV64.Execute.executeDup, ``ISA.RV64.Execute.PushData.finish] do
        if used.contains part then throwError "{n} unexpectedly uses {part}"
    if n == ``ISA.RV64.Execute.executeSwitchDup || n == ``ISA.RV64.Execute.executePairDup then
      for part in [``ISA.RV64.Execute.PushReady.dupHolding, ``ISA.RV64.Execute.dupOne,
          ``ISA.RV64.Execute.PushItems.last, ``ISA.RV64.Execute.PushItems.keep,
          ``ISA.RV64.Execute.dupPrior, ``ISA.SpendImages.btcdRV64DupN] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.RV64.Execute.FirstPush.switch then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.RV64.Execute.FirstPush.beforeSwitch, ``ISA.RV64.Execute.PushAfter.drop,
          ``ISA.RV64.Execute.DropAt.run, ``ISA.RV64.Execute.SwitchInputs.dropped,
          ``ISA.RV64.Execute.SwitchInputs.resume] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``ISA.RV64.Execute.AfterPush.switchInputs, ``ISA.RV64.Execute.SwitchInputs.run,
          ``ISA.RV64.Execute.switched_state, ``ISA.RV64.Execute.installed_fresh,
          ``ISA.RV64.Execute.selectNext, ``ISA.RV64.Execute.plainUnlocking,
          ``ISA.RV64.Execute.nextScript, ``ISA.RV64.Execute.selectLocking,
          ``ISA.RV64.Execute.ignoreDrop, ``ISA.RV64.Execute.placeLocking,
          ``ISA.RV64.Execute.clearTemporary, ``ISA.RV64.Execute.writeTemporary,
          ``ISA.RV64.Execute.copyLocking, ``ISA.RV64.Execute.installFirst,
          ``ISA.RV64.Execute.installLast, ``ISA.RV64.Execute.continueLocking,
          ``ISA.RV64.Execute.leaveMore, ``ISA.RV64.Execute.again] do
        unless used.contains part do throwError "{n} omits {part}"
      for part in [``ISA.RV64.Execute.resumeStep, ``ISA.RV64.Execute.PushAfter.nextStep,
          ``ISA.RV64.Execute.PushData.finish] do
        if used.contains part then throwError "{n} unexpectedly uses {part}"
    if n == ``ISA.RV64.Execute.returns_pushSequence then
      unless used.contains ``ISA.RV64.Execute.PushAfter.loopUntil do
        throwError "{n} bypasses the variable length loop"
      if used.contains ``ISA.RV64.Execute.stackExcess then
        throwError "{n} depends on the excess branch"
      for part in [``ISA.RV64.checked_of_decodeAt, ``ISA.RV64.returns_block,
          ``ISA.RV64.checked_arrives_block, ``ISA.RV64.Execute.executePushSequenceControl,
          ``ISA.RV64.Execute.FirstPush.sequenceControl,
          ``ISA.RV64.Execute.PushAfter.loopControl, ``ISA.RV64.Execute.PushAfter.condition,
          ``ISA.RV64.Execute.PushCondition.observe, ``ISA.RV64.Execute.PushItems.last,
          ``ISA.RV64.Execute.toPopTop, ``ISA.RV64.Execute.conditionEntry,
          ``ISA.RV64.Execute.conditionPlain, ``ISA.RV64.Execute.cleanDisabled,
          ``ISA.RV64.Execute.checkPopTop, ``ISA.RV64.Execute.AtPop.stackTop,
          ``ISA.RV64.Execute.popFromStack, ``ISA.RV64.Execute.popTop,
          ``ISA.RV64.Execute.popEntry, ``ISA.RV64.Execute.callNip, ``ISA.RV64.Execute.nipTop,
          ``ISA.RV64.Execute.nipEntry, ``ISA.RV64.Execute.nipIndexAt,
          ``ISA.RV64.Execute.nipLoadAt, ``ISA.RV64.Execute.slotAddress,
          ``ISA.RV64.Execute.leaveNip, ``ISA.RV64.Execute.leavePopPayload,
          ``ISA.RV64.Execute.PoppedStack.finish, ``ISA.RV64.Execute.PoppedStack.accept,
          ``ISA.RV64.Execute.PoppedStack.reject, ``ISA.RV64.Execute.pushSaved,
          ``ISA.RV64.Execute.PushSaved.stores, ``ISA.RV64.Execute.PushSaved.converted,
          ``ISA.RV64.Execute.requestFalse, ``ISA.RV64.Execute.convert,
          ``ISA.RV64.Execute.leaveFalse, ``ISA.RV64.Execute.leaveTrue,
          ``ISA.RV64.Execute.PushChecked.finish, ``ISA.RV64.Execute.leaveLoop,
          ``ISA.RV64.Execute.leaveWrapper, ``ISA.RV64.Execute.executePushVerdict,
          ``ISA.Spend.PushSequence.noTemplates, ``ISA.Spend.scriptCheck_pushSequence,
          ``ISA.RV64.Execute.castScan, ``ISA.RV64.NewEngine.returns_unlessHash,
          ``ISA.Spend.verifyScript_pushSequence, ``ISA.Spend.eval_pushSequence] do
        unless used.contains part do throwError "{n} does not include {part}"
      if used.contains ``ISA.RV64.Execute.FirstPush.finish then
        throwError "{n} unexpectedly uses the singleton verdict"
    if n == ``ISA.RV64.Execute.returns_payload then
      for part in [``ISA.RV64.Execute.newEngineFirstPush,
          ``ISA.RV64.NewEngine.returns_unlessHash, ``ISA.RV64.Execute.firstPush,
          ``ISA.RV64.Execute.ReadPath.push, ``ISA.RV64.Execute.dispatchPush,
          ``ISA.RV64.Execute.FirstPush.observed, ``ISA.RV64.Execute.castScan,
          ``ISA.RV64.Execute.AtPop.payload, ``ISA.RV64.Execute.FirstPush.finish,
          ``ISA.RV64.Execute.PoppedTrue.finishSaved, ``ISA.RV64.Execute.PoppedFalse.boxSaved,
          ``ISA.RV64.Execute.FalseCopy.finish, ``ISA.RV64.Execute.requestFalse,
          ``ISA.RV64.Execute.leaveTrue, ``ISA.RV64.Execute.leaveFalse,
          ``ISA.RV64.Execute.leaveWrapper, ``ISA.Spend.scriptCheck_payload,
          ``ISA.Spend.pushNoTemplates, ``ISA.RV64.checked_of_decodeAt, ``ISA.RV64.returns_block] do
        unless used.contains part do throwError "{n} does not include {part}"
      for part in [``ISA.RV64.Execute.leavePopEmpty, ``ISA.RV64.Execute.leavePopPositive] do
        if used.contains part then throwError "{n} unexpectedly uses {part}"
    if n == ``ISA.RV64.Execute.FirstPush.observed then
      for part in [``ISA.RV64.Execute.ReadPath.payloadView,
          ``ISA.RV64.Execute.AfterPush.singleton, ``ISA.RV64.Execute.AfterPush.toDrop,
          ``ISA.RV64.Execute.FirstPush.payloadDrop, ``ISA.RV64.Execute.stackLimit,
          ``ISA.RV64.Execute.terminalDone, ``ISA.RV64.Execute.DropAt.run,
          ``ISA.RV64.Execute.SingletonData.finishPayload, ``ISA.RV64.Execute.resumeStep,
          ``ISA.RV64.Execute.PayloadDone.check, ``ISA.RV64.Execute.PayloadCondition.observe,
          ``ISA.RV64.Execute.toPop, ``ISA.RV64.Execute.AtPop.payload,
          ``ISA.RV64.Execute.popPayload, ``ISA.RV64.Execute.nipOne,
          ``ISA.RV64.Execute.leavePopPayload, ``ISA.RV64.Execute.castScan,
          ``ISA.RV64.Execute.ViaConversion, ``ISA.RV64.returns_block,
          ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
      unless used.contains ``BtcLean.Script.castToBool do
        throwError "{n} omits the Script Boolean"
      if used.contains ``ISA.RV64.Execute.leavePopEmpty then
        throwError "{n} unexpectedly uses the empty pop"
    if n == ``ISA.RV64.Execute.FirstPush.sequence then
      unless (env.find? n).get!.getUsedConstantsAsSet.contains
          ``ISA.RV64.Execute.FirstPush.sequenceControl do
        throwError "{n} bypasses the checked implementation"
    if n == ``ISA.RV64.Execute.PushAfter.loop then
      unless (env.find? n).get!.getUsedConstantsAsSet.contains
          ``ISA.RV64.Execute.PushAfter.loopControl do
        throwError "{n} bypasses the checked implementation"
    if n == ``ISA.RV64.Execute.PushReady.dup then
      for (caller, parts) in [
          (``ISA.RV64.Execute.smallOpcode, [``ISA.RV64.Execute.eligibleOpcode]),
          (``ISA.RV64.Execute.nopOpcode, [``ISA.RV64.Execute.eligibleOpcode]),
          (``ISA.RV64.Execute.countNopAt, [``ISA.RV64.Execute.chargeAt]),
          (n, [``ISA.RV64.Execute.PushReady.dupHolding]),
          (``ISA.RV64.Execute.PushReady.dupHolding,
            [``ISA.RV64.Execute.DupReturned.keep,
             ``ISA.RV64.Execute.readStepOfRead, ``ISA.RV64.Execute.ReadPath.dup,
            ``ISA.RV64.Execute.DupReturned.after, ``ISA.RV64.Execute.PushItem.keep,
            ``ISA.RV64.Execute.ReadEffects.keepSlots, ``ISA.RV64.Execute.ReadEffects.keepControl]),
          (``ISA.RV64.Execute.ReadPath.dup,
            [``ISA.RV64.Execute.ReadPath.charge, ``ISA.RV64.Execute.CountedDispatch.dup]),
          (``ISA.RV64.Execute.ReadPath.charge, [``ISA.RV64.Execute.ReadPath.chargePassing]),
          (``ISA.RV64.Execute.ReadPath.chargePassing,
            [``ISA.RV64.Execute.ReadCall.countedInRange]),
          (``ISA.RV64.Execute.ReadCall.counted, [``ISA.RV64.Execute.ReadCall.countedInRange]),
          (``ISA.RV64.Execute.ReadCall.countedInRange,
            [``ISA.RV64.Execute.ReadCall.countedPassing]),
          (``ISA.RV64.Execute.ReadCall.countedPassing, [``ISA.RV64.Execute.opcodeEntry,
            ``ISA.RV64.Execute.eligibleOpcode, ``ISA.RV64.Execute.upperOpcode,
            ``ISA.RV64.Execute.chargeAt, ``ISA.RV64.Execute.active]),
          (``ISA.RV64.Execute.CountedDispatch.dup,
            [``ISA.RV64.Execute.dispatchDup, ``ISA.RV64.Execute.leaveOpcode,
             ``ISA.RV64.Execute.dupMemory_link]),
          (``ISA.RV64.Execute.dispatchDup, [``ISA.RV64.Execute.dispatchEntry,
            ``ISA.RV64.Execute.selectDup, ``ISA.RV64.Execute.dupOne,
            ``ISA.RV64.Execute.leaveDupDispatch, ``ISA.RV64.Execute.dupLink]),
          (``ISA.RV64.Execute.dupOne, [``ISA.RV64.Execute.dupEntry, ``ISA.RV64.Execute.dupRead,
            ``ISA.RV64.Execute.dupRoom, ``ISA.RV64.Execute.dupStore,
            ``ISA.RV64.Execute.leaveDup, ``ISA.RV64.Execute.dupSpills_links])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.RV64.Next.checked_readSlice, ``ISA.RV64.checked_of_decodeAt,
          ``ISA.RV64.returns_block, ``ISA.SpendImages.btcdRV64DupN,
          ``ISA.StackPush.write, ``ISA.RV64.Execute.dupMemory_count,
          ``ISA.RV64.Execute.dupPrior, ``ISA.RV64.Execute.dupSaved,
          ``ISA.RV64.Execute.dupFields, ``ISA.RV64.Execute.dupCharged_slice,
          ``ISA.RV64.Execute.dupKept] do
        unless used.contains part do throwError "{n} does not include {part}"
      for part in [``ISA.RV64.Execute.PushReady.pushControl, ``ISA.RV64.Execute.dispatchPush,
          ``ISA.RV64.Execute.nopOpcode, ``ISA.RV64.Execute.countNopAt,
          ``ISA.RV64.Execute.smallOpcode] do
        if used.contains part then throwError "{n} depends on {part}"
    if n == ``ISA.RV64.Execute.PushReady.push then
      unless (env.find? n).get!.getUsedConstantsAsSet.contains
          ``ISA.RV64.Execute.PushReady.pushControl do
        throwError "{n} bypasses the checked implementation"
    if n == ``ISA.RV64.Execute.PushAfter.condition then
      for part in [``ISA.RV64.Execute.PushAfter.pushData, ``ISA.RV64.Execute.PushAfter.drop,
          ``ISA.RV64.Execute.terminalDone, ``ISA.RV64.Execute.stackLimitPush,
          ``ISA.RV64.Execute.DropAt.run, ``ISA.RV64.Execute.PushData.dropped,
          ``ISA.RV64.Execute.PushData.finish, ``ISA.RV64.Execute.PushData.finished,
          ``ISA.RV64.Execute.PushDone.check, ``ISA.RV64.Execute.resumeStep,
          ``ISA.RV64.Execute.PushItems.keep, ``ISA.RV64.Execute.convert,
          ``ISA.RV64.checked_of_decodeAt, ``ISA.RV64.returns_block] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Execute.executePushSequence then
      unless (env.find? n).get!.getUsedConstantsAsSet.contains
          ``ISA.RV64.Execute.executePushSequenceControl do
        throwError "{n} bypasses the checked implementation"
      for part in [``ISA.RV64.Execute.firstPush, ``ISA.RV64.Execute.FirstPush.sequenceControl,
          ``ISA.RV64.Execute.PushAfter.loopControl, ``ISA.RV64.Execute.PushItems.keep,
          ``ISA.RV64.Execute.PushItems.append, ``ISA.RV64.Execute.PushItem.singleton,
          ``ISA.RV64.Execute.pushFits, ``ISA.RV64.Execute.PushReady.pushControl,
          ``ISA.RV64.Execute.PushAfter.nextStep, ``ISA.RV64.Execute.stackLimitPush,
          ``ISA.RV64.Execute.ReadPath.push, ``ISA.RV64.Execute.readStepOfRead,
          ``ISA.RV64.Execute.leaveMore, ``ISA.RV64.Execute.again, ``ISA.StackPush.previous,
          ``ISA.Spend.PushSequence.read, ``ISA.Spend.PushSequence.nil_iff,
          ``ISA.Spend.pushBounds, ``ISA.RV64.checked_of_decodeAt, ``ISA.RV64.returns_block] do
        unless used.contains part do throwError "{n} does not include {part}"
      for part in [``ISA.RV64.Execute.PushAfter.resumeControl,
          ``ISA.RV64.Execute.PushPath.afterControl, ``ISA.RV64.Execute.FirstPush.afterControl,
          ``ISA.RV64.Execute.PushControl.trans, ``ISA.RV64.Execute.AfterPush.control,
          ``ISA.RV64.Execute.AtStep.control, ``ISA.RV64.Execute.ReadEffects.pushFields,
          ``ISA.RV64.Execute.ReadEffects.refreshCalls,
          ``ISA.RV64.Execute.ReadEffects.refreshLive, ``ISA.RV64.Execute.dispatchPush,
          ``ISA.RV64.Execute.PushStack.atDepth, ``ISA.RV64.Execute.ReadEffects.priorSlots,
          ``ISA.RV64.Execute.priorSlots_index, ``ISA.RV64.Execute.PushItem.keep,
          ``ISA.RV64.Execute.moreBytes, ``ISA.RV64.Execute.readFirst] do
        unless used.contains part do throwError "{n} does not include {part}"
      if used.contains ``ISA.RV64.Execute.FirstPush.secondPush then
        throwError "{n} depends on a fixed pair of pushes"
    if n == ``ISA.RV64.Execute.FirstPush.secondPush then
      for part in [``ISA.RV64.Execute.FirstPush.after, ``ISA.RV64.Execute.PushPath.after,
          ``ISA.RV64.Execute.AfterPush.after, ``ISA.RV64.Execute.stackLimitPush,
          ``ISA.RV64.Execute.PushAfter.nextStep, ``ISA.RV64.Execute.PushAfter.updated,
          ``ISA.RV64.Execute.PushAfter.resumeLoop, ``ISA.RV64.Execute.moreBytes,
          ``ISA.RV64.Execute.leaveMore, ``ISA.RV64.Execute.again,
          ``ISA.RV64.Execute.PushItem.keep, ``ISA.RV64.Execute.AfterPush.item,
          ``ISA.RV64.Execute.priorSlots_index, ``ISA.RV64.Execute.ReadEffects.priorSlots,
          ``ISA.RV64.Execute.FirstPush.nextStep, ``ISA.RV64.Execute.readSuffix,
          ``ISA.RV64.Execute.PushReady.push, ``ISA.RV64.Execute.readStepOfRead,
          ``ISA.RV64.Execute.ReadPath.push, ``ISA.RV64.Execute.dispatchPush,
          ``ISA.RV64.Execute.ReadEffects.refreshCalls,
          ``ISA.RV64.Execute.ReadEffects.refreshLive, ``ISA.RV64.Execute.ReadEffects.pushFields,
          ``ISA.RV64.Execute.PushStack.atDepth, ``ISA.StackPush.previous,
          ``ISA.RV64.checked_of_decodeAt, ``ISA.RV64.returns_block] do
        unless used.contains part do throwError "{n} does not include {part}"
      for part in [``ISA.RV64.Execute.stackLimit, ``ISA.RV64.Execute.pushZero] do
        if used.contains part then throwError "{n} unexpectedly uses {part}"
    if n == ``ISA.RV64.Execute.newEngineFirstPush then
      for part in [``ISA.RV64.NewEngine.returns_unlessHash, ``ISA.RV64.Execute.firstPush,
          ``ISA.RV64.Execute.readFirst, ``ISA.RV64.Execute.readStep,
          ``ISA.RV64.Execute.pushStackOfReturn, ``ISA.RV64.Execute.AtStep.pushContext,
          ``ISA.RV64.Execute.ReadPath.push, ``ISA.RV64.Execute.dispatchPush,
          ``ISA.StackPush.fields, ``ISA.StackPush.previous, ``ISA.RV64.checked_of_decodeAt,
          ``ISA.RV64.returns_block] do
        unless used.contains part do throwError "{n} does not include {part}"
      for part in [``ISA.RV64.Execute.smallElement, ``ISA.RV64.Execute.pushZero] do
        if used.contains part then throwError "{n} unexpectedly uses {part}"
    if n == ``ISA.RV64.Execute.ReadPath.push then
      for part in [``ISA.RV64.Execute.ReadPath.dispatch, ``ISA.RV64.Execute.ReadCall.dispatch,
          ``ISA.RV64.Execute.boundedElement, ``ISA.RV64.Execute.dispatchEntry,
          ``ISA.RV64.Execute.selectPush, ``ISA.RV64.Execute.pushRoom,
          ``ISA.RV64.Execute.storePush, ``ISA.RV64.Execute.leavePush,
          ``ISA.RV64.Execute.PushDispatch.resume, ``ISA.RV64.Execute.PushStack.fields,
          ``ISA.RV64.Execute.PushStack.previous, ``ISA.RV64.Execute.afterPayload_byte,
          ``ISA.RV64.Execute.leaveOpcode, ``ISA.RV64.Execute.ReadEffects.header,
          ``ISA.RV64.Execute.ReadEffects.items, ``ISA.RV64.Execute.AfterPush.post,
          ``ISA.StackPush.fields, ``ISA.StackPush.previous, ``ISA.StackPush.framed,
          ``ISA.RV64.checked_of_decodeAt, ``ISA.RV64.returns_block] do
        unless used.contains part do throwError "{n} does not include {part}"
      for part in [``ISA.RV64.Execute.smallElement, ``ISA.RV64.Execute.pushZero] do
        if used.contains part then throwError "{n} unexpectedly uses {part}"
    if n == ``ISA.RV64.Execute.readFirst then
      for part in [``ISA.RV64.Execute.toStep, ``ISA.RV64.Execute.enter,
          ``ISA.RV64.Execute.firstStep, ``ISA.RV64.Execute.readStep,
          ``ISA.RV64.Execute.readStepOfRead, ``ISA.RV64.Execute.ReadLayout.ofParser,
          ``ISA.RV64.Execute.initialCounters, ``ISA.RV64.Execute.freshAtStep,
          ``ISA.RV64.Execute.firstInput, ``ISA.RV64.Execute.ReadEffects.savedCalls,
          ``ISA.RV64.Execute.ReadEffects.preserved,
          ``ISA.RV64.NewEngine.ParserImage.afterTables, ``ISA.RV64.NewEngine.Success.fresh,
          ``ISA.Spend.Parses.read, ``ISA.RV64.Execute.callNext,
          ``ISA.RV64.Execute.ReadLayout.slot, ``ISA.RV64.Execute.ReadLayout.input,
          ``ISA.RV64.Execute.ReadLayout.access, ``ISA.RV64.Execute.ToNext.readOfRead,
          ``ISA.RV64.Execute.ReadReturn.call, ``ISA.RV64.Execute.ReadReturn.post,
          ``ISA.RV64.Execute.ReadEffects.slots, ``ISA.RV64.Execute.ReadEffects.counters,
          ``ISA.RV64.Next.checked_readSlice, ``ISA.RV64.Next.checked_one,
          ``ISA.RV64.Next.PushAccess.branch, ``ISA.RV64.Next.checked_direct,
          ``ISA.RV64.Next.checked_length, ``ISA.RV64.Next.checked_payload,
          ``ISA.RV64.Next.checked_prefixed, ``ISA.Tokenizer.sliceHeader_one,
          ``ISA.Tokenizer.sliceHeader_direct, ``ISA.Tokenizer.sliceHeader_prefixed,
          ``ISA.RV64.returns_block, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Next.checked_of_read then
      unless used.contains ``ISA.RV64.Next.checked_readSlice do
        throwError "{n} omits the exact slice header"
      for part in [``ISA.RV64.Next.checked_one, ``ISA.RV64.Next.PushAccess.branch,
          ``ISA.RV64.Next.checked_direct, ``ISA.RV64.Next.checked_length,
          ``ISA.RV64.Next.checked_payload, ``ISA.RV64.Next.checked_prefixed,
          ``ISA.RV64.returns_block] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Parse.returns_complete then
      for part in [``ISA.RV64.Parse.firstNext, ``ISA.RV64.Parse.receiver, ``ISA.Spend.Parses.read,
          ``ISA.RV64.Parse.loop_complete, ``ISA.RV64.Parse.consume_read,
          ``ISA.RV64.Next.checked_of_read, ``ISA.RV64.Parse.repeatCall, ``ISA.RV64.Parse.exhausted,
          ``ISA.RV64.Next.checked_stopped, ``ISA.RV64.Parse.finish] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.NewEngine.Parsing.step then
      for part in [``ISA.RV64.NewEngine.requestParse, ``ISA.RV64.NewEngine.Parsing.run,
          ``ISA.RV64.Parse.returns_widthOne, ``ISA.RV64.NewEngine.advanceParse] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.NewEngine.parseScripts then
      for part in [``ISA.RV64.NewEngine.enterLoop, ``ISA.RV64.NewEngine.AtLoop.parseBoth,
          ``ISA.RV64.NewEngine.Parsing.step, ``ISA.RV64.NewEngine.exitParse] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.NewEngine.assign then
      for part in [``ISA.RV64.NewEngine.Initialized.index, ``ISA.RV64.NewEngine.assigned] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.NewEngine.requestMain then
      for part in [``ISA.RV64.NewEngine.StackSetup.size] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.NewEngine.requestAlt then
      for part in [``ISA.RV64.NewEngine.StackSetup.size] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.NewEngine.Parsed.toMain then
      for part in [``ISA.RV64.NewEngine.assign, ``ISA.RV64.NewEngine.requestMain] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.NewEngine.AtMain.toAlt then
      for part in [``ISA.RV64.NewEngine.installMain, ``ISA.RV64.NewEngine.requestAlt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.NewEngine.AtAlt.toTokenizer then
      for part in [``ISA.RV64.NewEngine.installAlt, ``ISA.RV64.NewEngine.skipWitness] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.NewEngine.initStacks then
      for part in [``ISA.RV64.NewEngine.parseScripts, ``ISA.RV64.NewEngine.Parsed.toMain,
          ``ISA.RV64.NewEngine.AtMain.toAlt, ``ISA.RV64.NewEngine.AtAlt.toTokenizer] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.NewEngine.AtTokenizer.select then
      for part in [``ISA.RV64.NewEngine.AtTokenizer.headers, ``ISA.RV64.NewEngine.selectHeader] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.NewEngine.clearTokenizer then
      for part in [``ISA.RV64.NewEngine.clear_adjacent] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.NewEngine.AtTokenizer.initialize then
      for part in [``ISA.RV64.NewEngine.AtTokenizer.select, ``ISA.RV64.NewEngine.clearTokenizer,
          ``ISA.RV64.NewEngine.fillTokenizer] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.NewEngine.AtCopy.finish then
      for part in [``ISA.RV64.NewEngine.copyTransaction, ``ISA.RV64.NewEngine.installIndex] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.NewEngine.Ready.finish then
      for part in [``ISA.RV64.NewEngine.completed_noWitness, ``ISA.RV64.NewEngine.leaveSuccess] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.NewEngine.returns_widthOne then
      for part in [``ISA.RV64.NewEngine.initStacks, ``ISA.RV64.NewEngine.AtTokenizer.initialize,
          ``ISA.RV64.NewEngine.AtCopy.finish, ``ISA.RV64.NewEngine.Ready.finish] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.NewEngine.returns_malformed_sig ||
        n == ``ISA.RV64.NewEngine.returns_malformed_pk then
      for part in [``ISA.RV64.NewEngine.InvalidInput.run, ``ISA.RV64.NewEngine.ErrorImage.after,
          ``ISA.RV64.Parse.returns_malformed, ``ISA.RV64.NewEngine.childAway,
          ``ISA.RV64.NewEngine.rejectParse, ``ISA.RV64.Next.checked_failed_read,
          ``ISA.Spend.scriptCheck_parseFailure, ``ISA.Spend.verifyScript_parseFailure,
          ``ISA.Spend.parses_of_eval_base, ``ISA.Spend.parses_of_run] do
        unless used.contains part do throwError "{n} does not include {part}"
      if n == ``ISA.RV64.NewEngine.returns_malformed_sig then
        unless used.contains ``ISA.RV64.NewEngine.enterParser do
          throwError "{n} omits the first constructor parser call"
      else
        for part in [``ISA.RV64.NewEngine.enterLoop, ``ISA.RV64.NewEngine.ParseInput.step,
            ``ISA.RV64.NewEngine.requestParse] do
          unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.NewEngine.returns_notPushOnly then
      for part in [``ISA.RV64.NewEngine.prepareChecks, ``ISA.RV64.NewEngine.requestEngine,
          ``ISA.RV64.NewEngine.ViaObject.append, ``ISA.RV64.NewEngine.BeforeChecks.toPush,
          ``ISA.RV64.NewEngine.reachHash, ``ISA.RV64.NewEngine.hashPointer,
          ``ISA.RV64.NewEngine.callPushOnly, ``ISA.RV64.NewEngine.AtPush.decline,
          ``ISA.RV64.NewEngine.PushErrorImage.after, ``ISA.RV64.NewEngine.ParserImage.afterTables,
          ``ISA.RV64.NewEngine.viaPush_of_false, ``ISA.RV64.NewEngine.Declined.reject,
          ``ISA.RV64.NewEngine.requestPushError, ``ISA.RV64.NewEngine.leavePushError,
          ``ISA.Spend.Copies.fields, ``ISA.Spend.scriptCheck_notPushOnly,
          ``ISA.RV64.PushOnly.returns_all, ``ISA.RV64.PushOnly.start,
          ``ISA.RV64.PushOnly.reachOrReturn,
          ``ISA.RV64.PushOnly.advance, ``ISA.RV64.PushOnly.testOpcode,
          ``ISA.RV64.PushOnly.returnError, ``ISA.RV64.PushOnly.failed,
          ``ISA.RV64.Next.checked_of_read, ``ISA.RV64.Next.checked_failed_read,
          ``ISA.RV64.Next.checked_concat, ``ISA.RV64.Next.checked_box_of_concat,
          ``ISA.RV64.Next.checked_publish_error, ``ISA.RV64.checked_arrives_block,
          ``ISA.RV64.checked_of_decodeAt, ``ISA.RV64.returns_block] do
        unless used.contains part do throwError "{n} does not include {part}"
      for part in [``ISA.RV64.NewEngine.installHeaders, ``ISA.RV64.Parse.returns_complete] do
        if used.contains part then throwError "{n} unexpectedly parses after rejection via {part}"
    if n == ``ISA.RV64.NewEngine.returns_hash then
      for part in [``ISA.RV64.NewEngine.parseScriptsHash,
          ``ISA.RV64.NewEngine.requestScriptsHash, ``ISA.RV64.NewEngine.ParsedWith.toMarkedMain,
          ``ISA.RV64.NewEngine.assignAtZero, ``ISA.RV64.NewEngine.FrameData.toMain,
          ``ISA.RV64.NewEngine.Marked.bytes, ``ISA.RV64.NewEngine.assigned_mark,
          ``ISA.RV64.NewEngine.requestMain, ``ISA.RV64.NewEngine.ParsedWith.markedStacks,
          ``ISA.RV64.NewEngine.AtMainWith.toAlt, ``ISA.RV64.NewEngine.installMain,
          ``ISA.RV64.NewEngine.requestAlt, ``ISA.RV64.NewEngine.AtAltWith.toTokenizer,
          ``ISA.RV64.NewEngine.installAlt, ``ISA.RV64.NewEngine.skipWitness,
          ``ISA.RV64.NewEngine.stacks_mark, ``ISA.RV64.NewEngine.AtTokenizerWith.finishHash,
          ``ISA.RV64.NewEngine.AtTokenizerWith.initialize,
          ``ISA.RV64.NewEngine.AtTokenizerWith.select, ``ISA.RV64.NewEngine.selectHeader,
          ``ISA.RV64.NewEngine.clearTokenizer, ``ISA.RV64.NewEngine.fillTokenizer,
          ``ISA.RV64.NewEngine.EngineBytes.token, ``ISA.RV64.NewEngine.AtCopyWith.finish,
          ``ISA.RV64.NewEngine.copyTransaction, ``ISA.RV64.NewEngine.installIndex,
          ``ISA.RV64.NewEngine.EngineBytes.transaction, ``ISA.RV64.NewEngine.completed_mark,
          ``ISA.RV64.NewEngine.ReadyWith.finish, ``ISA.RV64.NewEngine.leaveSuccess,
          ``ISA.RV64.NewEngine.ViaStacks.append, ``ISA.RV64.NewEngine.HashSuccess.marker,
          ``ISA.RV64.Parse.returns_complete, ``ISA.RV64.PushOnly.returns_preserving,
          ``ISA.RV64.Next.checked_of_read, ``ISA.RV64.checked_arrives_block,
          ``ISA.RV64.returns_block] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.NewEngine.parseScriptsHash then
      for part in [``ISA.RV64.NewEngine.requestScriptsHash,
          ``ISA.RV64.NewEngine.AtMarkedPair.toLoop, ``ISA.RV64.NewEngine.ObjectCall.toLoopWith,
          ``ISA.RV64.NewEngine.installHeaders, ``ISA.RV64.NewEngine.writtenHeaders,
          ``ISA.RV64.NewEngine.Marked.after, ``ISA.RV64.NewEngine.AtLoopWith.parseMarked,
          ``ISA.RV64.NewEngine.AtLoopWith.parsePair, ``ISA.RV64.NewEngine.ParseInput.step,
          ``ISA.RV64.NewEngine.ParseInput.run, ``ISA.RV64.NewEngine.requestParse,
          ``ISA.RV64.NewEngine.advanceParse, ``ISA.RV64.NewEngine.exitParse,
          ``ISA.RV64.NewEngine.Marked.marker, ``ISA.RV64.NewEngine.ViaPair.append,
          ``ISA.RV64.NewEngine.stepOfReturn, ``ISA.RV64.NewEngine.ParserImage.afterTables,
          ``ISA.RV64.Parse.returns_complete, ``ISA.RV64.PushOnly.returns_preserving,
          ``ISA.RV64.Next.checked_of_read, ``ISA.RV64.returns_block] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.NewEngine.requestScriptsHash then
      for part in [``ISA.RV64.NewEngine.ViaObject.append, ``ISA.RV64.NewEngine.prepareChecks,
          ``ISA.RV64.NewEngine.pushBottom, ``ISA.RV64.NewEngine.ParseInput.pushAccess,
          ``ISA.RV64.NewEngine.ParseInput.runPushOnly, ``ISA.RV64.NewEngine.reachHash,
          ``ISA.RV64.NewEngine.callPushOnly, ``ISA.RV64.NewEngine.Spills.afterPush,
          ``ISA.RV64.NewEngine.BeforeChecks.toPush, ``ISA.RV64.NewEngine.AtPush.run,
          ``ISA.RV64.NewEngine.markHash, ``ISA.RV64.NewEngine.AfterPush.requestPair,
          ``ISA.RV64.NewEngine.hashPointer, ``ISA.RV64.NewEngine.inspectHash,
          ``ISA.RV64.PushOnly.returns_preserving, ``ISA.RV64.Scan.incomingLink,
          ``ISA.RV64.Next.checked_stopped,
          ``ISA.RV64.Next.checked_of_read, ``ISA.RV64.NewEngine.ParserImage.afterTables,
          ``ISA.RV64.checked_of_decodeAt, ``ISA.RV64.returns_block] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.NewEngine.hashPointer then
      for part in [``ISA.RV64.NewEngine.inspectHash, ``ISA.RV64.Verify.P2SH.matches_of_bytes] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.BuildWitness.run then
      for part in [``ISA.RV64.BuildWitness.test_none, ``ISA.RV64.BuildWitness.callTest,
          ``ISA.RV64.BuildWitness.returns_none, ``ISA.RV64.BuildWitness.Saved.afterTest,
          ``ISA.RV64.BuildWitness.reject, ``ISA.RV64.BuildWitness.ViaTest.trace,
          ``ISA.RV64.BuildWitness.unexpected, ``ISA.RV64.BuildWitness.requestBox,
          ``ISA.RV64.BuildWitness.leave, ``ISA.Spend.Copies.fields,
          ``ISA.RV64.BuildWitness.boxOutside, ``ISA.RV64.BuildWitness.Image.after,
          ``ISA.RV64.BuildWitness.caller, ``ISA.RV64.BuildWitness.region,
          ``ISA.RV64.BuildWitness.separate, ``ISA.SpendImages.btcdRV64BuildWitnessProgram,
          ``ISA.SpendImages.btcdRV64IsWitnessProgram, ``ISA.TokenizerImages.btcdRV64ConvT,
          ``ISA.TokenizerImages.btcdRV64ConvTTrampoline,
          ``ISA.TokenizerImages.btcdRV64ErrorITab, ``ISA.RV64.checked_of_decodeAt,
          ``ISA.RV64.returns_block] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.NewEngine.returns_witnessAbsent then
      for part in [``ISA.RV64.NewEngine.parseUnlessHash,
          ``ISA.RV64.NewEngine.ParseInput.outsideHash, ``ISA.RV64.NewEngine.AtLoop.parsePair,
          ``ISA.RV64.Parse.returns_complete, ``ISA.RV64.NewEngine.AtAltWith.toWitness,
          ``ISA.RV64.NewEngine.callWitness, ``ISA.RV64.NewEngine.AtAlt.toBuildWithFrame,
          ``ISA.RV64.NewEngine.installAlt, ``ISA.Spend.Entry.WitnessFields.after,
          ``ISA.RV64.NewEngine.stacksModel_unmarked, ``ISA.RV64.BuildWitness.callTestWith,
          ``ISA.RV64.BuildWitness.SavedWith.afterTest, ``ISA.RV64.BuildWitness.testResources,
          ``ISA.RV64.BuildWitness.returns_none, ``ISA.RV64.BuildWitness.witnessBranch,
          ``ISA.RV64.BuildWitness.leaveNil, ``ISA.RV64.BuildWitness.returns_absent,
          ``ISA.RV64.NewEngine.FrameData.afterWitness, ``ISA.RV64.NewEngine.resumeWitness,
          ``ISA.RV64.NewEngine.AtTokenizer.initialize, ``ISA.RV64.NewEngine.AtCopy.finish,
          ``ISA.RV64.NewEngine.Ready.finish, ``ISA.RV64.NewEngine.copyTransaction,
          ``ISA.RV64.NewEngine.leaveSuccess, ``ISA.RV64.checked_of_decodeAt,
          ``ISA.RV64.checked_arrives_block, ``ISA.RV64.returns_block,
          ``ISA.SpendImages.btcdRV64BuildWitnessProgram,
          ``ISA.SpendImages.btcdRV64IsWitnessProgram] do
        unless used.contains part do throwError "{n} does not include {part}"
      for part in [``ISA.RV64.NewEngine.skipWitness, ``ISA.RV64.NewEngine.AtAltWith.toTokenizer,
          ``ISA.RV64.BuildWitness.requestBox, ``ISA.RV64.BuildWitness.run,
          ``ISA.RV64.NewEngine.returnUnexpected, ``ISA.RV64.NewEngine.leaveWitness,
          ``ISA.RV64.NewEngine.WitnessRuntime, ``ISA.RV64.BuildWitness.Image] do
        if used.contains part then throwError "{n} unexpectedly follows {part}"
    if n == ``ISA.RV64.NewEngine.returns_unexpected then
      for part in [``ISA.RV64.NewEngine.requestScriptsUnlessHash,
          ``ISA.RV64.NewEngine.ParseInput.outsideHash, ``ISA.RV64.NewEngine.AtLoop.parsePair,
          ``ISA.RV64.Parse.returns_complete, ``ISA.RV64.NewEngine.AtAltWith.toWitness,
          ``ISA.RV64.NewEngine.callWitness, ``ISA.RV64.NewEngine.AtAlt.toBuild,
          ``ISA.RV64.NewEngine.installAlt, ``ISA.Spend.Entry.WitnessFields.after,
          ``ISA.RV64.NewEngine.parseUnlessHash, ``ISA.RV64.NewEngine.witnessBounds,
          ``ISA.RV64.NewEngine.stacksModel_unmarked, ``ISA.RV64.BuildWitness.run,
          ``ISA.RV64.NewEngine.returnUnexpected, ``ISA.RV64.NewEngine.leaveWitness,
          ``ISA.RV64.checked_of_decodeAt, ``ISA.RV64.returns_block] do
        unless used.contains part do throwError "{n} does not include {part}"
      for part in [``ISA.RV64.NewEngine.skipWitness, ``ISA.RV64.NewEngine.AtAltWith.toTokenizer] do
        if used.contains part then throwError "{n} unexpectedly follows {part}"
    if n == ``ISA.RV64.NewEngine.returns_unlessHash then
      for part in [``ISA.RV64.NewEngine.inspectHash, ``ISA.RV64.Verify.P2SH.matches_of_bytes,
          ``ISA.RV64.NewEngine.requestPairUnlessHash, ``ISA.RV64.NewEngine.OutsideHash.saved,
          ``ISA.RV64.NewEngine.requestScriptsUnlessHash, ``ISA.RV64.NewEngine.ParseInput.outsideHash,
          ``ISA.RV64.NewEngine.AtLoop.parsePair, ``ISA.RV64.Parse.returns_complete,
          ``ISA.RV64.NewEngine.AtAlt.toTokenizer, ``ISA.RV64.NewEngine.Ready.finish] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.NewEngine.returns_complete then
      unless used.contains ``ISA.RV64.NewEngine.returns_unlessHash do
        throwError "{n} omits the template generalization"
      for part in [``ISA.RV64.NewEngine.enterLoop, ``ISA.RV64.NewEngine.AtLoop.parsePair,
          ``ISA.RV64.NewEngine.ParseInput.step, ``ISA.RV64.NewEngine.stepOfReturn,
          ``ISA.RV64.NewEngine.ParseInput.run, ``ISA.RV64.Parse.returns_complete,
          ``ISA.RV64.NewEngine.Parsed.toMain, ``ISA.RV64.NewEngine.AtMain.toAlt,
          ``ISA.RV64.NewEngine.AtAlt.toTokenizer, ``ISA.RV64.NewEngine.AtTokenizer.initialize,
          ``ISA.RV64.NewEngine.AtCopy.finish, ``ISA.RV64.NewEngine.Ready.finish] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Execute.toStep then
      for part in [``ISA.RV64.Execute.ordinary, ``ISA.RV64.Execute.enter, ``ISA.RV64.Execute.firstStep] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Execute.AtStep.toNext then
      for part in [``ISA.RV64.Execute.callNext, ``ISA.RV64.NewEngine.Success.headers] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Execute.firstNext then
      for part in [``ISA.RV64.Execute.toStep, ``ISA.RV64.Execute.AtStep.toNext,
          ``ISA.RV64.Execute.objectsClear, ``ISA.RV64.Execute.enough] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Execute.ToNext.run then
      for part in [``ISA.RV64.Execute.nextAccess, ``ISA.RV64.Execute.freshAtNext,
          ``ISA.RV64.Next.checked_one] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Execute.FirstToken.call then
      for part in [``ISA.RV64.Execute.afterNext_receiver] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Execute.firstOpcode then
      for part in [``ISA.RV64.Execute.firstNext, ``ISA.RV64.Execute.ToNext.run,
          ``ISA.RV64.Execute.FirstToken.call] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Execute.AtOpcode.dispatch then
      for part in [``ISA.RV64.Execute.opcodeEntry, ``ISA.RV64.Execute.smallOpcode,
          ``ISA.RV64.Execute.smallElement, ``ISA.RV64.Execute.dispatchContext,
          ``ISA.RV64.Execute.active] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Execute.firstDispatch then
      for part in [``ISA.RV64.Execute.firstOpcode, ``ISA.RV64.Execute.AtOpcode.dispatch] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Execute.dispatchZero then
      for part in [``ISA.RV64.Execute.dispatchEntry, ``ISA.RV64.Execute.selectZero,
          ``ISA.RV64.Execute.skipGrowth, ``ISA.RV64.Execute.pushZero, ``ISA.RV64.Execute.leaveZero] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Execute.returns_zeroNops then
      for part in [``ISA.RV64.NewEngine.Parsing.outsideHash,
          ``ISA.RV64.NewEngine.returns_widthOneUnlessHash, ``ISA.RV64.Execute.nopOpcode,
          ``ISA.RV64.Execute.countNopAt, ``ISA.RV64.Execute.nopAt_kept,
          ``ISA.RV64.Execute.nopInspectAt_read, ``ISA.RV64.Execute.afterNopAt_read,
          ``ISA.RV64.Execute.afterNopAt_links, ``ISA.RV64.Execute.SavedCalls.refreshed,
          ``ISA.RV64.Execute.afterNopAt_slot, ``ISA.RV64.Execute.StepData.throughNopAt,
          ``ISA.RV64.Execute.OpcodeCall.nopWith, ``ISA.RV64.Execute.NopCallAt.finishWith,
          ``ISA.RV64.Execute.firstNop, ``ISA.RV64.Execute.NopReady.run,
          ``ISA.RV64.Execute.afterNop_index, ``ISA.RV64.Execute.NopReady.check,
          ``ISA.RV64.Execute.StepData.index, ``ISA.RV64.Execute.signedLength,
          ``ISA.RV64.Execute.NopChecked.advance, ``ISA.RV64.Execute.NopReady.loop,
          ``ISA.RV64.Execute.NopChecked.drop, ``ISA.RV64.Execute.zeroNopsDropped,
          ``ISA.RV64.Execute.executeZeroNops, ``ISA.RV64.NewEngine.requestScriptsUnlessHash,
          ``ISA.RV64.NewEngine.requestPairUnlessHash, ``ISA.RV64.NewEngine.AtLoop.parseBoth,
          ``ISA.RV64.Verify.P2SH.matches_of_bytes, ``ISA.RV64.Execute.firstZero,
          ``ISA.RV64.Execute.AfterZero.more, ``ISA.RV64.Execute.moreBytes,
          ``ISA.RV64.Execute.repeatStep, ``ISA.RV64.Execute.leaveMore, ``ISA.RV64.Execute.again,
          ``ISA.RV64.Execute.ToNext.runAt, ``ISA.RV64.Execute.TokenAt.call,
          ``ISA.RV64.Execute.callNext, ``ISA.RV64.Next.checked_one,
          ``ISA.RV64.Execute.dispatchEntry, ``ISA.RV64.Execute.nopRange,
          ``ISA.RV64.Execute.nopTarget, ``ISA.RV64.Execute.nopPlain,
          ``ISA.RV64.Execute.leaveNop, ``ISA.RV64.Execute.leaveOpcode,
          ``ISA.RV64.Execute.stackLimit, ``ISA.RV64.Execute.terminalDone,
          ``ISA.RV64.Execute.StepData.dropped, ``ISA.RV64.Execute.DropAt.run,
          ``ISA.RV64.Execute.requestDrop, ``ISA.RV64.Execute.DropRequest.finish,
          ``ISA.RV64.Execute.convert, ``ISA.RV64.Execute.leaveDrop,
          ``ISA.RV64.Execute.resumeStep, ``ISA.RV64.Execute.StepData.finish,
          ``ISA.RV64.Execute.StepDone.check, ``ISA.RV64.Execute.AtCondition.observe,
          ``ISA.RV64.Execute.Observed.box, ``ISA.RV64.Execute.FalseCopy.finish,
          ``ISA.RV64.Execute.leaveFalse, ``ISA.RV64.Execute.leaveLoop,
          ``ISA.RV64.Execute.leaveWrapper, ``ISA.Spend.eval_zeroNops,
          ``ISA.Spend.verifyScript_zeroNops, ``ISA.Spend.scriptCheck_zeroNops,
          ``ISA.RV64.checked_of_decodeAt, ``ISA.RV64.returns_block] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Execute.returns_zeroNop then
      for part in [``ISA.RV64.NewEngine.returns_widthOne, ``ISA.RV64.Execute.secondOpcode,
          ``ISA.RV64.Execute.SecondOpcode.nop, ``ISA.RV64.Execute.opcodeEntry,
          ``ISA.RV64.Execute.nopOpcode, ``ISA.RV64.Execute.countNop, ``ISA.RV64.Execute.active,
          ``ISA.RV64.Execute.NopCall.finish, ``ISA.RV64.Execute.dispatchEntry,
          ``ISA.RV64.Execute.nopRange, ``ISA.RV64.Execute.nopTarget,
          ``ISA.RV64.Execute.nopPlain, ``ISA.RV64.Execute.leaveNop,
          ``ISA.RV64.Execute.leaveOpcode, ``ISA.RV64.Execute.StepData.throughNop,
          ``ISA.RV64.Execute.zeroNop, ``ISA.RV64.Execute.AfterNop.drop,
          ``ISA.RV64.Execute.stackLimit, ``ISA.RV64.Execute.terminalDone,
          ``ISA.RV64.Execute.zeroNopDropped, ``ISA.RV64.Execute.DropAt.run,
          ``ISA.RV64.Execute.StepData.dropped, ``ISA.RV64.Execute.requestDrop,
          ``ISA.RV64.Execute.DropRequest.finish, ``ISA.RV64.Execute.convert,
          ``ISA.RV64.Execute.leaveDrop, ``ISA.RV64.Execute.resumeStep,
          ``ISA.RV64.Execute.zeroNopObserved, ``ISA.RV64.Execute.StepData.finish,
          ``ISA.RV64.Execute.StepDone.check, ``ISA.RV64.Execute.AtCondition.observe,
          ``ISA.RV64.Execute.Observed.box, ``ISA.RV64.Execute.FalseCopy.finish,
          ``ISA.RV64.Execute.executeZeroNop, ``ISA.RV64.Execute.leaveFalse,
          ``ISA.RV64.Execute.leaveLoop, ``ISA.RV64.Execute.leaveWrapper,
          ``ISA.Spend.eval_zeroNop, ``ISA.Spend.verifyScript_zeroNop,
          ``ISA.Spend.scriptCheck_zeroNop, ``ISA.RV64.checked_of_decodeAt,
          ``ISA.RV64.returns_block] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Execute.secondOpcode then
      for part in [``ISA.RV64.Execute.secondNext, ``ISA.RV64.Execute.firstZero,
          ``ISA.RV64.Execute.AfterZero.more, ``ISA.RV64.Execute.stackLimit,
          ``ISA.RV64.Execute.moreBytes, ``ISA.RV64.Execute.repeatStep,
          ``ISA.RV64.Execute.repeat_data, ``ISA.RV64.Execute.leaveMore,
          ``ISA.RV64.Execute.again, ``ISA.RV64.Execute.callNext, ``ISA.RV64.Execute.second_view,
          ``ISA.RV64.Execute.first_ordinal, ``ISA.RV64.Execute.ToNext.runAt,
          ``ISA.RV64.Execute.TokenAt.call, ``ISA.RV64.Next.checked_one,
          ``ISA.RV64.checked_of_decodeAt, ``ISA.RV64.returns_block] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Execute.firstZero then
      for part in [``ISA.RV64.Execute.firstDispatch, ``ISA.RV64.Execute.DispatchCall.zero,
          ``ISA.RV64.Execute.dispatchZero, ``ISA.RV64.Execute.ZeroDispatched.resume,
          ``ISA.RV64.Execute.leaveZero, ``ISA.RV64.Execute.leaveOpcode] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Execute.dropAfterZero then
      for part in [``ISA.RV64.Execute.firstZero, ``ISA.RV64.Execute.AfterZero.drop,
          ``ISA.RV64.Execute.stackLimit, ``ISA.RV64.Execute.singleDone] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Execute.zeroDropped then
      for part in [``ISA.RV64.Execute.dropAfterZero, ``ISA.RV64.Execute.DropCall.run,
          ``ISA.RV64.Execute.requestDrop, ``ISA.RV64.Execute.DropRequest.finish,
          ``ISA.RV64.Execute.convert, ``ISA.RV64.Execute.leaveDrop] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Execute.resumeStep then
      for part in [``ISA.RV64.Execute.ignoreDrop, ``ISA.RV64.Execute.plainScript,
          ``ISA.RV64.Execute.finishScript, ``ISA.RV64.Execute.leaveStep] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Execute.zeroCondition then
      for part in [``ISA.RV64.Execute.zeroDropped, ``ISA.RV64.Execute.Dropped.finish,
          ``ISA.RV64.Execute.resumeStep, ``ISA.RV64.Execute.leaveStep, ``ISA.RV64.Execute.StepDone.check] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Execute.nipOne then
      for part in [``ISA.RV64.Execute.nipEntry, ``ISA.RV64.Execute.nipIndex,
          ``ISA.RV64.Execute.nipLoad, ``ISA.RV64.Execute.leaveNip] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Execute.popEmpty then
      for part in [``ISA.RV64.Execute.popEntry, ``ISA.RV64.Execute.callNip, ``ISA.RV64.Execute.nipOne,
          ``ISA.RV64.Execute.popOne, ``ISA.RV64.Execute.leavePopEmpty] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Execute.toPop then
      for part in [``ISA.RV64.Execute.conditionEntry, ``ISA.RV64.Execute.conditionPlain,
          ``ISA.RV64.Execute.cleanOne, ``ISA.RV64.Execute.checkPop] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Execute.zeroObserved then
      for part in [``ISA.RV64.Execute.zeroCondition, ``ISA.RV64.Execute.AtCondition.observe,
          ``ISA.RV64.Execute.toPop, ``ISA.RV64.Execute.AtPop.empty,
          ``ISA.RV64.Execute.popEmpty, ``ISA.RV64.Execute.nipOne] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Execute.Observed.box then
      for part in [``ISA.RV64.Execute.requestFalse, ``ISA.RV64.Execute.convert] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Execute.executeZero then
      for part in [``ISA.RV64.Execute.zeroObserved, ``ISA.RV64.Execute.Observed.box,
          ``ISA.RV64.Execute.FalseCopy.finish, ``ISA.RV64.Execute.leaveFalse,
          ``ISA.RV64.Execute.leaveLoop, ``ISA.RV64.Execute.leaveWrapper] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Execute.returns_zero then
      for part in [``ISA.RV64.Execute.executeZero,
          ``ISA.RV64.NewEngine.returns_widthOne,
          ``ISA.Spend.scriptCheck_zero] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Execute.encodeFirst then
      for part in [``ISA.RV64.Execute.encodeNumber, ``ISA.RV64.Execute.numberSlice,
          ``ISA.RV64.Execute.numberRoom] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Execute.finishNumber then
      for part in [``ISA.RV64.Execute.encodeFirst, ``ISA.RV64.Execute.pushNumber,
          ``ISA.RV64.Execute.leavePushInt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Execute.DispatchCall.positive then
      for part in [``ISA.RV64.Execute.dispatchEntry, ``ISA.RV64.Execute.selectPositive] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Execute.AtNumber.request then
      for part in [``ISA.RV64.Execute.requestNumber, ``ISA.RV64.Execute.numberJump] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Execute.returnNumber then
      for part in [``ISA.RV64.Execute.finishNumber, ``ISA.RV64.Execute.encodeFirst,
          ``ISA.RV64.Execute.pushNumber, ``ISA.RV64.Execute.leavePushInt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Execute.firstPushed then
      for part in [``ISA.RV64.Execute.firstDispatch, ``ISA.RV64.Execute.DispatchCall.positive,
          ``ISA.RV64.Execute.AtNumber.request, ``ISA.RV64.Execute.returnNumber] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Execute.firstPositive then
      for part in [``ISA.RV64.Execute.firstPushed, ``ISA.RV64.Execute.Pushed.resume,
          ``ISA.RV64.Execute.leavePositive, ``ISA.RV64.Execute.leaveOpcode,
          ``ISA.RV64.Execute.Numbered.fields, ``ISA.RV64.Execute.Numbered.links] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Execute.AfterPositive.drop then
      for part in [``ISA.RV64.Execute.stackLimit, ``ISA.RV64.Execute.singleDone,
          ``ISA.RV64.Execute.Numbered.counts, ``ISA.RV64.Execute.Numbered.saved] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Execute.AfterPositive.dropped then
      for part in [``ISA.RV64.Execute.AfterPositive.drop, ``ISA.RV64.Execute.DropCall.run] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Execute.Dropped.positive then
      for part in [``ISA.RV64.Execute.resumeStep, ``ISA.RV64.Execute.leaveStep,
          ``ISA.RV64.Execute.PositiveData.complete] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Execute.positiveCondition then
      for part in [``ISA.RV64.Execute.firstPositive, ``ISA.RV64.Execute.AfterPositive.dropped,
          ``ISA.RV64.Execute.AfterPositive.data, ``ISA.RV64.Execute.Dropped.positive,
          ``ISA.RV64.Execute.PositiveDone.check] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Execute.popPositive then
      for part in [``ISA.RV64.Execute.popOne, ``ISA.RV64.Execute.nipOne,
          ``ISA.RV64.Execute.leavePopPositive] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Execute.PositiveCondition.observe then
      for part in [``ISA.RV64.Execute.toPop, ``ISA.RV64.Execute.AtPop.positive,
          ``ISA.RV64.Execute.popPositive, ``ISA.RV64.Execute.leavePopPositive] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Execute.PoppedTrue.finish then
      for part in [``ISA.RV64.Execute.leaveTrue, ``ISA.RV64.Execute.leaveLoop,
          ``ISA.RV64.Execute.leaveWrapper, ``ISA.RV64.Execute.popLinks] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.EngineWitness.positiveRun then
      for part in [``ISA.RV64.EngineWitness.positiveEntry, ``ISA.RV64.EngineWitness.setup,
          ``ISA.RV64.EngineWitness.positiveCalls, ``ISA.RV64.EngineWitness.numberAllocation,
          ``ISA.RV64.EngineWitness.conversion, ``ISA.RV64.EngineWitness.tables,
          ``ISA.RV64.NewEngine.returns_widthOne, ``ISA.RV64.Execute.executePositive,
          ``ISA.RV64.returns_block, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.EngineWitness.dropReadbacks then
      for part in [``ISA.RV64.EngineWitness.positiveRun, ``ISA.RV64.EngineWitness.errorSize,
          ``ISA.RV64.EngineWitness.dropMessage, ``ISA.RV64.EngineWitness.numberReply,
          ``ISA.Spend.Copies.fields] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.EngineWitness.ZeroNop.readbacks then
      for part in [``ISA.RV64.EngineWitness.ZeroNop.agrees,
          ``ISA.RV64.EngineWitness.ZeroNop.rejected, ``ISA.RV64.EngineWitness.ZeroNop.calls,
          ``ISA.RV64.EngineWitness.ZeroNop.rejectLive, ``ISA.RV64.EngineWitness.ZeroNop.setup,
          ``ISA.RV64.EngineWitness.ZeroNop.stackSetup, ``ISA.RV64.EngineWitness.ZeroNop.entry,
          ``ISA.RV64.EngineWitness.ZeroNop.unlocking, ``ISA.RV64.EngineWitness.ZeroNop.locking,
          ``ISA.RV64.EngineWitness.ZeroNop.tables, ``ISA.RV64.EngineWitness.ZeroNop.errorSize,
          ``ISA.RV64.EngineWitness.ZeroNop.falseMessage,
          ``ISA.RV64.EngineWitness.ZeroNop.dropMessage, ``ISA.RV64.EngineWitness.conversion,
          ``ISA.RV64.EngineWitness.returnedPtrs, ``ISA.RV64.NewEngine.returns_widthOne,
          ``ISA.RV64.Execute.returns_zeroNop, ``ISA.RV64.Execute.executeZeroNop,
          ``ISA.RV64.Execute.zeroNopDropped, ``ISA.RV64.Execute.AfterNop.drop,
          ``ISA.RV64.checked_of_decodeAt, ``ISA.RV64.returns_block,
          ``ISA.Spend.ZeroNopExample.falseText_size, ``ISA.Spend.ZeroNopExample.rejected,
          ``ISA.Spend.scriptCheck_zeroNop] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.EngineWitness.agrees then
      for part in [``ISA.RV64.EngineWitness.positiveEntry, ``ISA.RV64.Execute.returns_positive,
          ``ISA.Spend.scriptCheck_positive, ``ISA.Spend.PositiveExample.ordered,
          ``ISA.Spend.PositiveExample.selected, ``ISA.Spend.PositiveExample.spent,
          ``ISA.Spend.PositiveExample.sig, ``ISA.Spend.PositiveExample.pk,
          ``ISA.Spend.PositiveExample.allowed] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Execute.executePositive then
      for part in [``ISA.RV64.Execute.positiveCondition,
          ``ISA.RV64.Execute.PositiveCondition.observe,
          ``ISA.RV64.Execute.PoppedTrue.finish] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Execute.returns_zeroOverLimit then
      for part in [``ISA.RV64.Execute.nopCountedAt_slot, ``ISA.RV64.Execute.OpcodeCall.nopTest,
          ``ISA.RV64.Execute.NopReady.through, ``ISA.RV64.Execute.overStores_framed,
          ``ISA.RV64.Execute.overStores_fields, ``ISA.RV64.Execute.countOverLimit,
          ``ISA.RV64.Execute.leaveOver, ``ISA.RV64.Execute.leaveStepError,
          ``ISA.RV64.Execute.leaveLoopError, ``ISA.RV64.Execute.overLinks,
          ``ISA.RV64.Execute.SingletonReady.overFields, ``ISA.RV64.Execute.OverLive.kept,
          ``ISA.RV64.Execute.SingletonReady.boxOver, ``ISA.RV64.Execute.OverCopy.finish,
          ``ISA.RV64.Execute.firstNop, ``ISA.RV64.Execute.firstZero,
          ``ISA.RV64.Execute.NopChecked.advance, ``ISA.RV64.Execute.NopReady.check,
          ``ISA.RV64.Execute.countNopAt, ``ISA.RV64.Execute.nopOpcode,
          ``ISA.RV64.Execute.moreBytes, ``ISA.RV64.Execute.leaveMore, ``ISA.RV64.Execute.again,
          ``ISA.RV64.Execute.SingletonReady.token, ``ISA.RV64.Execute.TokenAt.call,
          ``ISA.RV64.Execute.convert, ``ISA.RV64.Execute.leaveWrapper,
          ``ISA.RV64.Next.checked_one, ``ISA.RV64.Execute.executeZeroOverLimit,
          ``ISA.RV64.NewEngine.returns_widthOneUnlessHash,
          ``ISA.RV64.NewEngine.AtLoop.parseBoth, ``ISA.Spend.eval_zeroOverLimit,
          ``ISA.Spend.verifyScript_zeroOverLimit, ``ISA.Spend.scriptCheck_zeroOverLimit] do
        unless used.contains part do throwError "{n} does not include {part}"
      for part in [``ISA.RV64.Execute.requestDrop, ``ISA.RV64.Execute.DropAt.run,
          ``ISA.RV64.Execute.Observed.box, ``ISA.RV64.Execute.FalseCopy.finish,
          ``ISA.RV64.Execute.leaveLoop, ``ISA.RV64.Execute.requestFalse] do
        if used.contains part then throwError "{n} unexpectedly follows {part}"
    if n == ``ISA.RV64.Execute.returns_numberOverLimit then
      for part in [``ISA.RV64.Execute.executeNumberOverLimit, ``ISA.RV64.Execute.firstNumber,
          ``ISA.RV64.Execute.AtNumber.request, ``ISA.RV64.Execute.returnNumber,
          ``ISA.RV64.Execute.Pushed.resume, ``ISA.RV64.Execute.AfterPositive.checked,
          ``ISA.RV64.Execute.SingletonChecked.through,
          ``ISA.RV64.Execute.SingletonChecked.advance, ``ISA.RV64.Execute.SingletonReady.run,
          ``ISA.RV64.Execute.SingletonReady.token, ``ISA.RV64.Execute.OpcodeCall.nopTest,
          ``ISA.RV64.Execute.countNopAt, ``ISA.RV64.Execute.countOverLimit,
          ``ISA.RV64.Execute.SingletonReady.boxOver, ``ISA.RV64.Execute.overLinks,
          ``ISA.RV64.Execute.SingletonReady.overFields, ``ISA.RV64.Execute.OverLive.kept,
          ``ISA.RV64.Execute.convert, ``ISA.RV64.Execute.OverCopy.finish,
          ``ISA.RV64.Execute.leaveOver, ``ISA.RV64.Execute.leaveStepError,
          ``ISA.RV64.Execute.leaveLoopError, ``ISA.RV64.Execute.leaveWrapper,
          ``ISA.RV64.Next.checked_one, ``ISA.RV64.NewEngine.returns_widthOneUnlessHash,
          ``ISA.RV64.NewEngine.AtLoop.parseBoth, ``ISA.Spend.noTemplates_numberSuffix,
          ``ISA.Spend.eval_numberOverLimit, ``ISA.Spend.verifyScript_numberOverLimit,
          ``ISA.Spend.scriptCheck_numberOverLimit] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Execute.returns_numberSuffixAbsent then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.RV64.NewEngine.returns_witnessAbsent,
          ``ISA.RV64.Execute.executeNumberSuffix, ``ISA.Spend.noTemplates_numberSuffix,
          ``ISA.Spend.scriptCheck_numberSuffix] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``ISA.RV64.BuildWitness.returns_absent, ``ISA.Spend.Entry.WitnessFields.after,
          ``ISA.RV64.Execute.SingletonChecked.loop, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} missing transitive edge to {part}"
      for part in [``ISA.RV64.NewEngine.skipWitness, ``ISA.RV64.NewEngine.returns_unexpected,
          ``ISA.RV64.Execute.returns_numberSuffix] do
        if used.contains part then throwError "{n} unexpectedly uses {part}"
    if n == ``ISA.RV64.Execute.returns_numberSuffix then
      for part in [``ISA.RV64.Execute.repeatSingleton,
          ``ISA.RV64.Execute.SingletonData.throughNopAt,
          ``ISA.RV64.Execute.OpcodeCall.nopSingleton,
          ``ISA.RV64.Execute.NopCallAt.finishSingleton, ``ISA.RV64.Execute.SingletonReady.token,
          ``ISA.RV64.Execute.SingletonReady.run, ``ISA.RV64.Execute.SingletonReady.checked,
          ``ISA.RV64.Execute.SingletonData.index, ``ISA.RV64.Execute.SingletonChecked.advance,
          ``ISA.RV64.Execute.SingletonChecked.drop, ``ISA.RV64.Execute.SingletonData.dropped,
          ``ISA.RV64.Execute.afterNopAt_payload, ``ISA.RV64.Execute.SingletonData.throughNops,
          ``ISA.RV64.Execute.nopUpdates_read, ``ISA.RV64.Execute.SingletonData.operand,
          ``ISA.RV64.Execute.SingletonChecked.loop, ``ISA.RV64.Execute.firstByte,
          ``ISA.RV64.Execute.firstNumber, ``ISA.RV64.Execute.firstOrdinalAt,
          ``ISA.RV64.Execute.AfterPositive.checked,
          ``ISA.RV64.Execute.AfterPositive.numberDropped,
          ``ISA.RV64.Execute.executeNumberSuffix, ``ISA.RV64.Execute.firstDispatch,
          ``ISA.RV64.Execute.DispatchCall.positive, ``ISA.RV64.Execute.AtNumber.request,
          ``ISA.RV64.Execute.returnNumber, ``ISA.RV64.Execute.Pushed.resume,
          ``ISA.RV64.Execute.leavePositive, ``ISA.RV64.Execute.leaveOpcode,
          ``ISA.RV64.Execute.Numbered.fields, ``ISA.RV64.Execute.Numbered.links,
          ``ISA.RV64.Execute.countNopAt, ``ISA.RV64.Execute.moreBytes,
          ``ISA.RV64.Execute.leaveMore, ``ISA.RV64.Execute.again, ``ISA.RV64.Execute.callNext,
          ``ISA.RV64.Execute.ToNext.runAt, ``ISA.RV64.Execute.TokenAt.call,
          ``ISA.RV64.Execute.dispatchEntry, ``ISA.RV64.Execute.nopRange,
          ``ISA.RV64.Execute.nopTarget, ``ISA.RV64.Execute.nopPlain,
          ``ISA.RV64.Execute.leaveNop, ``ISA.RV64.Execute.stackLimit,
          ``ISA.RV64.Execute.terminalDone, ``ISA.RV64.Execute.DropAt.run,
          ``ISA.RV64.Execute.requestDrop, ``ISA.RV64.Execute.DropRequest.finish,
          ``ISA.RV64.Execute.convert, ``ISA.RV64.Execute.leaveDrop,
          ``ISA.RV64.Execute.Dropped.positive, ``ISA.RV64.Execute.PositiveDone.check,
          ``ISA.RV64.Execute.PositiveCondition.observe, ``ISA.RV64.Execute.PoppedTrue.finish,
          ``ISA.RV64.Execute.leaveLoop, ``ISA.RV64.Execute.leaveWrapper,
          ``ISA.RV64.NewEngine.Parsing.outsideHash,
          ``ISA.RV64.NewEngine.returns_widthOneUnlessHash,
          ``ISA.RV64.NewEngine.requestScriptsUnlessHash,
          ``ISA.RV64.NewEngine.requestPairUnlessHash, ``ISA.RV64.NewEngine.AtLoop.parseBoth,
          ``ISA.RV64.Verify.P2SH.matches_of_bytes, ``ISA.RV64.Next.checked_one,
          ``ISA.Spend.eval_numberSuffix, ``ISA.Spend.noTemplates_numberSuffix,
          ``ISA.Spend.verifyScript_numberSuffix, ``ISA.Spend.scriptCheck_numberSuffix] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Execute.returns_positive then
      for part in [``ISA.RV64.Execute.executePositive,
          ``ISA.RV64.NewEngine.returns_widthOne,
          ``ISA.Spend.scriptCheck_positive] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.NewEngine.requestScripts then
      for part in [``ISA.RV64.NewEngine.requestEngine, ``ISA.RV64.NewEngine.Request.call,
          ``ISA.RV64.NewEngine.clearEngine, ``ISA.RV64.NewEngine.install,
          ``ISA.RV64.NewEngine.requestPair, ``ISA.RV64.NewEngine.PairRequest.size] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Execute.Observed.box then
      for part in [``ISA.X86.Execute.requestFalse, ``ISA.X86.Execute.convert] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Execute.executeZero then
      for part in [``ISA.X86.Execute.zeroObserved, ``ISA.X86.Execute.Observed.box,
          ``ISA.X86.Execute.FalseCopy.finish, ``ISA.X86.Execute.leaveFalse,
          ``ISA.X86.Execute.leaveLoop, ``ISA.X86.Execute.leaveWrapper] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Execute.returns_zero then
      for part in [``ISA.X86.Execute.executeZero, ``ISA.X86.NewEngine.returns_widthOne,
          ``ISA.Spend.scriptCheck_zero] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Execute.firstPositive then
      for part in [``ISA.X86.Execute.firstPushed, ``ISA.X86.Execute.Pushed.resume,
          ``ISA.X86.Execute.leavePositive, ``ISA.X86.Execute.leaveOpcode,
          ``ISA.X86.Execute.Numbered.fields, ``ISA.X86.Execute.Numbered.links] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Execute.positiveCondition then
      for part in [``ISA.X86.Execute.firstPositive, ``ISA.X86.Execute.AfterPositive.drop,
          ``ISA.X86.Execute.AfterPositive.dropped, ``ISA.X86.Execute.DropCall.run,
          ``ISA.X86.Execute.AfterPositive.data, ``ISA.X86.Execute.Dropped.finish,
          ``ISA.X86.Execute.StepDone.check, ``ISA.X86.Execute.Payload.check] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.EngineWitness.ZeroNop.readbacks then
      for part in [``ISA.X86.EngineWitness.ZeroNop.agrees,
          ``ISA.X86.EngineWitness.ZeroNop.rejected, ``ISA.X86.EngineWitness.ZeroNop.calls,
          ``ISA.X86.EngineWitness.ZeroNop.rejectLive, ``ISA.X86.EngineWitness.ZeroNop.setup,
          ``ISA.X86.EngineWitness.ZeroNop.stackSetup, ``ISA.X86.EngineWitness.ZeroNop.entry,
          ``ISA.X86.EngineWitness.ZeroNop.unlocking, ``ISA.X86.EngineWitness.ZeroNop.locking,
          ``ISA.X86.EngineWitness.ZeroNop.tables, ``ISA.X86.EngineWitness.ZeroNop.errorSize,
          ``ISA.X86.EngineWitness.ZeroNop.falseMessage,
          ``ISA.X86.EngineWitness.ZeroNop.dropMessage, ``ISA.X86.EngineWitness.conversion,
          ``ISA.X86.EngineWitness.returnedPtrs, ``ISA.X86.NewEngine.returns_widthOne,
          ``ISA.X86.Execute.returns_zeroNop, ``ISA.X86.Execute.executeZeroNop,
          ``ISA.X86.Execute.zeroNopDropped, ``ISA.X86.Execute.AfterNop.drop,
          ``ISA.X86.checked_of_decodeAt, ``ISA.X86.returns_block,
          ``ISA.Spend.ZeroNopExample.falseText_size, ``ISA.Spend.ZeroNopExample.rejected,
          ``ISA.Spend.scriptCheck_zeroNop] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.EngineWitness.agrees then
      for part in [``ISA.X86.EngineWitness.positiveEntry, ``ISA.X86.Execute.returns_positive,
          ``ISA.Spend.scriptCheck_positive, ``ISA.Spend.PositiveExample.ordered,
          ``ISA.Spend.PositiveExample.selected, ``ISA.Spend.PositiveExample.spent,
          ``ISA.Spend.PositiveExample.sig, ``ISA.Spend.PositiveExample.pk,
          ``ISA.Spend.PositiveExample.allowed] do
        unless used.contains part do throwError "{n} does not include {part}"
      for part in [``ISA.X86.EngineWitness.setup, ``ISA.X86.EngineWitness.objects,
          ``ISA.X86.EngineWitness.stackAllocations, ``ISA.X86.EngineWitness.tables,
          ``ISA.X86.EngineWitness.positiveCalls, ``ISA.X86.EngineWitness.numberAllocation,
          ``ISA.X86.EngineWitness.conversion, ``ISA.X86.NewEngine.returns_widthOne,
          ``ISA.X86.Execute.executePositive, ``ISA.X86.returns_block, ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.EngineWitness.positiveRun then
      for part in [``ISA.X86.EngineWitness.agrees, ``ISA.Spend.PositiveExample.accepted] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.EngineWitness.dropReadbacks then
      for part in [``ISA.X86.EngineWitness.positiveRun, ``ISA.X86.EngineWitness.errorSize,
          ``ISA.X86.EngineWitness.dropMessage, ``ISA.X86.EngineWitness.numberReply,
          ``ISA.X86.Execute.returnedFrame, ``ISA.X86.CheckedTrace.frame, ``ISA.X86.UserSpan.store] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Execute.executePositive then
      for part in [``ISA.X86.Execute.positiveObserved, ``ISA.X86.Execute.Observed.finish,
          ``ISA.X86.Execute.leaveTrue, ``ISA.X86.Execute.leaveLoop,
          ``ISA.X86.Execute.leaveWrapper] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Execute.returns_zeroOverLimit then
      for part in [``ISA.X86.Execute.zeroOverPrefix, ``ISA.X86.Execute.firstNop,
          ``ISA.X86.Execute.firstZero, ``ISA.X86.Execute.secondAfterZero,
          ``ISA.X86.Execute.NopTokenFor.run, ``ISA.X86.Execute.NopCheckedFor.advance,
          ``ISA.X86.Execute.countNopAt, ``ISA.X86.Execute.OpcodeCall.inspectNop,
          ``ISA.X86.Execute.NopTokenFor.over, ``ISA.X86.Execute.OpcodeCall.over,
          ``ISA.X86.Execute.requestCountError, ``ISA.X86.Execute.NopTokenFor.overFields,
          ``ISA.X86.Execute.NopTokenFor.failCount, ``ISA.X86.Execute.convert,
          ``ISA.X86.Execute.OverRequest.finish, ``ISA.X86.Execute.leaveCount,
          ``ISA.X86.Execute.OverBack.finish, ``ISA.X86.Execute.leaveFailedStep,
          ``ISA.X86.Execute.leaveFailedLoop, ``ISA.X86.Execute.leaveWrapper,
          ``ISA.X86.NewEngine.returns_widthOneUnlessHash, ``ISA.X86.NewEngine.AtLoop.parsePair,
          ``ISA.X86.Next.checked_one, ``ISA.X86.checked_of_decodeAt, ``ISA.X86.returns_block,
          ``ISA.Spend.eval_zeroOverLimit, ``ISA.Spend.verifyScript_zeroOverLimit,
          ``ISA.Spend.scriptCheck_zeroOverLimit] do
        unless used.contains part do throwError "{n} does not include {part}"
      for part in [``ISA.X86.Execute.DropAt.run, ``ISA.X86.Execute.leaveLoop,
          ``ISA.X86.Execute.StepDone.check, ``ISA.X86.Execute.Observed.finish] do
        if used.contains part then throwError "{n} unexpectedly follows {part}"
    if n == ``ISA.X86.Execute.returns_numberOverLimit then
      for part in [``ISA.X86.Execute.numberOverPrefix, ``ISA.X86.Execute.firstNumberHead,
          ``ISA.X86.Execute.Handler.numberAt, ``ISA.X86.Execute.requestNumber,
          ``ISA.X86.Execute.pushNumber, ``ISA.X86.Execute.ViaNumber.append,
          ``ISA.X86.Execute.NopTokenFor.run, ``ISA.X86.Execute.NopCheckedFor.advance,
          ``ISA.X86.Execute.countNopAt, ``ISA.X86.Execute.OpcodeCall.inspectNop,
          ``ISA.X86.Execute.NopTokenFor.over, ``ISA.X86.Execute.OpcodeCall.over,
          ``ISA.X86.Execute.requestCountError, ``ISA.X86.Execute.NopTokenFor.overFields,
          ``ISA.X86.Execute.NopTokenFor.failCount, ``ISA.X86.Execute.convert,
          ``ISA.X86.Execute.OverRequest.finish, ``ISA.X86.Execute.leaveCount,
          ``ISA.X86.Execute.OverBack.finish, ``ISA.X86.Execute.leaveFailedStep,
          ``ISA.X86.Execute.leaveFailedLoop, ``ISA.X86.Execute.leaveWrapper,
          ``ISA.X86.NewEngine.returns_widthOneUnlessHash, ``ISA.X86.NewEngine.AtLoop.parsePair,
          ``ISA.X86.Next.checked_one, ``ISA.X86.checked_of_decodeAt, ``ISA.X86.returns_block,
          ``ISA.Spend.eval_numberOverLimit, ``ISA.Spend.verifyScript_numberOverLimit,
          ``ISA.Spend.scriptCheck_numberOverLimit] do
        unless used.contains part do throwError "{n} does not include {part}"
      for part in [``ISA.X86.Execute.DropAt.run, ``ISA.X86.Execute.leaveLoop,
          ``ISA.X86.Execute.StepDone.check, ``ISA.X86.Execute.Observed.finish] do
        if used.contains part then throwError "{n} unexpectedly follows {part}"
    if n == ``ISA.X86.Execute.returns_numberSuffixAbsent then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.X86.NewEngine.returns_witnessAbsent,
          ``ISA.X86.Execute.executeNumberSuffix, ``ISA.Spend.noTemplates_numberSuffix,
          ``ISA.Spend.scriptCheck_numberSuffix] do
        unless direct.contains part do throwError "{n} missing direct edge to {part}"
      for part in [``ISA.X86.BuildWitness.returns_absent, ``ISA.Spend.Entry.WitnessFields.after,
          ``ISA.X86.Execute.NopCheckedFor.loop, ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} missing transitive edge to {part}"
      for part in [``ISA.X86.NewEngine.skipWitness, ``ISA.X86.NewEngine.returns_unexpected,
          ``ISA.X86.Execute.returns_numberSuffix] do
        if used.contains part then throwError "{n} unexpectedly uses {part}"
    if n == ``ISA.X86.Execute.returns_numberSuffix then
      for part in [``ISA.X86.Execute.firstHandler, ``ISA.X86.Execute.Handler.numberAt,
          ``ISA.X86.Execute.selectPositive, ``ISA.X86.Execute.requestNumber,
          ``ISA.X86.Execute.firstNumberHead, ``ISA.X86.Execute.returnNumber,
          ``ISA.X86.Execute.finishNumber, ``ISA.X86.Execute.encodeFirst,
          ``ISA.X86.Execute.encodeNumber, ``ISA.X86.Execute.numberSlice,
          ``ISA.X86.Execute.numberRoom, ``ISA.X86.Execute.pushNumber,
          ``ISA.X86.Execute.leavePushInt, ``ISA.X86.Execute.Pushed.resume,
          ``ISA.X86.Execute.leavePositive, ``ISA.X86.Execute.leaveOpcode,
          ``ISA.X86.Execute.AfterPositive.ready, ``ISA.X86.Execute.tokenMemory_first,
          ``ISA.X86.Execute.tokenMemory_token, ``ISA.X86.Execute.Numbered.counts,
          ``ISA.X86.Execute.Numbered.saved, ``ISA.X86.Execute.AfterPositive.nops,
          ``ISA.X86.Execute.NopCheckedFor.loop, ``ISA.X86.Execute.NopCheckedFor.next,
          ``ISA.X86.Execute.NopCheckedFor.advance, ``ISA.X86.Execute.NopTokenFor.run,
          ``ISA.X86.Execute.NopCheckedFor.drop, ``ISA.X86.Execute.StepData.throughNopItem,
          ``ISA.X86.Execute.StepData.repeated, ``ISA.X86.Execute.StepData.token,
          ``ISA.X86.Execute.repeatNext, ``ISA.X86.Execute.repeatRead,
          ``ISA.X86.Execute.tokenStores_read, ``ISA.X86.Execute.ToNext.readToken,
          ``ISA.X86.Execute.TokenAt.call, ``ISA.X86.Execute.OpcodeCall.nopAt,
          ``ISA.X86.Execute.Handler.nopAt, ``ISA.X86.Execute.countNopAt,
          ``ISA.X86.Execute.nopTarget, ``ISA.X86.Execute.leaveNop,
          ``ISA.X86.Execute.nopOutputAt_read, ``ISA.X86.Execute.stackLimit,
          ``ISA.X86.Execute.terminalDone, ``ISA.X86.Execute.DropAt.afterItem,
          ``ISA.X86.Execute.DropAt.run, ``ISA.X86.Execute.DropRequest.finish,
          ``ISA.X86.Execute.convert, ``ISA.X86.Execute.Dropped.finish,
          ``ISA.X86.Execute.StepDone.check, ``ISA.X86.Execute.Payload.check,
          ``ISA.X86.Execute.AtCondition.remove, ``ISA.X86.Execute.Removed.number,
          ``ISA.X86.Execute.Payload.pop, ``ISA.X86.Execute.leavePopPositive,
          ``ISA.X86.Execute.Observed.finish, ``ISA.X86.Execute.leaveTrue,
          ``ISA.X86.Execute.leaveLoop, ``ISA.X86.Execute.leaveWrapper,
          ``ISA.X86.Execute.executeNumberSuffix, ``ISA.X86.NewEngine.returns_widthOneUnlessHash,
          ``ISA.X86.NewEngine.inspectHash, ``ISA.X86.Next.checked_one, ``ISA.X86.Opcode.jump,
          ``ISA.X86.checked_of_decodeAt, ``ISA.X86.returns_block,
          ``ISA.Spend.noTemplates_numberSuffix, ``ISA.Spend.eval_numberSuffix,
          ``ISA.Spend.verifyScript_numberSuffix, ``ISA.Spend.scriptCheck_numberSuffix] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Execute.returns_positive then
      for part in [``ISA.X86.NewEngine.returns_widthOne, ``ISA.X86.Execute.executePositive,
          ``ISA.Spend.scriptCheck_positive] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Execute.positiveObserved then
      for part in [``ISA.X86.Execute.positiveCondition, ``ISA.X86.Execute.AtCondition.remove,
          ``ISA.X86.Execute.Removed.positive, ``ISA.X86.Execute.Payload.pop,
          ``ISA.X86.Execute.leavePopPositive] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Execute.encodeFirst then
      for part in [``ISA.X86.Execute.encodeNumber, ``ISA.X86.Execute.numberSlice,
          ``ISA.X86.Execute.numberRoom, ``ISA.RV64.Execute.numberByte] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Execute.finishNumber then
      for part in [``ISA.X86.Execute.encodeFirst, ``ISA.X86.Execute.pushNumber,
          ``ISA.X86.Execute.leavePushInt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Execute.firstPushed then
      for part in [``ISA.X86.Execute.firstNumber, ``ISA.X86.Execute.returnNumber,
          ``ISA.X86.Execute.finishNumber, ``ISA.X86.Execute.NumberLive.saved,
          ``ISA.X86.Execute.NumberLive.empty] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Execute.firstNumber then
      for part in [``ISA.X86.Execute.firstHandler, ``ISA.X86.Execute.Handler.number,
          ``ISA.X86.Execute.positiveTarget, ``ISA.X86.Execute.selectPositive,
          ``ISA.X86.Execute.requestNumber, ``ISA.X86.Execute.numberHeap_kept] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Execute.zeroObserved then
      for (orig, strong) in [
          (``ISA.X86.Execute.nipEntry, ``ISA.X86.Execute.nipEntryAt),
          (``ISA.X86.Execute.nipTop, ``ISA.X86.Execute.nipTopAt),
          (``ISA.X86.Execute.nip, ``ISA.X86.Execute.nipAt),
          (``ISA.X86.Execute.checkPop, ``ISA.X86.Execute.checkPopDepth),
          (``ISA.X86.Execute.AtNip.remove, ``ISA.X86.Execute.AtNip.removeAt),
          (``ISA.X86.Execute.Removed.payload, ``ISA.X86.Execute.RemovedAt.payload),
          (``ISA.X86.Execute.Observed.finish, ``ISA.X86.Execute.ObservedAt.finish),
          (``ISA.X86.Execute.Observed.box, ``ISA.X86.Execute.ObservedAt.box),
          (``ISA.X86.Execute.FalseCopy.finish, ``ISA.X86.Execute.FalseCopyAt.finish)] do
        unless (env.find? orig).get!.getUsedConstantsAsSet.contains strong do
          throwError "{orig} bypasses {strong}"
      for part in [``ISA.X86.Execute.zeroCondition, ``ISA.X86.Execute.AtCondition.remove,
          ``ISA.X86.Execute.AtCondition.toPop, ``ISA.X86.Execute.conditionEntry,
          ``ISA.X86.Execute.cleanOne, ``ISA.X86.Execute.checkPop, ``ISA.X86.Execute.AtPop.toNip,
          ``ISA.X86.Execute.callNip, ``ISA.X86.Execute.AtNip.remove, ``ISA.X86.Execute.AtNip.removeAt,
          ``ISA.X86.Execute.nipAt, ``ISA.X86.Execute.nipEntryAt, ``ISA.X86.Execute.nipTopAt,
          ``ISA.X86.Execute.leaveNip,
          ``ISA.X86.Execute.Removed.empty, ``ISA.X86.Execute.leavePopEmpty] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Execute.zeroCondition then
      for part in [``ISA.X86.Execute.zeroDropped, ``ISA.X86.Execute.Dropped.zeroData,
          ``ISA.X86.Execute.Dropped.finish, ``ISA.X86.Execute.resumeStep,
          ``ISA.X86.Execute.finishScript, ``ISA.X86.Execute.leaveStep,
          ``ISA.X86.Execute.StepDone.check, ``ISA.X86.Execute.conditionCall,
          ``ISA.X86.Execute.StepData.call, ``ISA.RV64.Execute.Plain.finished] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Execute.zeroDropped then
      for part in [``ISA.X86.Execute.dropAfterZero, ``ISA.X86.Execute.DropCall.run,
          ``ISA.X86.Execute.requestDrop, ``ISA.X86.Execute.DropRequest.finish,
          ``ISA.X86.Execute.convert, ``ISA.X86.Execute.leaveDrop] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Execute.dropAfterZero then
      for part in [``ISA.X86.Execute.firstZero, ``ISA.X86.Execute.AfterZero.drop,
          ``ISA.X86.Execute.stackLimit, ``ISA.X86.Execute.singleDone,
          ``ISA.X86.Execute.afterZero_receiver, ``ISA.X86.Execute.afterZero_counts,
          ``ISA.X86.Execute.tokenMemory_token] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Execute.repeatNext then
      for part in [``ISA.X86.Execute.moreBytes, ``ISA.X86.Execute.leaveMore,
          ``ISA.X86.Execute.returnMore, ``ISA.X86.Execute.again, ``ISA.X86.Execute.callNext,
          ``ISA.X86.checked_of_decodeAt, ``ISA.X86.returns_block] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Execute.repeatAfterZero then
      for part in [``ISA.X86.Execute.repeatNext, ``ISA.X86.Execute.AfterZero.repeatNext,
          ``ISA.X86.Execute.repeatZero_data, ``ISA.X86.Execute.repeatSlots,
          ``ISA.X86.Execute.StepData.repeated, ``ISA.X86.Execute.firstZero,
          ``ISA.X86.Execute.stackLimit, ``ISA.X86.Execute.Handler.zero,
          ``ISA.X86.Next.checked_one, ``BtcLean.Impl.Btcd.RiscV.Tokenizer.ScriptView] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Execute.dupOne || n == ``ISA.X86.Execute.OpcodeCall.dup then
      for part in [``ISA.X86.Execute.dupEnter, ``ISA.X86.Execute.dupLoad,
          ``ISA.X86.Execute.dupStore, ``ISA.X86.Execute.dupFields, ``ISA.X86.Execute.dupLinks,
          ``ISA.X86.Execute.dupMemory_read, ``ISA.X86.Execute.leaveDup,
          ``ISA.StackPush.fields, ``ISA.StackPush.previous,
          ``ISA.X86.checked_of_decodeAt, ``ISA.X86.returns_block] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Execute.OpcodeCall.dup then
      for part in [``ISA.X86.Execute.OpcodeCall.inspectCounted, ``ISA.X86.Execute.countedAt,
          ``ISA.X86.Execute.OpcodeCall.countedWith, ``ISA.X86.Execute.dispatchEntry,
          ``ISA.X86.Execute.AtJumpWith.run, ``ISA.X86.Opcode.jump,
          ``ISA.X86.Execute.Handler.dup, ``ISA.X86.Execute.dupTarget,
          ``ISA.X86.Execute.callDup, ``ISA.X86.Execute.dupOne, ``ISA.X86.Execute.dupCall_stack,
          ``ISA.X86.Execute.dupInputs, ``ISA.X86.Execute.dupCount,
          ``ISA.X86.Execute.leaveDupDispatch, ``ISA.X86.Execute.leaveOpcode] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Execute.returns_zeroNops then
      for part in [``ISA.X86.NewEngine.returns_widthOneUnlessHash, ``ISA.X86.Execute.moreBytes,
          ``ISA.X86.Execute.leaveMore, ``ISA.X86.Execute.returnMore, ``ISA.X86.Execute.again,
          ``ISA.X86.Execute.callNext, ``ISA.X86.Execute.repeatNext,
          ``ISA.X86.Execute.repeatAfterZero, ``ISA.X86.Execute.firstZero,
          ``ISA.X86.Execute.TokenAt.call, ``ISA.X86.Execute.secondAfterZero,
          ``ISA.X86.Execute.ToNext.readToken, ``ISA.X86.Execute.OpcodeCall.nopAt,
          ``ISA.X86.Execute.countNopAt, ``ISA.X86.Execute.nopTarget, ``ISA.X86.Execute.leaveNop,
          ``ISA.X86.Execute.Handler.nopAt, ``ISA.X86.Execute.leaveOpcode,
          ``ISA.X86.Execute.firstNop, ``ISA.X86.Execute.NopChecked.drop,
          ``ISA.X86.Execute.StepData.throughNop, ``ISA.X86.Execute.zeroNopsDropped,
          ``ISA.X86.Execute.executeZeroNops, ``ISA.X86.Execute.terminalDone,
          ``ISA.X86.Execute.DropAt.run, ``ISA.X86.Execute.stackLimit,
          ``ISA.X86.Execute.requestDrop, ``ISA.X86.Execute.DropRequest.finish,
          ``ISA.X86.Execute.convert, ``ISA.X86.Execute.leaveDrop,
          ``ISA.X86.Execute.Dropped.finish, ``ISA.X86.Execute.StepDone.check,
          ``ISA.X86.Execute.AtCondition.remove, ``ISA.X86.Next.checked_one,
          ``ISA.X86.Execute.AtJump.run, ``ISA.X86.Opcode.jump, ``ISA.X86.Execute.Removed.empty,
          ``ISA.X86.Execute.Observed.box, ``ISA.X86.Execute.FalseCopy.finish,
          ``ISA.X86.Execute.leaveFalse, ``ISA.X86.Execute.leaveLoop,
          ``ISA.X86.Execute.leaveWrapper, ``ISA.Spend.eval_zeroNops,
          ``ISA.Spend.verifyScript_zeroNops, ``ISA.Spend.scriptCheck_zeroNops,
          ``ISA.X86.checked_of_decodeAt, ``ISA.X86.returns_block,
          ``ISA.X86.Execute.NopToken.loop, ``ISA.X86.Execute.NopToken.run,
          ``ISA.X86.Execute.NopChecked.next, ``ISA.X86.Execute.NopChecked.advance,
          ``ISA.X86.Execute.DropAt.afterNops, ``ISA.X86.Execute.rejectNops,
          ``ISA.X86.Execute.nopOutputAt_kept, ``ISA.X86.Execute.nopOutputAt_links,
          ``ISA.X86.Execute.nopOutputAt_read, ``ISA.X86.Execute.StepData.repeated,
          ``ISA.X86.Execute.StepData.token, ``ISA.X86.NewEngine.requestScriptsUnlessHash,
          ``ISA.X86.NewEngine.enterLoop, ``ISA.X86.NewEngine.AtLoop.parsePair,
          ``ISA.X86.NewEngine.Parsing.step, ``ISA.X86.NewEngine.Parsed.toMain,
          ``ISA.X86.NewEngine.AtMain.toAlt, ``ISA.X86.NewEngine.AtAlt.toTokenizer,
          ``ISA.X86.NewEngine.Ready.finish, ``ISA.RV64.Verify.P2SH.matches_of_bytes,
          ``ISA.X86.NewEngine.inspectHash] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Execute.returns_zeroNop then
      for part in [``ISA.X86.NewEngine.returns_widthOne, ``ISA.X86.Execute.moreBytes,
          ``ISA.X86.Execute.leaveMore, ``ISA.X86.Execute.returnMore, ``ISA.X86.Execute.again,
          ``ISA.X86.Execute.callNext, ``ISA.X86.Execute.repeatNext,
          ``ISA.X86.Execute.repeatAfterZero, ``ISA.X86.Execute.firstZero,
          ``ISA.X86.Execute.TokenAt.call, ``ISA.X86.Execute.secondAfterZero,
          ``ISA.X86.Execute.ToNext.readToken, ``ISA.X86.Execute.OpcodeCall.nop,
          ``ISA.X86.Execute.countNop, ``ISA.X86.Execute.nopTarget, ``ISA.X86.Execute.leaveNop,
          ``ISA.X86.Execute.Handler.nop, ``ISA.X86.Execute.leaveOpcode,
          ``ISA.X86.Execute.zeroNop, ``ISA.X86.Execute.AfterNop.drop,
          ``ISA.X86.Execute.StepData.throughNop, ``ISA.X86.Execute.zeroNopDropped,
          ``ISA.X86.Execute.executeZeroNop, ``ISA.X86.Execute.terminalDone,
          ``ISA.X86.Execute.DropAt.run, ``ISA.X86.Execute.stackLimit,
          ``ISA.X86.Execute.requestDrop, ``ISA.X86.Execute.DropRequest.finish,
          ``ISA.X86.Execute.convert, ``ISA.X86.Execute.leaveDrop,
          ``ISA.X86.Execute.Dropped.finish, ``ISA.X86.Execute.StepDone.check,
          ``ISA.X86.Execute.AtCondition.remove, ``ISA.X86.Next.checked_one,
          ``ISA.X86.Execute.AtJump.run, ``ISA.X86.Opcode.jump, ``ISA.X86.Execute.Removed.empty,
          ``ISA.X86.Execute.Observed.box, ``ISA.X86.Execute.FalseCopy.finish,
          ``ISA.X86.Execute.leaveFalse, ``ISA.X86.Execute.leaveLoop,
          ``ISA.X86.Execute.leaveWrapper, ``ISA.Spend.eval_zeroNop,
          ``ISA.Spend.verifyScript_zeroNop, ``ISA.Spend.scriptCheck_zeroNop,
          ``ISA.X86.checked_of_decodeAt, ``ISA.X86.returns_block] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Execute.secondAfterZero then
      for part in [``ISA.X86.Execute.repeatAfterZero, ``ISA.X86.Execute.ToNext.readToken,
          ``ISA.X86.Execute.StepData.token, ``ISA.X86.Execute.tokenStores_read,
          ``ISA.X86.Next.checked_one, ``BtcLean.Impl.Btcd.RiscV.Tokenizer.ScriptView] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Execute.firstZero then
      for part in [``ISA.X86.Execute.firstHandler, ``ISA.X86.Opcode.constant_targets,
          ``ISA.X86.Execute.Handler.zero, ``ISA.X86.Execute.handlerEmpty,
          ``ISA.X86.Execute.skipGrowth, ``ISA.X86.Execute.pushZero, ``ISA.X86.Execute.afterZero_fields,
          ``ISA.X86.Execute.afterZero_links, ``ISA.X86.Execute.leaveZero, ``ISA.X86.Execute.leaveOpcode,
          ``ISA.RV64.Execute.pushedZero_fields, ``ISA.X86.returns_block] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Execute.firstHandler then
      for part in [``ISA.X86.Execute.firstDispatch, ``ISA.X86.Execute.DispatchCall.select,
          ``ISA.X86.Execute.dispatchEntry, ``ISA.X86.Execute.handlerMemory_kept,
          ``ISA.X86.Execute.AtJump.run, ``ISA.X86.Opcode.jump, ``ISA.X86.Opcode.read_target] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Execute.firstDispatch then
      for part in [``ISA.X86.Execute.firstOpcode, ``ISA.X86.Execute.AtOpcode.dispatch,
          ``ISA.X86.Execute.opcodeEntry, ``ISA.X86.Execute.smallOpcode,
          ``ISA.X86.Execute.dispatchContext, ``ISA.X86.Execute.checkMemory_kept] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Execute.firstOpcode then
      for part in [``ISA.X86.Execute.firstNext, ``ISA.X86.Execute.ToNext.run,
          ``ISA.X86.Next.checked_one, ``ISA.X86.Execute.freshAtNext,
          ``ISA.X86.Execute.FirstToken.call, ``ISA.X86.Execute.opcodeMemory_kept] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Execute.firstNext then
      for part in [``ISA.X86.Execute.ordinary, ``ISA.X86.Execute.enter,
          ``ISA.X86.Execute.firstStep, ``ISA.X86.Execute.toStep, ``ISA.X86.Execute.region,
          ``ISA.X86.Execute.separate, ``ISA.X86.Execute.callNext,
          ``ISA.X86.Execute.AtStep.toNext, ``ISA.X86.NewEngine.Success.headers] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.NewEngine.AtCopy.finish then
      for part in [``ISA.X86.NewEngine.copyTransaction, ``ISA.X86.NewEngine.installIndex,
          ``ISA.RV64.NewEngine.EngineBytes.transaction] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.NewEngine.Ready.finish then
      for part in [``ISA.X86.NewEngine.completed_noWitness, ``ISA.X86.NewEngine.leaveSuccess] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Execute.returns_payloadAbsent then
      for part in [``ISA.X86.NewEngine.returns_witnessAbsent, ``ISA.X86.Execute.firstPush,
          ``ISA.X86.Execute.FirstPush.finish, ``ISA.Spend.pushNoTemplates,
          ``ISA.Spend.scriptCheck_payload, ``ISA.X86.checked_of_decodeAt,
          ``ISA.X86.returns_block] do
        unless used.contains part do throwError "{n} does not include {part}"
      if used.contains ``ISA.X86.NewEngine.rejectWitness then
        throwError "{n} unexpectedly uses the rejection path"
    if n == ``ISA.X86.Execute.returns_payloadUnexpected then
      for part in [``ISA.X86.NewEngine.returns_unexpected, ``ISA.X86.NewEngine.rejectWitness,
          ``ISA.Spend.pushNoTemplates, ``ISA.Spend.scriptCheck_payload,
          ``ISA.X86.checked_of_decodeAt, ``ISA.X86.returns_block] do
        unless used.contains part do throwError "{n} does not include {part}"
      for part in [``ISA.X86.Execute.firstPush, ``ISA.X86.Execute.FirstPush.finish] do
        if used.contains part then throwError "{n} unexpectedly enters Execute"
    if n == ``ISA.X86.Execute.returns_pushSequenceAbsent then
      for part in [``ISA.X86.NewEngine.returns_witnessAbsent,
          ``ISA.X86.Execute.executePushVerdict, ``ISA.Spend.PushSequence.noTemplates,
          ``ISA.Spend.scriptCheck_pushSequence, ``ISA.X86.checked_of_decodeAt,
          ``ISA.X86.returns_block] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Execute.returns_pushSequenceUnexpected then
      for part in [``ISA.X86.NewEngine.returns_unexpected, ``ISA.X86.NewEngine.rejectWitness,
          ``ISA.Spend.PushSequence.noTemplates, ``ISA.Spend.scriptCheck_pushSequence,
          ``ISA.X86.checked_of_decodeAt, ``ISA.X86.returns_block] do
        unless used.contains part do throwError "{n} does not include {part}"
      if used.contains ``ISA.X86.Execute.executePushVerdict ||
          used.contains ``ISA.X86.Execute.firstPush then
        throwError "{n} unexpectedly calls Execute"
    if n == ``ISA.X86.Execute.executePushLimit then
      let direct := (env.find? n).get!.getUsedConstantsAsSet
      for part in [``ISA.X86.Execute.PushStage.runUntil, ``ISA.X86.Execute.PushStage.appendThrough,
          ``ISA.X86.Execute.PushStage.resultThrough] do
        unless direct.contains part do throwError "{n} must directly use {part}"
    if n == ``ISA.X86.Execute.returns_pushLimitAbsent then
      for part in [``ISA.X86.NewEngine.returns_witnessAbsent,
          ``ISA.X86.Execute.executePushOverLimit, ``ISA.Spend.scriptCheck_pushSequenceOverLimit,
          ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Execute.returns_pushLimitUnexpected then
      for part in [``ISA.X86.NewEngine.returns_unexpected,
          ``ISA.Spend.scriptCheck_pushSequenceOverLimit, ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Execute.returns_pushSequenceOverLimit then
      for part in [``ISA.X86.Execute.executePushOverLimit, ``ISA.X86.Execute.executePushLimit,
          ``ISA.X86.Execute.firstPush, ``ISA.X86.Execute.FirstPush.stage,
          ``ISA.X86.Execute.PushStage.runUntil, ``ISA.X86.Execute.PushStage.appendThrough,
          ``ISA.X86.Execute.PushStage.resultThrough, ``ISA.X86.Execute.PushedSlice.nextStepWith,
          ``ISA.X86.Execute.PushReady.push, ``ISA.X86.Execute.ReadOpcode.push,
          ``ISA.X86.Execute.readStep, ``ISA.X86.Execute.PushItems.keep,
          ``ISA.X86.Execute.PushItems.append, ``ISA.X86.Execute.stackLimitWithin,
          ``ISA.X86.Execute.leaveMore, ``ISA.X86.Execute.again,
          ``ISA.X86.Execute.PushResult.boxDepth, ``ISA.X86.Execute.stackExcess,
          ``ISA.X86.Execute.convert, ``ISA.X86.Execute.PushResult.depthKeep,
          ``ISA.X86.Execute.PushResult.depthFrame, ``ISA.X86.Execute.DepthCopy.finish,
          ``ISA.X86.Execute.leaveDepthError, ``ISA.X86.Execute.leaveFailedLoop,
          ``ISA.X86.Execute.leaveWrapper, ``ISA.X86.NewEngine.returns_unlessHash,
          ``ISA.X86.Parse.returns_complete, ``ISA.Spend.scriptCheck_pushSequenceOverLimit,
          ``ISA.Spend.verifyScript_pushSequenceOverLimit,
          ``ISA.Spend.eval_pushSequenceOverLimit, ``ISA.Spend.step_pushFull,
          ``ISA.X86.checked_of_decodeAt, ``ISA.X86.checked_arrives_block,
          ``ISA.X86.returns_block] do
        unless used.contains part do throwError "{n} does not include {part}"
      for part in [``ISA.X86.Execute.PushResult.condition, ``ISA.X86.Execute.PushResult.finish,
          ``ISA.X86.Execute.terminalDone, ``ISA.X86.Execute.DropAt.run,
          ``ISA.X86.Execute.PushCondition.remove, ``ISA.X86.Execute.scanPop,
          ``ISA.X86.Execute.leaveTrue, ``ISA.X86.Execute.leaveFalse] do
        if used.contains part then throwError "{n} unexpectedly uses {part}"
    if n == ``ISA.X86.Execute.returns_dup then
      for (caller, parts) in [
          (n, [``ISA.X86.Execute.newEngineFirstPush, ``ISA.X86.Execute.FirstPush.executeDup,
            ``ISA.Spend.scriptCheck_dup]),
          (``ISA.X86.Execute.FirstPush.executeDup, [``ISA.X86.Execute.FirstPush.switch,
            ``ISA.X86.Execute.PushReady.dup, ``ISA.X86.Execute.DupAfter.finish]),
          (``ISA.X86.Execute.PushReady.dup, [``ISA.X86.Execute.PushReady.readDup,
            ``ISA.X86.Execute.ReadOpcode.dupCall, ``ISA.X86.Execute.OpcodeCall.dup,
            ``ISA.X86.Execute.DupBack.after]),
          (``ISA.X86.Execute.DupAfter.finish, [``ISA.X86.Execute.DupAfter.drop,
            ``ISA.X86.Execute.PushData.lockingCondition, ``ISA.X86.Execute.PushCondition.scanTop,
            ``ISA.X86.Execute.ObservedAt.finishTop])] do
        let direct := (env.find? caller).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.Spend.eval_dup, ``ISA.Spend.PushSequence.singleRead,
          ``ISA.X86.NewEngine.returns_unlessHash, ``ISA.X86.Parse.returns_complete,
          ``ISA.X86.Execute.firstPush, ``ISA.X86.Execute.ReadOpcode.dupContext,
          ``ISA.X86.Execute.dupOne, ``ISA.X86.Execute.DupBack.previous,
          ``ISA.X86.Execute.DupBack.saved, ``ISA.X86.Execute.stackLimitWithin,
          ``ISA.X86.Execute.terminalDone, ``ISA.X86.Execute.DropAt.afterLive,
          ``ISA.X86.Execute.PushCondition.removeLength, ``ISA.X86.Execute.scanPop,
          ``ISA.X86.Execute.ObservedAt.finish, ``ISA.X86.Execute.ObservedAt.box,
          ``ISA.X86.Execute.FalseCopyAt.finish, ``ISA.X86.Execute.leaveWrapper,
          ``ISA.X86.checked_of_decodeAt, ``ISA.X86.returns_block] do
        unless used.contains part do throwError "{n} omits {part}"
      for part in [``ISA.X86.Execute.returns_splitPush, ``ISA.X86.Execute.PushReady.splitStack,
          ``ISA.X86.Execute.returns_pushSequence, ``ISA.Spend.scriptCheck_splitPush] do
        if used.contains part then throwError "{n} unexpectedly uses {part}"
    if n == ``ISA.X86.Execute.returns_splitPush then
      for (caller, part) in [
          (``ISA.X86.Execute.PushAfter.singleDrop, ``ISA.X86.Execute.terminalDepth),
          (``ISA.X86.Execute.SplitStack.condition, ``ISA.X86.Execute.PushData.lockingCondition),
          (``ISA.X86.Execute.SplitStack.observed, ``ISA.X86.Execute.PushCondition.scanTop),
          (``ISA.X86.Execute.SplitStack.finish, ``ISA.X86.Execute.ObservedAt.finishTop)] do
        unless (env.find? caller).get!.getUsedConstantsAsSet.contains part do
          throwError "{caller} missing direct edge to {part}"
      for part in [``ISA.X86.Execute.newEngineFirstPush, ``ISA.X86.Execute.firstPush,
          ``ISA.X86.Execute.FirstPush.executeSplitPush, ``ISA.X86.Execute.FirstPush.switch,
          ``ISA.X86.Execute.PushReady.splitStack, ``ISA.X86.Execute.PushReady.push,
          ``ISA.X86.Execute.PushedSlice.savedAt, ``ISA.X86.Execute.PushAfter.singleDrop,
          ``ISA.X86.Execute.SplitStack.condition, ``ISA.X86.Execute.SplitStack.observed,
          ``ISA.X86.Execute.SplitStack.finish, ``ISA.X86.Execute.DropAt.afterLive,
          ``ISA.X86.Execute.PushData.dropped, ``ISA.X86.Execute.PushData.finish,
          ``ISA.X86.Execute.PushCondition.removeLength, ``ISA.X86.Execute.PushCondition.toPop,
          ``ISA.X86.Execute.cleanDisabled, ``ISA.X86.Execute.checkPopDepth,
          ``ISA.X86.Execute.AtPop.toNip, ``ISA.X86.Execute.AtNip.removeAtLength,
          ``ISA.X86.Execute.nipAt, ``ISA.X86.Execute.nipEntryAt,
          ``ISA.X86.Execute.nipTopAt, ``ISA.X86.Execute.leaveNip,
          ``ISA.X86.Execute.RemovedAt.payload, ``ISA.X86.Execute.scanPop,
          ``ISA.X86.Execute.ObservedAt.finish, ``ISA.X86.Execute.leaveTrue,
          ``ISA.X86.Execute.ObservedAt.box, ``ISA.X86.Execute.requestFalse,
          ``ISA.X86.Execute.convert, ``ISA.X86.Execute.FalseCopyAt.finish,
          ``ISA.X86.Execute.leaveFalse, ``ISA.X86.Execute.leaveLoop,
          ``ISA.X86.Execute.leaveWrapper, ``ISA.Spend.scriptCheck_splitPush,
          ``ISA.Spend.scriptCheck_splitPushes, ``ISA.X86.Parse.returns_complete,
          ``ISA.X86.checked_of_decodeAt, ``ISA.X86.checked_arrives_block,
          ``ISA.X86.returns_block, ``ISA.X86.NewEngine.returns_unlessHash,
          ``ISA.Spend.PushSequence.singleRead] do
        unless used.contains part do throwError "{n} omits {part}"
      for part in [``ISA.X86.Execute.returns_pushSequence, ``ISA.X86.Execute.PushResult.finish,
          ``ISA.X86.Execute.stackExcess] do
        if used.contains part then throwError "{n} unexpectedly uses {part}"
    if n == ``ISA.X86.Execute.executePushSequenceFramed then
      for (entry, parts) in [
          (n, [``ISA.X86.Execute.firstPush, ``ISA.X86.Execute.FirstPush.stageFramed,
            ``ISA.X86.Execute.PushStage.runKeeping, ``ISA.X86.Execute.PushStage.appendFramed]),
          (``ISA.X86.Execute.PushStage.appendFramed, [``ISA.X86.Execute.PushReady.extendStage,
            ``ISA.X86.Execute.PushedSlice.nextStepFramed, ``ISA.X86.Execute.PushFrame.again]),
          (``ISA.X86.Execute.PushStage.runUntil, [``ISA.X86.Execute.PushStage.runKeeping,
            ``ISA.X86.Execute.PushStage.appendWith]),
          (``ISA.X86.Execute.PushStage.appendThrough, [``ISA.X86.Execute.PushReady.extendStage,
            ``ISA.X86.Execute.PushedSlice.nextStepWith])] do
        let direct := (env.find? entry).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{entry} missing direct edge to {part}"
      for part in [``ISA.X86.Execute.PushedSlice.again, ``ISA.X86.Execute.PushedSlice.frame,
          ``ISA.X86.Execute.PushItems.keep, ``ISA.X86.Execute.PushItems.append,
          ``ISA.X86.Execute.PushReady.push, ``ISA.X86.Execute.pushSlice,
          ``ISA.X86.Execute.pushMemory_read, ``ISA.X86.checked_of_decodeAt,
          ``ISA.X86.returns_block] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.Execute.executeSwitchSequence then
      for (entry, parts) in [
          (n, [``ISA.X86.Execute.executeSwitchHolding]),
          (``ISA.X86.Execute.executeSwitchDup, [``ISA.X86.Execute.executeSwitchDupHolding]),
          (``ISA.X86.Execute.executePairDup, [``ISA.X86.Execute.executePairDupHolding]),
          (``ISA.X86.Execute.DupAfter.again, [``ISA.X86.Execute.DupAfter.againWithMemory]),
          (``ISA.X86.Execute.AtLock.fieldsFrom, [``ISA.X86.Execute.AtLock.kept,
            ``ISA.X86.Execute.LockRead.apart, ``ISA.X86.Execute.LockRead.held]),
          (``ISA.X86.Execute.executeSwitchHolding, [``ISA.X86.Execute.AtLock.fieldsFrom,
            ``ISA.X86.Execute.executePushSequenceFramed,
            ``ISA.X86.Execute.PushStage.destination, ``ISA.X86.Execute.PushStage.result,
            ``ISA.X86.Execute.SwitchFields.ofFrame, ``ISA.X86.Execute.PushResult.dropAt,
            ``ISA.X86.Execute.DropAt.afterLive, ``ISA.X86.Execute.SwitchFields.droppedAt,
            ``ISA.X86.Execute.switchAt, ``ISA.X86.Execute.AtLock.readyAt,
            ``ISA.X86.Execute.PushItems.keep]),
          (``ISA.X86.Execute.executeSwitchDupHolding, [``ISA.X86.Execute.executeSwitchHolding,
            ``ISA.X86.Execute.PushReady.dup,
            ``ISA.X86.Execute.PushItems.lastSlot, ``ISA.X86.Execute.PushItems.keep]),
          (``ISA.X86.Execute.executePairDupHolding, [``ISA.X86.Execute.executeSwitchDupHolding,
            ``ISA.X86.Execute.ReadOpcode.kept, ``ISA.X86.Execute.DupBack.read,
            ``ISA.X86.Execute.DupAfter.againWithMemory, ``ISA.X86.Execute.PushItems.keep,
            ``ISA.X86.Execute.PushItem.keep]),
          (``ISA.X86.Execute.DupAfter.againWithMemory, [``ISA.X86.Execute.repeatAfter,
            ``ISA.X86.Execute.AtRepeat.restore]),
          (``ISA.X86.Execute.PushedSlice.again, [``ISA.X86.Execute.repeatAfter]),
          (``ISA.X86.Execute.AtRepeat.readyWith, [``ISA.X86.Execute.AtRepeat.restore])] do
        let direct := (env.find? entry).get!.getUsedConstantsAsSet
        for part in parts do
          unless direct.contains part do throwError "{entry} missing direct edge to {part}"
    if n == ``ISA.X86.Execute.executeSwitchSequence || n == ``ISA.X86.Execute.executeSwitchDup ||
        n == ``ISA.X86.Execute.executePairDup then
      for part in [``ISA.X86.Execute.firstPush, ``ISA.X86.Execute.PushStage.runKeeping,
          ``ISA.X86.Execute.PushedSlice.switchReceiver, ``ISA.X86.Execute.stackLimitWithin,
          ``ISA.X86.Execute.terminalDone, ``ISA.X86.Execute.convert, ``ISA.X86.Execute.selectLock,
          ``ISA.X86.Execute.copyTemp, ``ISA.X86.Execute.callLock, ``ISA.X86.Execute.fresh_lockCopy,
          ``ISA.X86.Execute.PushItems.append, ``ISA.X86.Execute.PushItem.keep,
          ``ISA.X86.checked_of_decodeAt, ``ISA.X86.returns_block] do
        unless used.contains part do throwError "{n} omits {part}"
      for part in [``ISA.X86.Execute.FirstPush.switch, ``ISA.X86.Execute.PushResult.finish,
          ``ISA.X86.Execute.stackExcess] do
        if used.contains part then throwError "{n} unexpectedly uses {part}"
    if n == ``ISA.X86.Execute.executeSwitchDup || n == ``ISA.X86.Execute.executePairDup then
      for part in [``ISA.X86.Execute.PushReady.readDup, ``ISA.X86.Execute.Handler.dup,
          ``ISA.SpendImages.btcdAMD64DupN] do
        unless used.contains part do throwError "{n} omits {part}"
    if n == ``ISA.X86.Execute.FirstPush.switch then
      for part in [``ISA.X86.Execute.PushAfter.singleDrop,
          ``ISA.X86.Execute.stackLimitWithin,
          ``ISA.X86.Execute.terminalDone,
          ``ISA.X86.Execute.SwitchFields.ofFirst,
          ``ISA.X86.Execute.SwitchFields.dropped,
          ``ISA.X86.Execute.DropAt.afterLive,
          ``ISA.X86.Execute.convert,
          ``ISA.X86.Execute.switchAt,
          ``ISA.X86.Execute.prepareLock,
          ``ISA.X86.Execute.advanceScript,
          ``ISA.X86.Execute.selectLock,
          ``ISA.X86.Execute.clearTemp,
          ``ISA.X86.Execute.initTemp,
          ``ISA.X86.Execute.copyTemp,
          ``ISA.X86.Execute.callLock,
          ``ISA.X86.Execute.leaveMore,
          ``ISA.X86.Execute.again,
          ``ISA.X86.Execute.AtLock.ready,
          ``ISA.X86.Execute.fresh_lockCopy,
          ``ISA.X86.Execute.PushItem.keep,
          ``ISA.X86.checked_of_decodeAt,
          ``ISA.X86.checked_arrives_block,
          ``ISA.X86.returns_block] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Execute.returns_pushSequence then
      for part in [``ISA.X86.Execute.PushStage.appendThrough, ``ISA.X86.Execute.PushStage.runUntil,
          ``ISA.X86.Execute.PushStage.resultThrough] do
        unless used.contains part do throwError "{n} does not include {part}"
      if used.contains ``ISA.X86.Execute.stackExcess then
        throwError "{n} depends on the excess branch"
      for part in [``ISA.X86.Execute.executePushVerdict,
          ``ISA.X86.Execute.executePushSequenceWith, ``ISA.X86.Execute.FirstPush.sequenceWith,
          ``ISA.X86.Execute.firstPush, ``ISA.X86.Execute.PushStage.runWith,
          ``ISA.X86.Execute.PushStage.appendWith, ``ISA.X86.Execute.PushItems.keep,
          ``ISA.X86.Execute.PushResult.top, ``ISA.X86.Execute.stackSlotAddress,
          ``ISA.X86.Execute.pushSlice, ``ISA.X86.Execute.PushResult.condition,
          ``ISA.X86.Execute.PushResult.observed, ``ISA.X86.Execute.PushResult.finish,
          ``ISA.X86.Execute.PushCondition.remove, ``ISA.X86.Execute.PushCondition.toPop,
          ``ISA.X86.Execute.cleanDisabled, ``ISA.X86.Execute.checkPopDepth,
          ``ISA.X86.Execute.conditionEntry, ``ISA.X86.Execute.DropAt.afterLive,
          ``ISA.X86.Execute.AtPop.toNip, ``ISA.X86.Execute.AtNip.removeAt,
          ``ISA.X86.Execute.nipAt, ``ISA.X86.Execute.nipEntryAt, ``ISA.X86.Execute.nipTopAt,
          ``ISA.X86.Execute.leaveNip, ``ISA.X86.Execute.poppedAt_links,
          ``ISA.X86.Execute.poppedAt_kept, ``ISA.X86.Execute.RemovedAt.payload,
          ``ISA.X86.Execute.leavePopBytes, ``ISA.X86.Execute.scanPop,
          ``ISA.X86.Execute.ObservedAt.finish, ``ISA.X86.Execute.leaveTrue,
          ``ISA.X86.Execute.ObservedAt.box, ``ISA.X86.Execute.requestFalse,
          ``ISA.X86.Execute.convert, ``ISA.X86.Execute.FalseCopyAt.finish,
          ``ISA.X86.Execute.leaveFalse, ``ISA.X86.Execute.leaveLoop,
          ``ISA.X86.Execute.leaveWrapper, ``ISA.Spend.scriptCheck_pushSequence,
          ``ISA.Spend.PushSequence.noTemplates, ``ISA.X86.Parse.returns_complete,
          ``ISA.X86.checked_of_decodeAt, ``ISA.X86.checked_arrives_block,
          ``ISA.X86.returns_block, ``ISA.X86.NewEngine.returns_unlessHash,
          ``ISA.Spend.verifyScript_pushSequence, ``ISA.Spend.eval_pushSequence] do
        unless used.contains part do throwError "{n} does not include {part}"
      if used.contains ``ISA.X86.Execute.FirstPush.finish then
        throwError "{n} unexpectedly uses the singleton verdict"
    if n == ``ISA.X86.Execute.returns_payload then
      for part in [``ISA.X86.Execute.newEngineFirstPush,
          ``ISA.X86.NewEngine.returns_unlessHash, ``ISA.X86.Parse.returns_complete,
          ``ISA.X86.Execute.firstPush, ``ISA.X86.Execute.ReadOpcode.push,
          ``ISA.X86.Execute.PushedSlice.drop, ``ISA.X86.Execute.terminalDone,
          ``ISA.X86.Execute.DropAt.run, ``ISA.X86.Execute.resumeStep,
          ``ISA.X86.Execute.AtCondition.toPop, ``ISA.X86.Execute.nipAt,
          ``ISA.X86.Execute.Removed.payload, ``ISA.X86.Execute.leavePopBytes,
          ``ISA.X86.Execute.scanPop, ``ISA.X86.Execute.FirstPush.observed,
          ``ISA.X86.Execute.FirstPush.finish, ``ISA.X86.Execute.Observed.finish,
          ``ISA.X86.Execute.Observed.box, ``ISA.X86.Execute.FalseCopy.finish,
          ``ISA.X86.Execute.leaveTrue, ``ISA.X86.Execute.leaveFalse,
          ``ISA.X86.Execute.leaveWrapper, ``ISA.Spend.scriptCheck_payload,
          ``ISA.Spend.pushNoTemplates, ``ISA.X86.checked_of_decodeAt, ``ISA.X86.returns_block] do
        unless used.contains part do throwError "{n} does not include {part}"
      unless used.contains ``BtcLean.Script.castToBool do
        throwError "{n} omits the Script Boolean"
      for part in [``ISA.X86.Execute.leavePopEmpty, ``ISA.X86.Execute.leavePopPositive] do
        if used.contains part then throwError "{n} unexpectedly uses {part}"
    if n == ``ISA.X86.Execute.FirstPush.sequence then
      unless (env.find? n).get!.getUsedConstantsAsSet.contains
          ``ISA.X86.Execute.FirstPush.sequenceWith do
        throwError "{n} bypasses the checked implementation"
    if n == ``ISA.X86.Execute.PushStage.run then
      unless (env.find? n).get!.getUsedConstantsAsSet.contains
          ``ISA.X86.Execute.PushStage.runWith do
        throwError "{n} bypasses the checked implementation"
    if n == ``ISA.X86.Execute.PushStage.append then
      unless (env.find? n).get!.getUsedConstantsAsSet.contains
          ``ISA.X86.Execute.PushStage.appendWith do
        throwError "{n} bypasses the checked implementation"
    if n == ``ISA.X86.Execute.PushedSlice.nextStep then
      unless (env.find? n).get!.getUsedConstantsAsSet.contains
          ``ISA.X86.Execute.PushedSlice.nextStepWith do
        throwError "{n} bypasses the checked implementation"
    if n == ``ISA.X86.Execute.PushResult.condition then
      for part in [``ISA.X86.Execute.PushResult.drop, ``ISA.X86.Execute.PushResult.plain,
          ``ISA.X86.Execute.stackLimitWithin, ``ISA.X86.Execute.terminalDone,
          ``ISA.X86.Execute.initialPlain, ``ISA.X86.NewEngine.stacksModel_flags,
          ``ISA.X86.Execute.DropAt.afterLive, ``ISA.X86.Execute.DropAt.run,
          ``ISA.X86.Execute.frameAccess, ``ISA.X86.Execute.PushData.dropped,
          ``ISA.X86.Execute.PushData.finish, ``ISA.X86.Execute.resumeStep,
          ``ISA.X86.Execute.conditionCall, ``ISA.X86.checked_of_decodeAt,
          ``ISA.X86.returns_block] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Execute.executePushSequence then
      unless (env.find? n).get!.getUsedConstantsAsSet.contains
          ``ISA.X86.Execute.executePushSequenceWith do
        throwError "{n} bypasses the checked implementation"
      for part in [``ISA.X86.Execute.firstPush, ``ISA.X86.Execute.FirstPush.sequenceWith,
          ``ISA.X86.Execute.PushStage.runWith, ``ISA.X86.Execute.PushStage.appendWith,
          ``ISA.X86.Execute.PushStage.result, ``ISA.X86.Execute.PushStage.suffix,
          ``ISA.X86.Execute.PushItems.keep, ``ISA.X86.Execute.PushItems.append,
          ``ISA.X86.Execute.pushWidth_append, ``ISA.X86.Execute.PushReady.push,
          ``ISA.X86.Execute.PushedSlice.nextStepWith, ``ISA.X86.Execute.stackLimitWithin,
          ``ISA.X86.Execute.ReadOpcode.push, ``ISA.X86.Execute.readStep,
          ``ISA.X86.Execute.leaveMore, ``ISA.X86.Execute.again, ``ISA.StackPush.previous,
          ``ISA.Spend.PushSequence.read, ``ISA.Spend.PushSequence.nil_iff,
          ``ISA.Spend.pushBounds, ``ISA.X86.checked_of_decodeAt, ``ISA.X86.returns_block] do
        unless used.contains part do throwError "{n} does not include {part}"
      for part in [``ISA.X86.Execute.FirstPush.stageWith, ``ISA.X86.Execute.PushControl.trans,
          ``ISA.X86.Execute.AtRepeat.readyWith, ``ISA.X86.Execute.ReadOpcode.suffix,
          ``ISA.X86.Execute.PushedSlice.again, ``ISA.X86.Execute.PushReady.dispatch,
          ``ISA.X86.Execute.pushStep, ``ISA.X86.Execute.ReadOpcode.dispatchPush,
          ``ISA.X86.Execute.HandlerWith.push, ``ISA.X86.Execute.pushSlice,
          ``ISA.X86.Execute.PushedSlice.item, ``ISA.X86.Execute.PushItem.keep,
          ``ISA.X86.Next.checked_readSlice, ``ISA.Spend.PushSequence.tail] do
        unless used.contains part do throwError "{n} does not include {part}"
      if used.contains ``ISA.X86.Execute.FirstPush.secondPush then
        throwError "{n} depends on a fixed pair of pushes"
    if n == ``ISA.X86.Execute.FirstPush.secondPush then
      unless (env.find? ``ISA.X86.Execute.AtRepeat.ready).get!.getUsedConstantsAsSet.contains
          ``ISA.X86.Execute.AtRepeat.readyWith do
        throwError "AtRepeat.ready bypasses the checked loop preparation"
      for part in [``ISA.X86.Execute.FirstPush.nextStep,
          ``ISA.X86.Execute.PushedSlice.nextStep, ``ISA.X86.Execute.PushedSlice.again,
          ``ISA.X86.Execute.ReadOpcode.suffix, ``ISA.X86.Execute.stackLimitWithin,
          ``ISA.X86.Execute.returnMore, ``ISA.X86.Execute.leaveMore,
          ``ISA.X86.Execute.moreBytes, ``ISA.X86.Execute.again,
          ``ISA.X86.Execute.AtRepeat.readyWith, ``ISA.X86.Execute.repeatSlots,
          ``ISA.X86.Execute.PushedSlice.context, ``ISA.X86.Execute.AtStep.pushContext,
          ``ISA.X86.Execute.PushedSlice.item, ``ISA.X86.Execute.PushItem.keep,
          ``ISA.X86.Execute.PushReady.push, ``ISA.X86.Execute.PushReady.dispatch,
          ``ISA.X86.Execute.pushStep, ``ISA.X86.Execute.PushedSlice.savedAt,
          ``ISA.X86.Execute.ReadOpcode.savedAfter, ``ISA.X86.Execute.readStep,
          ``ISA.X86.Next.checked_readSlice, ``ISA.X86.Execute.ToNext.readOfRead,
          ``ISA.X86.Execute.StepToken.call, ``ISA.X86.Execute.StepToken.bounds,
          ``ISA.X86.Execute.ReadOpcode.push, ``ISA.X86.Execute.ReadOpcode.dispatchPush,
          ``ISA.X86.Execute.SliceDispatch.select, ``ISA.X86.Execute.HandlerWith.push,
          ``ISA.X86.Execute.pushSlice, ``ISA.X86.Execute.ReadOpcode.pushed,
          ``ISA.StackPush.previous, ``ISA.X86.checked_of_decodeAt, ``ISA.X86.returns_block] do
        unless used.contains part do throwError "{n} does not include {part}"
      for part in [``ISA.X86.Execute.stackLimit, ``ISA.X86.Execute.pushZero] do
        if used.contains part then throwError "{n} unexpectedly uses {part}"
    if n == ``ISA.X86.Execute.newEngineFirstPush then
      for part in [``ISA.X86.NewEngine.returns_unlessHash, ``ISA.X86.Execute.firstPush,
          ``ISA.X86.Execute.readFirst, ``ISA.X86.Execute.readStep,
          ``ISA.X86.Execute.AtStep.pushSetup, ``ISA.X86.Execute.PushSpace.ofReturned,
          ``ISA.X86.Execute.PushedSlice.saved, ``ISA.X86.Execute.readOpcode,
          ``ISA.X86.Execute.ReadOpcode.push, ``ISA.X86.Execute.ReadOpcode.dispatchPush,
          ``ISA.X86.Execute.pushSlice, ``ISA.StackPush.fields, ``ISA.StackPush.previous,
          ``ISA.X86.checked_of_decodeAt, ``ISA.X86.returns_block] do
        unless used.contains part do throwError "{n} does not include {part}"
      for part in [``ISA.X86.Execute.smallOpcode, ``ISA.X86.Execute.pushZero] do
        if used.contains part then throwError "{n} unexpectedly uses {part}"
    if n == ``ISA.X86.Execute.pushStep then
      for part in [``ISA.X86.Execute.readOpcode, ``ISA.X86.Execute.ReadOpcode.dispatchPush,
          ``ISA.X86.Execute.StepToken.bounds, ``ISA.X86.Execute.boundedOpcode,
          ``ISA.X86.Execute.dispatchEntryWith, ``ISA.X86.Execute.AtJumpWith.run,
          ``ISA.X86.Execute.pushTarget, ``ISA.X86.Execute.HandlerWith.push,
          ``ISA.X86.Execute.skipSliceGrowth, ``ISA.X86.Execute.pushSlice,
          ``ISA.X86.Execute.pushSpills_stack, ``ISA.X86.Execute.pushMemory_links,
          ``ISA.X86.Execute.leaveSlice, ``ISA.X86.Execute.leaveOpcode,
          ``ISA.X86.Execute.ReadOpcode.pushed, ``ISA.X86.Execute.ReadOpcode.push,
          ``ISA.StackPush.fields, ``ISA.StackPush.previous, ``ISA.StackPush.framed,
          ``ISA.X86.checked_of_decodeAt, ``ISA.X86.returns_block] do
        unless used.contains part do throwError "{n} does not include {part}"
      for part in [``ISA.X86.Execute.smallOpcode, ``ISA.X86.Execute.dispatchEntry,
          ``ISA.X86.Execute.AtJump.run, ``ISA.X86.Execute.skipGrowth,
          ``ISA.X86.Execute.pushZero, ``ISA.X86.Execute.leaveZero] do
        if used.contains part then throwError "{n} unexpectedly uses {part}"
    if n == ``ISA.X86.Execute.readFirst then
      for part in [``ISA.X86.Execute.toStepWith, ``ISA.X86.Execute.enter,
          ``ISA.X86.Execute.firstStep, ``ISA.X86.Execute.readOpcode, ``ISA.X86.Execute.readStep,
          ``ISA.X86.Execute.StepAccess.ofParseInput, ``ISA.X86.Execute.initialCounters,
          ``ISA.X86.Execute.firstInput, ``ISA.X86.Execute.ReadOpcode.saved,
          ``ISA.X86.Execute.ReadOpcode.kept, ``ISA.X86.Execute.ReadOpcode.trace,
          ``ISA.X86.Execute.StepToken.call, ``ISA.X86.Execute.SliceCall.payload,
          ``ISA.X86.Execute.step_slots, ``ISA.X86.NewEngine.Success.headers,
          ``ISA.X86.NewEngine.Success.fresh, ``ISA.Spend.Parses.read,
          ``ISA.X86.Execute.callNext, ``ISA.X86.Execute.StepAccess.push,
          ``ISA.X86.Execute.ReadFrame.kept, ``ISA.X86.Execute.ToNext.readOfRead,
          ``ISA.X86.Next.checked_readSlice, ``ISA.X86.Next.checked_one,
          ``ISA.X86.Next.PushAccess.branch, ``ISA.X86.Next.checked_direct,
          ``ISA.X86.Next.checked_length, ``ISA.X86.Next.checked_payload,
          ``ISA.X86.Next.checked_prefixed, ``ISA.Tokenizer.sliceHeader_one,
          ``ISA.Tokenizer.sliceHeader_direct, ``ISA.Tokenizer.sliceHeader_prefixed,
          ``ISA.X86.returns_block, ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Next.checked_of_read then
      unless used.contains ``ISA.X86.Next.checked_readSlice do
        throwError "{n} omits the exact slice header"
      for part in [``ISA.X86.Next.checked_one, ``ISA.X86.Next.checked_direct,
          ``ISA.X86.Next.checked_prefixed, ``ISA.X86.Next.checkedDirectBounds,
          ``ISA.X86.Next.checkedPrefixBounds, ``ISA.X86.Next.PushAccess.branch,
          ``ISA.X86.Next.checked_length, ``ISA.X86.Next.checked_payload,
          ``ISA.X86.Next.checked_width, ``ISA.X86.Next.checked_of_lookup,
          ``ISA.X86.returns_block, ``ISA.X86.checked_arrives_block,
          ``ISA.Tokenizer.success_cases, ``ISA.Tokenizer.published_one,
          ``ISA.Tokenizer.published_slice] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Parse.returns_complete then
      for part in [``ISA.Spend.Parses.read, ``ISA.X86.Parse.firstNext,
          ``ISA.X86.Parse.receiver, ``ISA.X86.Parse.loop_complete,
          ``ISA.X86.Parse.pushAccess, ``ISA.X86.Parse.consume_read,
          ``ISA.X86.Parse.repeatCall, ``ISA.X86.Next.checked_of_read,
          ``ISA.X86.Parse.exhausted, ``ISA.X86.Next.checked_stopped,
          ``ISA.X86.Parse.finish, ``ISA.X86.returns_block] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Next.checked_failed_read then
      for part in [``ISA.X86.Next.checkedDirectBounds, ``ISA.X86.Next.checkedPrefixBounds,
          ``ISA.X86.Next.checked_length, ``ISA.X86.Next.checked_payload,
          ``ISA.X86.Next.checked_error, ``ISA.X86.Next.checked_concat,
          ``ISA.X86.Next.checked_box, ``ISA.X86.Next.checked_box_of_concat,
          ``ISA.X86.Next.checked_publish_error, ``ISA.X86.returns_block] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Scan.returns_checked || n == ``ISA.X86.Scan.returns_malformed then
      for part in [``ISA.X86.Scan.start, ``ISA.X86.Scan.callNext, ``ISA.X86.Scan.initial,
          ``ISA.X86.Scan.reach_suffix, ``ISA.X86.Scan.consume, ``ISA.X86.Scan.testSuccess,
          ``ISA.X86.Scan.returnFalse, ``ISA.X86.Scan.Access.push, ``ISA.X86.Next.checked_of_read,
          ``ISA.X86.checked_of_decodeAt, ``ISA.X86.returns_block,
          ``BtcLean.Script.OpSuccessScan.scan_eq_iff] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.PushOnly.returns_all then
      for part in [``ISA.X86.PushOnly.initial, ``ISA.X86.PushOnly.consume,
          ``ISA.X86.PushOnly.testOpcode, ``ISA.X86.PushOnly.exhausted,
          ``ISA.X86.PushOnly.returnTrue, ``ISA.X86.PushOnly.returnError,
          ``ISA.X86.PushOnly.loop_all, ``ISA.X86.PushOnly.failed,
          ``ISA.X86.PushOnly.ErrorSupport.after, ``ISA.X86.Scan.saved_after,
          ``ISA.X86.Next.checked_stopped, ``ISA.X86.Next.checked_of_read,
          ``ISA.X86.Next.checked_failed_read, ``ISA.X86.Next.checked_concat,
          ``ISA.X86.Next.checked_box_of_concat, ``ISA.X86.Next.checked_publish_error,
          ``ISA.Spend.isPushOnly_read, ``ISA.X86.checked_arrives_block,
          ``ISA.X86.checked_of_decodeAt, ``ISA.X86.returns_block] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.PushOnly.returns_complete then
      for part in [``ISA.X86.PushOnly.start, ``ISA.X86.PushOnly.callNext,
          ``ISA.X86.PushOnly.returnTrue, ``ISA.X86.PushOnly.testOpcode,
          ``ISA.X86.PushOnly.loop_complete, ``ISA.X86.PushOnly.consume, ``ISA.X86.PushOnly.initial,
          ``ISA.X86.PushOnly.exhausted, ``ISA.X86.Scan.NextAccess.savedAfter,
          ``ISA.X86.Scan.initial_input, ``ISA.X86.Scan.NextAccess.push,
          ``ISA.X86.Next.checked_stopped, ``ISA.X86.Next.checked_of_read,
          ``ISA.Spend.Parses.read, ``ISA.Spend.isPushOnly_read, ``ISA.X86.checked_of_decodeAt,
          ``ISA.X86.returns_block] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.PushOnly.returns_pushOnly then
      for part in [``ISA.X86.PushOnly.returns_complete, ``ISA.Spend.parses_of_isPushOnly] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Scan.returns_checked then
      for part in [``ISA.X86.Scan.exhausted, ``ISA.X86.Next.checked_stopped] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Scan.returns_malformed then
      for part in [``ISA.X86.Next.checked_failed_read, ``ISA.X86.Scan.Access.error,
          ``BtcLean.Impl.Btcd.RiscV.Tokenizer.ScriptView] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Parse.returns_malformed then
      unless used.contains ``ISA.X86.Parse.returns_malformed_at do
        throwError "{n} does not include the reached cursor"
    if n == ``ISA.X86.Parse.returns_malformed_at || n == ``ISA.X86.Parse.returns_malformed then
      for part in [``ISA.X86.Parse.AtNext, ``BtcLean.Impl.Btcd.RiscV.Tokenizer.ScriptView] do
        unless used.contains part do throwError "{n} does not include {part}"
      for part in [``ISA.X86.Parse.startLoop, ``ISA.X86.Parse.reach_failure,
          ``ISA.X86.Parse.consume_read, ``ISA.X86.Parse.ErrorSupport.after,
          ``ISA.X86.Next.checked_failed_read, ``ISA.X86.Parse.returnError] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.NewEngine.returns_malformed_sig ||
        n == ``ISA.X86.NewEngine.returns_malformed_pk then
      for part in [``ISA.X86.NewEngine.InvalidInput.run, ``ISA.X86.NewEngine.ErrorImage.after,
          ``ISA.X86.Parse.returns_malformed, ``ISA.X86.NewEngine.childAway,
          ``ISA.X86.NewEngine.rejectParse, ``ISA.X86.Next.checked_failed_read,
          ``ISA.Spend.scriptCheck_parseFailure, ``ISA.Spend.verifyScript_parseFailure,
          ``ISA.Spend.parses_of_eval_base, ``ISA.Spend.parses_of_run] do
        unless used.contains part do throwError "{n} does not include {part}"
      if n == ``ISA.X86.NewEngine.returns_malformed_sig then
        unless used.contains ``ISA.X86.NewEngine.enterParser do
          throwError "{n} omits the first constructor parser call"
      else
        for part in [``ISA.X86.NewEngine.enterLoop, ``ISA.X86.NewEngine.ParseInput.step,
            ``ISA.X86.NewEngine.requestParse] do
          unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.NewEngine.returns_notPushOnly then
      for part in [``ISA.X86.NewEngine.prepareChecks, ``ISA.X86.NewEngine.requestEngine,
          ``ISA.X86.NewEngine.ViaObject.append, ``ISA.X86.NewEngine.BeforeChecks.toPush,
          ``ISA.X86.NewEngine.reachHash, ``ISA.X86.NewEngine.hashPointer,
          ``ISA.X86.NewEngine.callPushOnly, ``ISA.X86.NewEngine.AtPush.decline,
          ``ISA.X86.NewEngine.PushErrorImage.after, ``ISA.X86.NewEngine.ParserImage.afterTables,
          ``ISA.X86.NewEngine.viaPush_of_false, ``ISA.X86.NewEngine.Declined.reject,
          ``ISA.X86.NewEngine.requestPushError, ``ISA.X86.NewEngine.leavePushError,
          ``ISA.Spend.Copies.fields, ``ISA.Spend.scriptCheck_notPushOnly,
          ``ISA.X86.PushOnly.returns_all, ``ISA.X86.PushOnly.initial,
          ``ISA.X86.PushOnly.consume, ``ISA.X86.PushOnly.testOpcode,
          ``ISA.X86.PushOnly.returnError, ``ISA.X86.PushOnly.failed,
          ``ISA.X86.Next.checked_of_read, ``ISA.X86.Next.checked_failed_read,
          ``ISA.X86.Next.checked_concat, ``ISA.X86.Next.checked_box_of_concat,
          ``ISA.X86.Next.checked_publish_error, ``ISA.X86.checked_arrives_block,
          ``ISA.X86.checked_of_decodeAt, ``ISA.X86.returns_block] do
        unless used.contains part do throwError "{n} does not include {part}"
      for part in [``ISA.X86.NewEngine.installHeaders, ``ISA.X86.Parse.returns_complete] do
        if used.contains part then throwError "{n} unexpectedly parses after rejection via {part}"
    if n == ``ISA.X86.NewEngine.returns_hash then
      for part in [``ISA.X86.NewEngine.parseScriptsHash,
          ``ISA.X86.NewEngine.requestScriptsHash, ``ISA.X86.NewEngine.ParsedWith.toMarkedMain,
          ``ISA.X86.NewEngine.assignAtZero, ``ISA.X86.NewEngine.FrameData.toMain,
          ``ISA.X86.NewEngine.Marked.bytes, ``ISA.X86.NewEngine.assigned_mark,
          ``ISA.X86.NewEngine.requestMain, ``ISA.X86.NewEngine.ParsedWith.markedStacks,
          ``ISA.X86.NewEngine.AtMainWith.toAlt, ``ISA.X86.NewEngine.installMain,
          ``ISA.X86.NewEngine.requestAlt, ``ISA.X86.NewEngine.AtAltWith.toTokenizer,
          ``ISA.X86.NewEngine.installAlt, ``ISA.X86.NewEngine.skipWitness,
          ``ISA.X86.NewEngine.stacks_mark, ``ISA.X86.NewEngine.AtTokenizerWith.finishHash,
          ``ISA.X86.NewEngine.AtTokenizerWith.initialize,
          ``ISA.X86.NewEngine.AtTokenizerWith.select, ``ISA.X86.NewEngine.selectHeader,
          ``ISA.X86.NewEngine.clearTokenizer, ``ISA.X86.NewEngine.fillTokenizer,
          ``ISA.RV64.NewEngine.EngineBytes.token, ``ISA.X86.NewEngine.AtCopyWith.finish,
          ``ISA.X86.NewEngine.copyTransaction, ``ISA.X86.NewEngine.installIndex,
          ``ISA.RV64.NewEngine.EngineBytes.transaction, ``ISA.X86.NewEngine.completed_mark,
          ``ISA.X86.NewEngine.ReadyWith.finish, ``ISA.X86.NewEngine.leaveSuccess,
          ``ISA.X86.NewEngine.ViaStacks.append, ``ISA.X86.NewEngine.HashSuccess.marker,
          ``ISA.X86.Parse.returns_complete, ``ISA.X86.PushOnly.returns_pushOnly,
          ``ISA.X86.Next.checked_of_read, ``ISA.X86.checked_arrives_block,
          ``ISA.X86.returns_block] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.NewEngine.parseScriptsHash then
      for part in [``ISA.X86.NewEngine.requestScriptsHash,
          ``ISA.X86.NewEngine.AtMarkedPair.toLoop, ``ISA.X86.NewEngine.ObjectCall.toLoopWith,
          ``ISA.X86.NewEngine.installHeaders, ``ISA.X86.NewEngine.writtenHeaders,
          ``ISA.X86.NewEngine.Marked.after, ``ISA.X86.NewEngine.AtLoopWith.parseMarked,
          ``ISA.X86.NewEngine.AtLoopWith.parsePair, ``ISA.X86.NewEngine.ParseInput.step,
          ``ISA.X86.NewEngine.ParseInput.run, ``ISA.X86.NewEngine.requestParse,
          ``ISA.X86.NewEngine.advanceParse, ``ISA.X86.NewEngine.exitParse,
          ``ISA.X86.NewEngine.Marked.marker, ``ISA.X86.NewEngine.ViaPair.append,
          ``ISA.X86.NewEngine.stepOfReturn, ``ISA.X86.NewEngine.ParserImage.afterTables,
          ``ISA.X86.Parse.returns_complete, ``ISA.X86.PushOnly.returns_pushOnly,
          ``ISA.X86.Next.checked_of_read, ``ISA.X86.returns_block] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.NewEngine.requestScriptsHash then
      for part in [``ISA.X86.NewEngine.ViaObject.append, ``ISA.X86.NewEngine.prepareChecks,
          ``ISA.X86.NewEngine.pushBottom, ``ISA.X86.NewEngine.ParseInput.pushAccess,
          ``ISA.X86.NewEngine.ParseInput.runPushOnly, ``ISA.X86.NewEngine.reachHash,
          ``ISA.X86.NewEngine.callPushOnly, ``ISA.X86.NewEngine.Spills.afterLink,
          ``ISA.X86.NewEngine.BeforeChecks.toPush, ``ISA.X86.NewEngine.AtPush.run,
          ``ISA.X86.NewEngine.markHash, ``ISA.X86.NewEngine.AfterPush.requestPair,
          ``ISA.X86.NewEngine.hashPointer, ``ISA.X86.NewEngine.inspectHash,
          ``ISA.X86.PushOnly.returns_pushOnly, ``ISA.X86.Next.checked_stopped,
          ``ISA.X86.Next.checked_of_read, ``ISA.X86.NewEngine.ParserImage.afterTables,
          ``ISA.X86.checked_of_decodeAt, ``ISA.X86.returns_block] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.NewEngine.hashPointer then
      for part in [``ISA.X86.NewEngine.inspectHash, ``ISA.RV64.Verify.P2SH.matches_of_bytes] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.BuildWitness.returns_unexpected then
      for part in [``ISA.X86.BuildWitness.callCheck, ``ISA.X86.BuildWitness.returns_none,
          ``ISA.X86.BuildWitness.ToCheck.miss, ``ISA.X86.BuildWitness.request,
          ``ISA.X86.BuildWitness.Request.finish, ``ISA.X86.BuildWitness.leave,
          ``ISA.X86.Execute.ViaConversion.append, ``ISA.Spend.Copies.fields,
          ``ISA.X86.checked_of_decodeAt, ``ISA.X86.returns_block,
          ``ISA.SpendImages.btcdAMD64BuildWitnessProgram,
          ``ISA.SpendImages.btcdAMD64IsWitnessProgram] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.NewEngine.returns_witnessAbsent then
      for part in [``ISA.X86.NewEngine.requestScriptsUnlessHash,
          ``ISA.X86.NewEngine.ParseInput.outsideHash,
          ``ISA.X86.NewEngine.AtLoop.parsePair, ``ISA.X86.Parse.returns_complete,
          ``ISA.X86.NewEngine.AtAltWith.toWitness, ``ISA.X86.NewEngine.callWitness,
          ``ISA.X86.NewEngine.AtAlt.toBuild, ``ISA.X86.NewEngine.installAlt,
          ``ISA.Spend.Entry.WitnessFields.after, ``ISA.X86.NewEngine.requestAltUnlessHash,
          ``ISA.X86.NewEngine.AtAltWith.toBuild, ``ISA.X86.NewEngine.stacksModel_marker,
          ``ISA.X86.NewEngine.witnessAccess, ``ISA.X86.BuildWitness.callCheckWith,
          ``ISA.X86.BuildWitness.ToCheckWith.miss, ``ISA.X86.BuildWitness.returns_none,
          ``ISA.X86.BuildWitness.leaveAbsent, ``ISA.X86.BuildWitness.returns_absent,
          ``ISA.X86.NewEngine.FrameData.afterWitness, ``ISA.X86.NewEngine.resumeWitness,
          ``ISA.X86.NewEngine.WitnessCall.resume, ``ISA.X86.NewEngine.AtTokenizer.initialize,
          ``ISA.X86.NewEngine.AtCopy.finish, ``ISA.X86.NewEngine.Ready.finish,
          ``ISA.X86.NewEngine.copyTransaction, ``ISA.X86.NewEngine.leaveSuccess,
          ``ISA.X86.checked_of_decodeAt, ``ISA.X86.checked_arrives_block, ``ISA.X86.returns_block,
          ``ISA.SpendImages.btcdAMD64BuildWitnessProgram,
          ``ISA.SpendImages.btcdAMD64IsWitnessProgram] do
        unless used.contains part do throwError "{n} missing {part}"
      for part in [``ISA.X86.NewEngine.skipWitness, ``ISA.X86.NewEngine.AtAltWith.toTokenizer,
          ``ISA.X86.BuildWitness.request, ``ISA.X86.BuildWitness.returns_unexpected,
          ``ISA.X86.NewEngine.WitnessCall.reject, ``ISA.X86.NewEngine.rejectWitness,
          ``ISA.X86.NewEngine.WitnessRuntime, ``ISA.X86.BuildWitness.Setup,
          ``ISA.X86.NewEngine.WitnessImage] do
        if used.contains part then throwError "{n} unexpectedly follows {part}"
    if n == ``ISA.X86.NewEngine.returns_unexpected then
      for part in [``ISA.X86.NewEngine.requestScriptsUnlessHash,
          ``ISA.X86.NewEngine.ParseInput.outsideHash, ``ISA.X86.NewEngine.AtLoop.parsePair,
          ``ISA.X86.Parse.returns_complete, ``ISA.X86.NewEngine.AtAltWith.toWitness,
          ``ISA.X86.NewEngine.callWitness, ``ISA.X86.NewEngine.AtAlt.toBuild,
          ``ISA.X86.NewEngine.installAlt, ``ISA.Spend.Entry.WitnessFields.after,
          ``ISA.X86.NewEngine.requestAltUnlessHash, ``ISA.X86.NewEngine.AtAltWith.toBuild,
          ``ISA.X86.NewEngine.stacksModel_marker, ``ISA.X86.NewEngine.witnessAccess,
          ``ISA.X86.NewEngine.WitnessImage.ready, ``ISA.X86.BuildWitness.returns_unexpected,
          ``ISA.X86.NewEngine.WitnessCall.reject, ``ISA.X86.NewEngine.rejectWitness,
          ``ISA.Spend.Entry.WitnessFields.nonzero, ``ISA.X86.checked_of_decodeAt,
          ``ISA.X86.returns_block] do
        unless used.contains part do throwError "{n} does not include {part}"
      for part in [``ISA.X86.NewEngine.skipWitness, ``ISA.X86.NewEngine.AtAltWith.toTokenizer] do
        if used.contains part then throwError "{n} unexpectedly follows {part}"
    if n == ``ISA.X86.NewEngine.returns_unlessHash then
      for part in [``ISA.X86.NewEngine.inspectHash, ``ISA.RV64.Verify.P2SH.matches_of_bytes,
          ``ISA.X86.NewEngine.requestPairUnlessHash, ``ISA.X86.NewEngine.OutsideHash.saved,
          ``ISA.X86.NewEngine.requestScriptsUnlessHash, ``ISA.X86.NewEngine.ParseInput.outsideHash,
          ``ISA.X86.NewEngine.AtLoop.parsePair, ``ISA.X86.Parse.returns_complete,
          ``ISA.X86.NewEngine.AtAlt.toTokenizer, ``ISA.X86.NewEngine.Ready.finish] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.NewEngine.returns_complete then
      unless used.contains ``ISA.X86.NewEngine.returns_unlessHash do
        throwError "{n} omits the template generalization"
      for part in [``ISA.X86.NewEngine.enterLoop, ``ISA.X86.NewEngine.AtLoop.parsePair,
          ``ISA.X86.NewEngine.ParseInput.step, ``ISA.X86.NewEngine.requestParse,
          ``ISA.X86.NewEngine.ParseInput.run, ``ISA.X86.NewEngine.ParserImage.afterTables,
          ``ISA.X86.Parse.returns_complete, ``ISA.X86.NewEngine.stepOfReturn,
          ``ISA.X86.NewEngine.advanceParse, ``ISA.X86.NewEngine.exitParse,
          ``ISA.X86.NewEngine.Parsed.toMain, ``ISA.X86.NewEngine.AtMain.toAlt,
          ``ISA.X86.NewEngine.AtAlt.toTokenizer, ``ISA.X86.NewEngine.Ready.finish,
          ``ISA.X86.returns_block, ``ISA.X86.checked_arrives_block] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.NewEngine.returns_widthOne then
      for part in [``ISA.X86.NewEngine.initStacks, ``ISA.X86.NewEngine.AtTokenizer.initialize,
          ``ISA.X86.NewEngine.AtCopy.finish, ``ISA.X86.NewEngine.Ready.finish] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.NewEngine.AtTokenizer.initialize then
      for part in [``ISA.X86.NewEngine.selectHeader, ``ISA.X86.NewEngine.clearTokenizer,
          ``ISA.X86.NewEngine.fillTokenizer, ``ISA.RV64.NewEngine.EngineBytes.token] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.NewEngine.initStacks then
      for part in [``ISA.X86.NewEngine.parseScripts, ``ISA.X86.NewEngine.assign,
          ``ISA.X86.NewEngine.Parsed.toMain, ``ISA.X86.NewEngine.AtMain.toAlt,
          ``ISA.X86.NewEngine.AtAlt.toTokenizer, ``ISA.X86.NewEngine.requestMain,
          ``ISA.X86.NewEngine.installMain, ``ISA.X86.NewEngine.requestAlt,
          ``ISA.X86.NewEngine.installAlt, ``ISA.X86.NewEngine.skipWitness,
          ``ISA.X86.NewEngine.FrameData.afterCall, ``ISA.X86.NewEngine.FrameData.push] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.NewEngine.requestMain || n == ``ISA.X86.NewEngine.requestAlt then
      unless used.contains ``ISA.X86.NewEngine.StackSetup.size do
        throwError "{n} omits the linked slice stride"
    if n == ``ISA.X86.NewEngine.parseScripts then
      for part in [``ISA.X86.NewEngine.enterLoop, ``ISA.X86.NewEngine.AtLoop.parseBoth,
          ``ISA.X86.NewEngine.Parsing.step, ``ISA.X86.NewEngine.requestParse,
          ``ISA.X86.NewEngine.Parsing.run, ``ISA.X86.NewEngine.Parsing.afterBytes,
          ``ISA.X86.NewEngine.Parsing.afterTables, ``ISA.X86.Parse.returns_widthOne,
          ``ISA.X86.NewEngine.advanceParse, ``ISA.X86.NewEngine.exitParse] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Next.checked_one then
      for part in [``ISA.X86.Next.checked_of_lookup, ``ISA.X86.Next.checked_width,
          ``ISA.X86.Next.checked_testOne, ``ISA.X86.Next.checked_finishOne,
          ``ISA.X86.Next.checked_arrives_one, ``ISA.X86.returns_block] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Parse.returns_widthOne then
      for part in [``ISA.X86.Parse.firstNext, ``ISA.X86.Parse.receiver, ``ISA.X86.Parse.loop,
          ``ISA.X86.Parse.consume, ``ISA.X86.Parse.repeatCall, ``ISA.X86.Next.checked_one,
          ``ISA.X86.Parse.exhausted, ``ISA.X86.Next.checked_stopped, ``ISA.X86.Parse.finish] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Parse.returns_empty then
      for part in [``ISA.X86.Parse.firstNext, ``ISA.X86.Parse.receiver, ``ISA.X86.Parse.links,
          ``ISA.RV64.Parse.fresh_copied, ``ISA.X86.Parse.exhausted, ``ISA.X86.Next.checked_stopped,
          ``ISA.X86.Next.checked_of_lookup, ``ISA.X86.Parse.finish, ``ISA.X86.returns_block] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Parse.firstNext then
      unless used.contains ``ISA.X86.Parse.start do throwError "{n} omits the parser prologue"
    if n == ``ISA.X86.NewEngine.enterParser then
      for part in [``ISA.X86.NewEngine.enterLoop, ``ISA.X86.NewEngine.AtLoop.first,
          ``ISA.X86.NewEngine.requestParse] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.NewEngine.enterLoop then
      for part in [``ISA.X86.NewEngine.requestScripts, ``ISA.X86.NewEngine.AtPair.toLoop,
          ``ISA.X86.NewEngine.installHeaders, ``ISA.X86.NewEngine.writtenHeaders,
          ``ISA.X86.NewEngine.Initialized.afterCall, ``ISA.X86.NewEngine.Initialized.afterHeaders] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.NewEngine.requestScripts then
      for part in [``ISA.X86.NewEngine.requestEngine, ``ISA.X86.NewEngine.Request.call,
          ``ISA.X86.NewEngine.clearEngine, ``ISA.X86.NewEngine.install,
          ``ISA.X86.NewEngine.requestPair, ``ISA.X86.NewEngine.PairRequest.size] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.NewEngine.requestEngine then
      for part in [``ISA.X86.NewEngine.selectInput, ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.NewEngine.requestEngine then
      for part in [``ISA.RV64.NewEngine.selectInput, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if constructors.contains n then
      let machine := if n == ``ISA.RV64.NewEngine.returns_empty then
          [``ISA.RV64.NewEngine.selectInput, ``ISA.RV64.NewEngine.enter, ``ISA.RV64.NewEngine.leave,
           ``ISA.RV64.returns_block, ``ISA.RV64.checked_of_decodeAt]
        else
          [``ISA.X86.NewEngine.selectInput, ``ISA.X86.NewEngine.enter, ``ISA.X86.NewEngine.leave,
           ``ISA.X86.returns_block, ``ISA.X86.checked_of_decodeAt]
      for part in machine ++ [``ISA.Spend.scriptCheck_empty, ``ISA.Spend.Copies.fields,
          ``ISA.Spend.preserved] do
        unless used.contains part do throwError "{n} does not include {part}"
    for (core, checked, fetch) in [
        (``ISA.RV64.CoreFinality.checked_isFinalTx, ``ISA.RV64.returnsC_block,
          ``ISA.RV64.checked_of_decodeAt),
        (``ISA.X86.CoreFinality.checked_isFinalTx, ``ISA.X86.returns_block,
          ``ISA.X86.checked_of_decodeAt)] do
      if n == core then
        for proof in [checked, fetch, ``ISA.Core.TransactionAccess.after] do
          unless used.contains proof do throwError "{n} does not include {proof}"
    if n == ``ISA.RV64.checked_both_layouts then
      for proof in [``ISA.RV64.returns_block, ``ISA.RV64.checked_of_decodeAt,
          ``ISA.InputAccess.after] do
        unless used.contains proof do throwError "{n} does not include {proof}"
    if n == ``ISA.X86.checked_isLockTimeSatisfied then
      for proof in [``ISA.X86.returns_block, ``ISA.X86.checked_of_decodeAt,
          ``ISA.InputAccess.after] do
        unless used.contains proof do throwError "{n} does not include {proof}"
    for (reader, body) in [(``ISA.RV64.GetOp.returns_getScriptOp, ``ISA.RV64.GetOp.body),
                           (``ISA.X86.GetOp.returns_getScriptOp, ``ISA.X86.GetOp.body)] do
      if n == reader then
        unless used.contains body do throwError "{n} does not include {body}"
    for (body, parts) in [
        (``ISA.X86.Scan.returns_scan_enabled,
          [``ISA.X86.Scan.run_of_next, ``ISA.X86.Scan.next_enabled,
          ``ISA.X86.Scan.fresh, ``ISA.Scan.Fresh.enabled, ``ISA.Tokenizer.live_amd64]),
        (``ISA.X86.Scan.next_enabled,
          [``ISA.X86.Next.returns_next_enabled_cursor, ``ISA.Barrier.Chain.transport,
          ``ISA.Barrier.Buffer.after, ``ISA.Tokenizer.LiveOutcome.report_success]),
        (``ISA.RV64.Scan.returns_scan_enabled,
          [``ISA.RV64.Scan.run_of_next, ``ISA.RV64.Scan.next_enabled,
          ``ISA.RV64.Scan.fresh, ``ISA.Scan.Fresh.enabled, ``ISA.Tokenizer.live_rv64]),
        (``ISA.RV64.Scan.next_enabled,
          [``ISA.RV64.Next.returns_next_enabled_cursor, ``ISA.Barrier.Chain.transport,
          ``ISA.Barrier.Buffer.after, ``ISA.Tokenizer.LiveOutcome.report_success]),
        (``ISA.X86.Next.Pair.second, [``ISA.X86.Next.Pair.second_cursor]),
        (``ISA.X86.Next.Pair.publish, [``ISA.X86.Next.Pair.publish_cursor]),
        (``ISA.X86.Next.enabledDirect, [``ISA.X86.Next.enabledDirect_cursor]),
        (``ISA.X86.Next.enabledPrefix, [``ISA.X86.Next.enabledPrefix_cursor]),
        (``ISA.X86.Next.returns_direct_enabled, [``ISA.X86.Next.returns_direct_enabled_cursor]),
        (``ISA.X86.Next.returns_prefixed_enabled, [``ISA.X86.Next.returns_prefixed_enabled_cursor]),
        (``ISA.X86.Next.returns_of_read_enabled, [``ISA.X86.Next.returns_of_read_enabled_cursor]),
        (``ISA.X86.Next.returns_next_enabled, [``ISA.X86.Next.returns_next_enabled_cursor]),
        (``ISA.X86.Next.Pair.second_cursor,
          [``ISA.X86.Next.Pair.finish, ``ISA.X86.Next.Pair.log, ``ISA.X86.Next.Available.cursor]),
        (``ISA.X86.Next.Pair.publish_cursor,
          [``ISA.X86.Next.Pair.first, ``ISA.X86.Next.Pair.second_cursor]),
        (``ISA.X86.Next.returns_next_enabled_cursor,
          [``ISA.X86.Next.returns_of_read_enabled_cursor,
          ``ISA.X86.Next.returns_of_failed_read_enabled,
          ``ISA.X86.Next.returns_false_of_stopped]),
        (``ISA.X86.Next.returns_of_read_enabled_cursor,
          [``ISA.X86.Next.returns_one_capacity, ``ISA.X86.Next.returns_direct_enabled_cursor,
          ``ISA.X86.Next.returns_prefixed_enabled_cursor, ``ISA.Tokenizer.success_cases]),
        (``ISA.X86.Next.returns_direct_enabled_cursor,
          [``ISA.X86.Next.run_of_width, ``ISA.X86.Next.direct_bounds,
          ``ISA.X86.Next.enabledDirect_cursor, ``ISA.Tokenizer.emitted_slice]),
        (``ISA.X86.Next.returns_prefixed_enabled_cursor,
          [``ISA.X86.Next.run_of_width, ``ISA.X86.Next.prefix_bounds,
          ``ISA.X86.Next.load_length, ``ISA.X86.Next.payload_bounds,
          ``ISA.X86.Next.enabledPrefix_cursor, ``ISA.Tokenizer.emitted_slice]),
        (``ISA.X86.Next.enabledDirect_cursor,
          [``ISA.X86.Next.testDirect, ``ISA.X86.Next.sizeDirect,
          ``ISA.X86.Next.Pair.first, ``ISA.X86.Next.Pair.second_cursor, ``ISA.X86.Next.Pair.finish,
          ``ISA.X86.Next.Pair.log, ``ISA.X86.Barrier.returns]),
        (``ISA.X86.Next.enabledPrefix_cursor,
          [``ISA.X86.Next.testPrefix, ``ISA.X86.Next.sizePrefix,
          ``ISA.X86.Next.Pair.first, ``ISA.X86.Next.Pair.second_cursor, ``ISA.X86.Next.Pair.finish,
          ``ISA.X86.Next.Pair.log, ``ISA.X86.Barrier.returns]),
        (``ISA.X86.Next.returns_of_failed_read_enabled,
          [``ISA.X86.Next.box_of_failed_read, ``ISA.X86.Next.concat_of_failed_read,
          ``ISA.X86.Next.enter_box, ``ISA.X86.Next.testError, ``ISA.X86.Next.Pair.log,
          ``ISA.X86.Next.finishError, ``ISA.Tokenizer.Attempted.reject_kept]),
        (``ISA.RV64.Next.Pair.second, [``ISA.RV64.Next.Pair.second_cursor]),
        (``ISA.RV64.Next.Pair.publish, [``ISA.RV64.Next.Pair.publish_cursor]),
        (``ISA.RV64.Next.enabledDirect, [``ISA.RV64.Next.enabledDirect_cursor]),
        (``ISA.RV64.Next.enabledPrefix, [``ISA.RV64.Next.enabledPrefix_cursor]),
        (``ISA.RV64.Next.returns_direct_enabled, [``ISA.RV64.Next.returns_direct_enabled_cursor]),
        (``ISA.RV64.Next.returns_prefixed_enabled,
          [``ISA.RV64.Next.returns_prefixed_enabled_cursor]),
        (``ISA.RV64.Next.returns_of_read_enabled, [``ISA.RV64.Next.returns_of_read_enabled_cursor]),
        (``ISA.RV64.Next.returns_next_enabled, [``ISA.RV64.Next.returns_next_enabled_cursor]),
        (``ISA.RV64.Next.Pair.second_cursor,
          [``ISA.RV64.Next.Pair.finish, ``ISA.RV64.Next.Pair.log, ``ISA.RV64.Next.Available.cursor]),
        (``ISA.RV64.Next.Pair.publish_cursor,
          [``ISA.RV64.Next.Pair.first, ``ISA.RV64.Next.Pair.second_cursor]),
        (``ISA.RV64.Next.returns_next_enabled_cursor,
          [``ISA.RV64.Next.returns_of_read_enabled_cursor,
          ``ISA.RV64.Next.returns_of_failed_read_enabled,
          ``ISA.RV64.Next.returns_false_of_stopped]),
        (``ISA.RV64.Next.returns_of_read_enabled_cursor,
          [``ISA.RV64.Next.returns_one_capacity, ``ISA.RV64.Next.returns_direct_enabled_cursor,
          ``ISA.RV64.Next.returns_prefixed_enabled_cursor, ``ISA.Tokenizer.success_cases]),
        (``ISA.RV64.Next.returns_direct_enabled_cursor,
          [``ISA.RV64.Next.run_of_width, ``ISA.RV64.Next.direct_bounds,
          ``ISA.RV64.Next.enabledDirect_cursor, ``ISA.Tokenizer.emitted_slice]),
        (``ISA.RV64.Next.returns_prefixed_enabled_cursor,
          [``ISA.RV64.Next.run_of_width, ``ISA.RV64.Next.prefix_bounds,
          ``ISA.RV64.Next.load_length, ``ISA.RV64.Next.payload_bounds,
          ``ISA.RV64.Next.enabledPrefix_cursor, ``ISA.Tokenizer.emitted_slice]),
        (``ISA.RV64.Next.enabledDirect_cursor,
          [``ISA.RV64.Next.testDirect, ``ISA.RV64.Next.sizeDirect,
          ``ISA.RV64.Next.Pair.first,
          ``ISA.RV64.Next.Pair.second_cursor, ``ISA.RV64.Next.Pair.finish,
          ``ISA.RV64.Next.Pair.log, ``ISA.RV64.Barrier.returns]),
        (``ISA.RV64.Next.enabledPrefix_cursor,
          [``ISA.RV64.Next.testPrefix, ``ISA.RV64.Next.sizePrefix,
          ``ISA.RV64.Next.Pair.first,
          ``ISA.RV64.Next.Pair.second_cursor, ``ISA.RV64.Next.Pair.finish,
          ``ISA.RV64.Next.Pair.log, ``ISA.RV64.Barrier.returns]),
        (``ISA.RV64.Next.returns_of_failed_read_enabled,
          [``ISA.RV64.Next.box_of_failed_read, ``ISA.RV64.Next.concat_of_failed_read,
          ``ISA.RV64.Next.enter_box, ``ISA.RV64.Next.testError, ``ISA.RV64.Next.Pair.log,
          ``ISA.RV64.Next.finishError, ``ISA.Tokenizer.Attempted.reject_kept]),
        (``ISA.X86.Next.Pair.log, [``ISA.X86.Next.Pair.call, ``ISA.X86.Next.Pair.fill,
          ``ISA.X86.Barrier.returns, ``ISA.X86.Next.Pair.words]),
        (``ISA.RV64.Next.Pair.log, [``ISA.RV64.Next.Pair.call, ``ISA.RV64.Next.Pair.fill,
          ``ISA.RV64.Barrier.returns, ``ISA.RV64.Next.Pair.words]),
        (``ISA.X86.Next.returns_one_of_barrier_enabled,
          [``ISA.X86.Next.arrives_one, ``ISA.X86.Next.testOne, ``ISA.X86.Next.callThree,
          ``ISA.X86.Barrier.returns, ``ISA.X86.Next.fillThree, ``ISA.X86.Next.finishOne,
          ``ISA.Tokenizer.ProtectedInput.one]),
        (``ISA.RV64.Next.returns_one_of_barrier_enabled,
          [``ISA.RV64.Next.arrives_one, ``ISA.RV64.Next.testOne, ``ISA.RV64.Next.callThree,
          ``ISA.RV64.Barrier.returns, ``ISA.RV64.Next.fillThree, ``ISA.RV64.Next.finishOne,
          ``ISA.Tokenizer.ProtectedInput.one]),
        (``ISA.RV64.Barrier.returns, [``ISA.RV64.Barrier.enterTwo, ``ISA.RV64.Barrier.enterThree,
          ``ISA.RV64.Barrier.reserve, ``ISA.RV64.Barrier.flush, ``ISA.RV64.Barrier.FlushCall,
          ``ISA.RV64.Barrier.pendingSlots, ``ISA.RV64.Barrier.reload, ``ISA.RV64.Barrier.retry]),
        (``ISA.X86.Barrier.returns, [``ISA.X86.Barrier.enterTwo, ``ISA.X86.Barrier.enterThree,
          ``ISA.X86.Barrier.reserve, ``ISA.X86.Barrier.flush, ``ISA.X86.Barrier.FlushCall,
          ``ISA.X86.Barrier.pendingSlots, ``ISA.X86.Barrier.reload, ``ISA.X86.Barrier.retry]),
        (``ISA.RV64.GetOp.bodyWithRoom, [``ISA.RV64.GetOp.parseVector, ``ISA.RV64.GetOp.capacity,
          ``ISA.RV64.GetOp.copyReuse, ``ISA.RV64.GetOp.publishAt]),
        (``ISA.X86.GetOp.bodyWithRoom, [``ISA.X86.GetOp.parseVector, ``ISA.X86.GetOp.capacity,
          ``ISA.X86.GetOp.copyReuse, ``ISA.X86.GetOp.publishAt])] do
      if n == body then
        for part in parts do
          unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.GetOp.checkedGrowth then
      for part in [``ISA.RV64.GetOp.checkedGrow, ``ISA.RV64.GetOp.allocWithAccess,
          ``ISA.RV64.GetOp.afterAllocWithAccess, ``ISA.RV64.GetOp.checkedCopyGrowth,
          ``ISA.RV64.GetOp.checkedReleaseOld, ``ISA.RV64.GetOp.skipReleaseWithAccess,
          ``ISA.RV64.GetOp.releaseWithAccess, ``ISA.RV64.GetOp.afterReleaseWithAccess,
          ``ISA.RV64.GetOp.installWithAccess, ``ISA.RV64.GetOp.BufferAccess.slots,
          ``ISA.RV64.GetOp.BufferAccess.limits, ``ISA.RV64.GetOp.ViaGrowth,
          ``ISA.RV64.Eval.Numeric.ViaNew, ``ISA.RV64.GetOp.ViaRelease,
          ``ISA.RV64.GetOp.Allocator, ``ISA.RV64.GetOp.Releases, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.GetOp.growth then
      for part in [``ISA.RV64.GetOp.alloc, ``ISA.RV64.GetOp.Allocator.call,
          ``ISA.RV64.GetOp.afterAlloc, ``ISA.RV64.GetOp.copyGrowth,
          ``ISA.RV64.GetOp.skipRelease, ``ISA.RV64.GetOp.release,
          ``ISA.RV64.GetOp.Releases.call, ``ISA.RV64.GetOp.afterRelease,
          ``ISA.RV64.GetOp.install] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.GetOp.growth then
      for part in [``ISA.X86.GetOp.alloc, ``ISA.X86.GetOp.Allocator.call,
          ``ISA.X86.GetOp.afterAlloc, ``ISA.X86.GetOp.copyGrowth,
          ``ISA.X86.GetOp.skipRelease, ``ISA.X86.GetOp.release,
          ``ISA.X86.GetOp.Releases.call, ``ISA.X86.GetOp.afterRelease,
          ``ISA.X86.GetOp.install] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.GetOp.checked_vector || n == ``ISA.RV64.GetOp.checked_withRoom then
      for part in [``ISA.RV64.GetOp.checkedEnter, ``ISA.RV64.GetOp.parseVectorWithAccess,
          ``ISA.RV64.GetOp.parsePrefixedWithAccess, ``ISA.RV64.GetOp.capacityWithAccess,
          ``ISA.RV64.GetOp.reuseWithAccess, ``ISA.RV64.GetOp.checkedCopyReuse,
          ``ISA.RV64.GetOp.bodyWithAccessAndRoom, ``ISA.RV64.GetOp.writeResultWithAccess,
          ``ISA.RV64.GetOp.publishAtWithAccess, ``ISA.RV64.GetOp.leaveWithAccess,
          ``ISA.RV64.returnsC_block, ``ISA.RV64.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.GetOp.checked_vector then
      for part in [``ISA.RV64.GetOp.checked_withRoom, ``ISA.RV64.GetOp.checkedGrowth,
          ``ISA.RV64.GetOp.checkedExpand, ``ISA.RV64.GetOp.VectorPath,
          ``ISA.RV64.GetOp.ViaGrowth.append, ``ISA.RV64.GetOp.VectorResult] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.GetOp.returns_vector then
      for part in [``ISA.RV64.GetOp.returns_withRoom, ``ISA.RV64.GetOp.enter,
          ``ISA.RV64.GetOp.parseVector, ``ISA.RV64.GetOp.capacity, ``ISA.RV64.GetOp.growth,
          ``ISA.RV64.GetOp.writeResult, ``ISA.RV64.GetOp.leave] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.GetOp.returns_withRoom then
      for part in [``ISA.RV64.GetOp.enter, ``ISA.RV64.GetOp.bodyWithRoom, ``ISA.RV64.GetOp.leave] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.SigOps.returns_word || n == ``ISA.RV64.SigOps.returns_getSigOpCount then
      for part in [``ISA.RV64.SigOps.first, ``ISA.RV64.SigOps.loop] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.GetOp.returns_vector then
      for part in [``ISA.X86.GetOp.returns_withRoom, ``ISA.X86.GetOp.enter,
          ``ISA.X86.GetOp.parseVector, ``ISA.X86.GetOp.capacity, ``ISA.X86.GetOp.growth,
          ``ISA.X86.GetOp.writeResult, ``ISA.X86.GetOp.leave] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.GetOp.returns_withRoom then
      for part in [``ISA.X86.GetOp.enter, ``ISA.X86.GetOp.bodyWithRoom, ``ISA.X86.GetOp.leave] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.SigOps.checked_word || n == ``ISA.X86.SigOps.checked_getSigOpCount then
      for part in [``ISA.X86.SigOps.firstWithAccess, ``ISA.X86.SigOps.loopWithAccess,
          ``ISA.X86.SigOps.callWithAccess, ``ISA.X86.SigOps.Access.callee,
          ``ISA.X86.GetOp.checked_getScriptOp, ``ISA.X86.SigOps.incrementWithAccess,
          ``ISA.X86.SigOps.nextWithAccess, ``ISA.X86.returns_block,
          ``ISA.X86.checked_of_decodeAt] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.SigOps.returns_word || n == ``ISA.X86.SigOps.returns_getSigOpCount then
      for part in [``ISA.X86.SigOps.first, ``ISA.X86.SigOps.loop] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.SigOps.checked_word || n == ``ISA.RV64.SigOps.checked_getSigOpCount then
      for part in [``ISA.RV64.SigOps.firstWithAccess, ``ISA.RV64.SigOps.loopWithAccess,
          ``ISA.RV64.SigOps.callWithAccess, ``ISA.RV64.SigOps.Access.callee,
          ``ISA.RV64.GetOp.checked_getScriptOp, ``ISA.RV64.SigOps.incrementWithAccess,
          ``ISA.RV64.SigOps.nextWithAccess, ``ISA.RV64.checked_of_decodeAt,
          ``ISA.RV64.arrivesWith_block] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.SigOps.loop then
      for part in [``ISA.RV64.SigOps.call, ``ISA.RV64.GetOp.returns_getScriptOp,
                   ``ISA.RV64.SigOps.increment, ``ISA.RV64.SigOps.next] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.SigOps.loop then
      for part in [``ISA.X86.SigOps.call, ``ISA.X86.GetOp.returns_getScriptOp,
                   ``ISA.X86.SigOps.increment, ``ISA.X86.SigOps.next] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Scan.returns_scan then
      for part in [``ISA.RV64.Next.returns_next, ``ISA.RV64.Scan.run_of_next,
                   ``ISA.Tokenizer.live_rv64] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.X86.Scan.returns_scan then
      for part in [``ISA.X86.Next.returns_next, ``ISA.X86.Scan.run_of_next,
                   ``ISA.Tokenizer.live_amd64] do
        unless used.contains part do throwError "{n} does not include {part}"
    if n == ``ISA.RV64.Next.returns_next then
      for branch in [``ISA.RV64.Next.returns_false_of_stopped, ``ISA.RV64.Next.returns_of_read,
                      ``ISA.RV64.Next.returns_of_failed_read] do
        unless used.contains branch do throwError "{n} does not cover {branch}"
    if n == ``ISA.X86.Next.returns_next then
      for branch in [``ISA.X86.Next.returns_false_of_stopped, ``ISA.X86.Next.returns_of_read,
                      ``ISA.X86.Next.returns_of_failed_read] do
        unless used.contains branch do throwError "{n} does not cover {branch}"
    if n == ``ISA.RV64.Next.returns_of_failed_read then
      unless used.contains ``ISA.RV64.arrives_block do
        throwError "{n} does not reach the runtime through checked blocks"
    if n == ``ISA.X86.Next.returns_of_failed_read then
      unless used.contains ``ISA.X86.arrives_block do
        throwError "{n} does not reach the runtime through checked blocks"
    logInfo m!"{n} uses checked blocks and excludes both manual step rules"
