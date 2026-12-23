#!/usr/bin/env bash
# Replay the external x86 proofs without changing either project's dependency graph.
set -euo pipefail

archive=${1:?Pass the pinned Rattle tar.gz from codeload.github.com.}
rev=3237c1496bb7566637d2bacf51c67d8c984d4e56
digest=4e5d430bc3da0ac290af65d97899923e08cb2941e95258d198666c8b752446f0
here=$(cd "$(dirname "$0")" && pwd)
root=$(git rev-parse --show-toplevel)
observed=$(shasum -a 256 < "$archive")
if [[ ${observed%% *} != "$digest" ]]; then
    echo "Expected the Rattle source archive at $rev ($digest)." >&2
    exit 1
fi

# The opcode tables in the Lean model point into x86-model/third_party.
work=$(mktemp -d "${TMPDIR:-/tmp}/btclean-rattle.XXXXXXXX")
work=$(cd "$work" && pwd)
echo "Building Rattle $rev in $work."
tar -xzf "$archive" -C "$work" "rattle-$rev/x86-model"
model="$work/rattle-$rev/x86-model/x86/lean"
cd "$root"
toolchain=$(cat lean-toolchain)
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
(cd "$model" && lake "+$toolchain" build X86.Decode.Encodable X86.Encode.Portable \
    X86.Insn.Instr X86.Fetch X86.Cycle)
lake build Tests.AxiomCommand BtcLean.Impl.ISA.SignatureImages BtcLean.Impl.ISA.CoreSignatureImages \
    BtcLean.Impl.ISA.X86.ExecuteDispatchTls BtcLean.Impl.ISA.X86.Finality \
    BtcLean.Impl.ISA.X86.CoreFinality BtcLean.Impl.ISA.Spend.SignatureFlags \
    BtcLean.Impl.ISA.X86.EvalStrictBytes BtcLean.Script.Interpreter.Signature \
    BtcLean.Impl.ISA.X86.ExecuteEncodingCheck BtcLean.Impl.ISA.X86.EngineWitnessFlagLength \
    BtcLean.Impl.ISA.X86.EngineWitnessDerReturn BtcLean.Impl.ISA.X86.EngineWitnessFlagRoute \
    BtcLean.Impl.ISA.Spend.KeyHashEncodingLength BtcLean.Impl.ISA.X86.EngineWitnessDerPropagation \
    BtcLean.Impl.ISA.X86.VerifySavedPairShapePublic \
    BtcLean.Impl.ISA.Spend.KeyHashEmptyAgreement BtcLean.Impl.ISA.Spend.KeyHashPushedFour \
    BtcLean.Impl.ISA.Spend.FullTruncatedFour BtcLean.Impl.ISA.Spend.FullSuffixFour

# Keep the model and every replay artifact outside btclean's Lake search path.
leanpath=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$work:$model/.lake/build/lib/lean:$leanpath"
for name in RattleFinality RattleDecisions RattleResolves RattleMemoryBase RattleMemoryEvents \
    RattleEffects RattleFetch RattleMapped RattleBoundaries RattleControl \
    RattleMemoryAddress RattleMemoryMove RattleMemoryReturn RattleMemory RattleMemoryBytes \
    RattleMemoryControl RattleMemoryPrefix RattleMemoryAlignment RattleMemoryCoreAlignment \
    RattleMemoryFS RattleMemoryCore RattleRegisterMove RattleArithmetic RattleObservations \
    RattleBits RattleLogic RattleCycleBase RattleCycle RattleCycleEntry RattleMemoryRAM \
    RattleMemoryRun RattleCycleRAM RattleCoverage RattleStep RattleRun RattleTrace \
    RattleReturn RattleBtcd RattleCoreRegister RattleCoreCoverage RattleCore \
    RattleStackRegisters RattleRelativeCall RattleRelativeCompare \
    RattleFrameRules RattleDescriptorRules \
    RattleByteAccess RattleByteFlags RattleByteDispatch RattleSignatureGuard \
    RattleIntegerFlags RattleIntegerRules RattleByteCycle RattleSegment RattleSegmentRun \
    RattleSignatureHeader RattleSignatureBounds RattleSignaturePrefix \
    RattleSignatureReceiver RattleSignatureChecks RattleFirstLength RattleSecondLength \
    RattleSignatureInner RattleSignatureLayout RattleSignatureDecision \
    RattleIntegerPredicates RattleSignatureLeft RattleSignatureRight RattleIntegerFrame \
    RattleIntegerJoin RattleEncodingScript RattleEncodingFlags RattleEncodingConsensus \
    RattleEncodingProcessor RattleIntegerChecks RattleEncodingEntry RattleEncodingNil \
    RattleEncodingInput RattleEncodingResult RattleEncodingCaller RattleEncodingLength \
    RattleEncodingObserved RattleEncodingChecks RattleEncodingContinuation \
    RattleEncodingPair RattleEncodingSelected RattleReturnBlock RattleSignatureBox \
    RattleBoxObserved RattleEncodingRequest RattleErrorReturn RattleBoxReply \
    RattleBoxChecks RattleBoxPhysical RattleFirstCall RattleClassifiedLink \
    RattleClassifiedRequest RattleEncodingService RattleEncodingServicePair \
    RattleEncodingServiceSelected RattlePublicError RattlePublicEncoding \
    RattlePublicSelected RattlePublicChecks \
    RattleThreadReturn RattleVerifyPops RattleVerifyRetire RattleVerifyChanges \
    RattleVerifyReady RattleReleaseRequest RattleReleaseChain RattleReleaseService \
    RattleVerifyDelete RattleVerifyItems RattleVerifyNull \
    RattleVerifyDecision RattleVerifyFailure RattleVerifyChecker RattleVerifyPair \
    RattleVerifyReached RattleVerifyStatus RattleVerifyObserved RattleVerifySelected \
    RattleReleaseCycles RattleReleaseSelected \
    RattleCheckSigSave RattleEmptySignature RattleKeyReturn RattleKeyEncoding \
    RattleEmptyCall RattleEmptyRoundTrip RattleEmptyResult RattleEmptyStore \
    RattleEmptyResume RattleEmptyObserved RattleEmptyCycles RattleOpcodeReturn \
    RattleOpcodeStep RattleEmptyExecute RattleEmptySelected RattleEmptyChanges \
    RattleZeroPushCall RattleZeroPushObserved RattleZeroPushRoundTrip \
    RattleZeroPushResume RattleZeroPushCycles RattleZeroPushExecute \
    RattleZeroPushSelected RattleZeroMiddle RattleZeroRetired RattleZeroSelected \
    RattleTruncatedBranch RattleTruncatedRetire RattleTruncatedObserved \
    RattleTruncatedSelected RattleTruncatedChanges RattleTruncatedStore \
    RattleTruncatedStoreStep RattleTruncatedEvalExit RattleTruncatedEvalBranch \
    RattleTruncatedEvalRetire RattleTruncatedEvalObserved \
    RattleTruncatedEvalSelected RattleTruncatedEvalChanges \
    RattleFullTruncated RattleFullTruncatedFour \
    RattleSuffixRequest RattleSuffixDispatch RattleSuffixService RattleSuffixCycles \
    RattleSuffixSelected RattleSuffixFour RattleSuffixChanges; do
    lean -j1 -DwarningAsError=true -R "$here" -o "$work/$name.olean" "$here/$name.lean"
    echo "Checked $name."
done
echo "Checked x86 finality, btcd encoding and Core returns including truncated pushes."
