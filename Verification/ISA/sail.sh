#!/usr/bin/env bash
# Build the pinned Sail model without touching the caller's xv6iris checkout.
set -euo pipefail
repo=${1:?Pass an xv6iris checkout containing the pinned lean branch commit.}
rev=5cb9df992c45829f6210b3e4176962d7b7a4c408
work=$(mktemp -d "${TMPDIR:-/tmp}/btclean-sail.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
git -C "$repo" archive "$rev" model/Lean_RV64D vendor/lean-sail model/LICENCE LICENSE |
    tar -xf - -C "$work"

# Lean 4.34 parses bare assert in do notation as a language construct. Qualify
# the same Sail operation. Give the dependent choice bound its explicit Nat type.
python3 - "$work" <<'PY'
from pathlib import Path
import re
import sys

root = Path(sys.argv[1])
lib = root / "vendor/lean-sail/Sail/ArchSemSequential.lean"
s = lib.read_text()
old = ".inr choice => if h : (0 : Nat) < choice then pure (⟨0, h⟩ : Fin choice)"
new = ".inr choice => let n : Nat := choice; if h : (0 : Nat) < n then pure (⟨0, h⟩ : Fin n)"
if s.count(old) != 1:
    raise SystemExit("unexpected choice interpreter")
lib.write_text(s.replace(old, new))

count = 0
for file in (root / "model/Lean_RV64D/LeanRV64D").glob("*.lean"):
    text, n = re.subn(r"^([ \t]+(?:then )?)assert ", r"\1LeanRV64D.assert ",
                      file.read_text(), flags=re.M)
    if n:
        file.write_text(text)
        count += n
if count != 609:
    raise SystemExit(f"unexpected Sail assertion count {count}")
PY

cd "$(dirname "$0")/../.."
toolchain=$(cat lean-toolchain)
model="$work/model/Lean_RV64D"
sail="$work/vendor/lean-sail"
(cd "$model" && lake "+$toolchain" build LeanRV64D)
lake build Tests.AxiomAudit
export LEAN_PATH="$work:$model/.lake/build/lib/lean:$sail/.lake/build/lib/lean"
lake env lean -j1 -M3500 -R Verification/ISA -o "$work/SailAcquireDecode.olean" \
    Verification/ISA/SailAcquireDecode.lean
lake env lean -R Verification/ISA -o "$work/SailCheck.olean" Verification/ISA/SailCheck.lean
lake env lean -R Verification/ISA -o "$work/SailTrace.olean" Verification/ISA/SailTrace.lean
# The dispatcher certificate checks all decodable halfwords in the linked symbol.
for name in SailExecuteText SailExecuteLayout SailExecuteLoaded SailExecuteCalls \
    SailExecuteStart SailExecute SailExecuteLimit SailExecuteRAM SailExecuteExample \
    SailExecuteExtension SailExecuteConstructor SailExecuteReturnCall \
    SailExecuteDepth SailExecuteDepthReturn SailExecuteOverLimit \
    SailExecuteReturnText SailExecuteReturnLoaded SailExecuteReturnDrop \
    SailExecuteReturnReply SailExecuteReturnTail SailExecuteReturn SailExecuteReturnExample \
    SailExecuteSequenceRAM SailExecuteSequence \
    SailExecuteSplitConstructor SailExecuteSplitReturn SailExecuteSplitRAM \
    SailExecuteSplitPath SailExecuteSplit SailExecuteDupText SailExecuteDupLoaded \
    SailExecuteDupRAM SailExecuteDupPath SailExecuteDup \
    SailExecuteKeyRAM SailExecuteKeyConstructor SailExecuteKeyDup \
    SailExecuteKeyDispatch SailExecuteKeyPaired SailExecuteKeyLift \
    SailExecuteKeyClient SailExecuteKeySpend SailExecuteKeyExamples \
    SailLoadedKeep SailExecuteKeyHashText SailExecuteKeyHashRequest \
    SailExecuteKeyHashPair SailExecuteKeyHashSource SailExecuteKeyHashGrant \
    SailExecuteKeyHashAt SailExecuteKeyHashSpend SailExecuteKeyHashExamples \
    SailOneImage SailExecuteKeyShaText SailExecuteKeyShaCall \
    SailExecuteKeyShaSpend SailExecuteKeyShaCopy SailExecuteKeyShaReply \
    SailExecuteKeyShaWrite SailExecuteKeyShaAt SailExecuteKeyShaThrough \
    SailExecuteKeyShaExamples \
    SailExecuteKeyRipemdSum SailExecuteKeyRipemdExit SailExecuteKeyRipemdReturn \
    SailExecuteKeyRipemdPlace SailExecuteKeyRipemdOrigin SailExecuteKeyRipemdLeave \
    SailExecuteKeyRipemdStep SailExecuteKeyRipemdResult SailExecuteKeyRipemdThrough \
    SailExecuteKeyRipemdClient SailExecuteKeyRipemdWitness SailExecuteKeyRipemdExamples \
    SailExecuteKeyLiteralContext SailExecuteKeyLiteralAdvance SailExecuteKeyLiteralReady \
    SailExecuteKeyLiteralPush SailExecuteKeyLiteralHandler SailExecuteKeyLiteralDispatch \
    SailExecuteKeyLiteralPath SailExecuteKeyLiteralView SailExecuteKeyLiteralThrough \
    SailExecuteKeyLiteralExamples \
    SailExecuteKeyCompareText SailExecuteKeyCompareAccess SailExecuteKeyComparePop \
    SailExecuteKeyCompareFirst SailExecuteKeyCompareSecond SailExecuteKeyCompareResult \
    SailExecuteKeyCompareView SailExecuteKeyCompareThrough SailExecuteKeyCompareWitness \
    SailExecuteKeyCompareExamples \
    SailExecuteKeyBooleanText SailExecuteKeyBooleanAccess SailExecuteKeyBooleanGrant \
    SailExecuteKeyBooleanReady SailExecuteKeyBooleanStore SailExecuteKeyBooleanPlace \
    SailExecuteKeyBooleanCall SailExecuteKeyBooleanInput SailExecuteKeyBooleanPop \
    SailExecuteKeyBooleanDecision SailExecuteKeyBooleanView SailExecuteKeyBooleanThrough \
    SailExecuteKeyBooleanWitness SailExecuteKeyBooleanExamples \
    SailExecuteKeyVerifyExit SailExecuteKeyVerifyConcat SailExecuteKeyVerifyString \
    SailExecuteKeyVerifyBox SailExecuteKeyVerifyCopy SailExecuteKeyVerifyFailure \
    SailExecuteKeyVerifyReplies SailExecuteKeyVerifyFlow SailExecuteKeyVerifyOutcome \
    SailExecuteKeyVerifyCaller SailExecuteKeyVerifyDispatch SailExecuteKeyVerifyReject \
    SailExecuteKeyVerifyThrough SailExecuteKeyVerifyWitness SailExecuteKeyVerifyMemory \
    SailExecuteKeyVerifyPublic SailExecuteKeyVerifyRun SailExecuteKeyVerifyReadback \
    SailExecuteKeyVerifyAgreement SailExecuteKeyVerifyExamples \
    SailExecuteKeyCheckReady SailExecuteKeyCheckDispatch SailExecuteKeyCheckPath \
    SailExecuteKeyCheckView SailExecuteKeyCheckThrough SailExecuteKeyCheckWitness \
    SailExecuteKeyCheckExamples \
    SailExecuteKeyOperandText SailExecuteKeyOperandAccess SailExecuteKeyOperandPop \
    SailExecuteKeyOperandKey SailExecuteKeyOperandSignature SailExecuteKeyOperandLegacy \
    SailExecuteKeyOperandClear SailExecuteKeyOperandCall SailExecuteKeyOperandPath \
    SailExecuteKeyOperandView SailExecuteKeyOperandThrough SailExecuteKeyOperandExamples \
    SailExecuteKeyParseReceiver SailExecuteKeyParseText SailExecuteKeyParseCalls \
    SailExecuteKeyParseEntry SailExecuteKeyParseMethod SailExecuteKeyParseEncoding \
    SailExecuteKeyParseSelected SailExecuteKeyParseHelpers SailExecuteKeyParseReturn \
    SailExecuteKeyParsePolicy SailExecuteKeyParsePath SailExecuteKeyParseView \
    SailExecuteKeyParseThrough SailExecuteKeyParseExamples \
    SailExecuteKeyReplyBranch SailExecuteKeyReplySplit SailExecuteKeyReplyReturn \
    SailExecuteKeyReplyResume SailExecuteKeyReplyView SailExecuteKeyReplyThrough \
    SailExecuteKeyReplyWitness SailExecuteKeyReplyWords SailExecuteKeyReplyExamples \
    SailExecuteKeyBuildSelect SailExecuteKeyBuildRecord SailExecuteKeyBuildClear \
    SailExecuteKeyBuildPublish SailExecuteKeyBuildReturn SailExecuteKeyBuildPath \
    SailExecuteKeyBuildPayload SailExecuteKeyBuildView SailExecuteKeyBuildThrough \
    SailExecuteKeyBuildWitness SailExecuteKeyBuildExamples \
    SailExecuteKeyRouteText SailExecuteKeyRouteCopy SailExecuteKeyRouteSend \
    SailExecuteKeyRoutePath SailExecuteKeyRouteReceiver SailExecuteKeyRouteView \
    SailExecuteKeyRouteThrough SailExecuteKeyRouteWitness SailExecuteKeyRouteExamples \
    SailExecuteKeyIssueCall SailExecuteKeyIssueSkip SailExecuteKeyIssuePath \
    SailExecuteKeyIssueReplies SailExecuteKeyIssueThrough SailExecuteKeyIssueWitness \
    SailExecuteKeyIssueAgreement SailExecuteKeyIssueExamples; do
    lake env lean -j1 -M7650 -R Verification/ISA -o "$work/$name.olean" \
        "Verification/ISA/$name.lean"
done
lake env lean -j1 -M3500 -R Verification/ISA Verification/ISA/SailExecuteAudit.lean
lake env lean -j1 -M3500 -R Verification/ISA Verification/ISA/SailExecuteSplitAudit.lean
lake env lean -j1 -M3500 -R Verification/ISA Verification/ISA/SailExecuteDupAudit.lean
lake env lean -j1 -M3500 -R Verification/ISA Verification/ISA/SailExecuteKeyAudit.lean
lake env lean -j1 -M3500 -R Verification/ISA Verification/ISA/SailExecuteKeyHashAudit.lean
lake env lean -j1 -M3500 -R Verification/ISA Verification/ISA/SailExecuteKeyShaAudit.lean
lake env lean -j1 -M3500 -R Verification/ISA Verification/ISA/SailExecuteKeyRipemdAudit.lean
lake env lean -j1 -M3500 -R Verification/ISA Verification/ISA/SailExecuteKeyLiteralAudit.lean
lake env lean -j1 -M3500 -R Verification/ISA Verification/ISA/SailExecuteKeyCompareAudit.lean
lake env lean -j1 -M3500 -R Verification/ISA Verification/ISA/SailExecuteKeyBooleanAudit.lean
lake env lean -j1 -M3500 -R Verification/ISA Verification/ISA/SailExecuteKeyVerifyAudit.lean
lake env lean -j1 -M3500 -R Verification/ISA Verification/ISA/SailExecuteKeyCheckAudit.lean
lake env lean -j1 -M3500 -R Verification/ISA Verification/ISA/SailExecuteKeyOperandAudit.lean
lake env lean -j1 -M3500 -R Verification/ISA Verification/ISA/SailExecuteKeyParseAudit.lean
lake env lean -j1 -M3500 -R Verification/ISA Verification/ISA/SailExecuteKeyReplyAudit.lean
lake env lean -j1 -M3500 -R Verification/ISA Verification/ISA/SailExecuteKeyBuildAudit.lean
lake env lean -j1 -M3500 -R Verification/ISA Verification/ISA/SailExecuteKeyRouteAudit.lean
lake env lean -j1 -M3500 -R Verification/ISA Verification/ISA/SailExecuteKeyIssueAudit.lean
for name in SailVerifySequenceText SailVerifyZeroReader SailVerifyZeroFirst \
    SailVerifySequenceReply SailVerifySequencePath \
    SailVerifySequenceCalls SailVerifyTruncatedFills SailVerifySequenceLoop SailVerifySequenceReturn \
    SailVerifySequence SailVerifySequenceJoint SailVerifySplitCalls SailVerifySplit \
    SailVerifySplitInitial SailVerifySplitJoint SailVerifyDupCalls SailVerifyDup \
    SailVerifyDupJoint; do
    lake env lean -j1 -M7650 -R Verification/ISA -o "$work/$name.olean" \
        "Verification/ISA/$name.lean"
done
lake env lean -j1 -M3500 -R Verification/ISA Verification/ISA/SailVerifySequenceAudit.lean
lake env lean -j1 -M3500 -R Verification/ISA Verification/ISA/SailVerifySplitAudit.lean
lake env lean -j1 -M3500 -R Verification/ISA Verification/ISA/SailVerifyDupAudit.lean
for name in SailVerifyKeyHashDup SailVerifyKeyHashEnter SailVerifyKeyHashFill \
    SailVerifyKeyHashWrite SailVerifyKeyHash; do
    lake env lean -j1 -M3500 -R Verification/ISA -o "$work/$name.olean" \
        "Verification/ISA/$name.lean"
done
lake env lean -j1 -M3500 -R Verification/ISA Verification/ISA/SailVerifyKeyHashAudit.lean
for name in SailVerifyTruncated SailVerifyFullTruncated SailVerifyFullBoundary \
    SailVerifySuffix SailVerifySuffixFour SailVerifySuffixBoundary; do
    lake env lean -j1 -M7650 -R Verification/ISA -o "$work/$name.olean" \
        "Verification/ISA/$name.lean"
done
lake env lean -j1 -M3500 -R Verification/ISA Verification/ISA/SailVerifyTruncatedAudit.lean
lake env lean -j1 -M3500 -R Verification/ISA Verification/ISA/SailVerifyFullTruncatedAudit.lean
lake env lean -j1 -M3500 -R Verification/ISA Verification/ISA/SailVerifySuffixAudit.lean
echo "Paired the selected first-read failure and checked both full-size boundary transactions."
echo "Paired the RV64 Core rejection after 1 to 1,000 nonempty pushes and checked the 10,000-byte example."
echo "Paired the RV64 VerifyScript caller through the copied key's SHA-256 Write request."
for name in SailVerifyKeyHashFrame SailVerifyKeyHashMethods SailVerifyKeyHashReturned \
    SailVerifyKeyHashStack SailVerifyKeyHashCompare SailVerifyKeyHashOperands \
    SailVerifyKeyHashEquality SailVerifyKeyHashMatch; do
    lake env lean -j1 -M3500 -R Verification/ISA -o "$work/$name.olean" \
        "Verification/ISA/$name.lean"
done
lake env lean -j1 -M3500 -R Verification/ISA Verification/ISA/SailVerifyKeyHashCompareAudit.lean
echo "Paired the RV64 hash caller through both comparison releases."
for name in SailVerifyKeyHashDecision SailVerifyKeyHashReturn SailVerifyKeyHashReject \
    SailVerifyKeyHashRejectExample; do
    lake env lean -j1 -M3500 -R Verification/ISA -o "$work/$name.olean" \
        "Verification/ISA/$name.lean"
done
lake env lean -j1 -M3500 -R Verification/ISA Verification/ISA/SailVerifyKeyHashRejectAudit.lean
echo "Paired the RV64 EQUALVERIFY mismatch through both checked returns."
for name in SailVerifyKeyHashPositive SailVerifyKeyHashHandler SailVerifyKeyHashSignature \
    SailVerifyKeyHashSignatureExample; do
    lake env lean -j1 -M3500 -R Verification/ISA -o "$work/$name.olean" \
        "Verification/ISA/$name.lean"
done
lake env lean -j1 -M3500 -R Verification/ISA Verification/ISA/SailVerifyKeyHashSignatureAudit.lean
echo "Paired the RV64 comparison through the CHECKSIG helper call."
for name in SailVerifyKeyHashService SailVerifyKeyHashPath SailVerifyKeyHashInsert \
    SailVerifyKeyHashGrowth SailVerifyKeyHashBuilder SailVerifyKeyHashScan \
    SailVerifyKeyHashDispatch SailVerifyKeyHashChecker SailVerifyKeyHashCheckerExample; do
    lake env lean -j1 -M3500 -R Verification/ISA -o "$work/$name.olean" \
        "Verification/ISA/$name.lean"
done
lake env lean -j1 -M3500 -R Verification/ISA Verification/ISA/SailVerifyKeyHashCheckerAudit.lean
echo "Paired the RV64 script builder and deletion through the ECDSA checker call."
for name in SailVerifyKeyHashCopy SailVerifyKeyHashHashSite SailVerifyKeyHashSelected \
    SailVerifyKeyHashEnding SailVerifyKeyHashConstant SailVerifyKeyHashSingle \
    SailVerifyKeyHashSingleExample; do
    lake env lean -j1 -M3500 -R Verification/ISA -o "$work/$name.olean" \
        "Verification/ISA/$name.lean"
done
lake env lean -j1 -M3500 -R Verification/ISA Verification/ISA/SailVerifyKeyHashSingleAudit.lean
echo "Paired the RV64 checker through the missing-output SINGLE return."
for name in SailVerifyKeyHashParserFrame SailVerifyKeyHashScalars SailVerifyKeyHashPublicKey \
    SailVerifyKeyHashParsePair SailVerifyKeyHashNormalize SailVerifyKeyHashVerified \
    SailVerifyKeyHashPublish SailVerifyKeyHashThroughResult SailVerifyKeyHashResultTrace \
    SailVerifyKeyHashResultCall; do
    lake env lean -j1 -M3500 -R Verification/ISA -o "$work/$name.olean" \
        "Verification/ISA/$name.lean"
done
lake env lean -j1 -M3500 -R Verification/ISA Verification/ISA/SailVerifyKeyHashResultAudit.lean
echo "Paired the RV64 verifier through the CHECKSIG result byte."
for name in SailVerifyKeyHashDepth SailVerifyKeyHashExit SailVerifyKeyHashPublic \
    SailVerifyKeyHashWitness SailVerifyKeyHashPublicCases SailVerifyKeyHashPublicExample; do
    lake env lean -j1 -M3500 -R Verification/ISA -o "$work/$name.olean" \
        "Verification/ISA/$name.lean"
done
lake env lean -j1 -M3500 -R Verification/ISA Verification/ISA/SailVerifyKeyHashPublicAudit.lean
echo "Paired both RV64 SINGLE signature results through the public return."
for name in SailVerifyKeyHashWriterImages SailVerifyKeyHashWriterService \
    SailVerifyKeyHashWriterPath SailVerifyKeyHashWriterThrough SailVerifyKeyHashWriterCompact \
    SailVerifyKeyHashWriterChosen SailVerifyKeyHashWriterOther SailVerifyKeyHashWriterInputs \
    SailVerifyKeyHashWriterPrefix SailVerifyKeyHashWriterStart SailVerifyKeyHashWriterOrigin \
    SailVerifyKeyHashWriterEnter SailVerifyKeyHashWriterWitness; do
    lake env lean -j1 -M3500 -R Verification/ISA -o "$work/$name.olean" \
        "Verification/ISA/$name.lean"
done
lake env lean -j1 -M3500 -R Verification/ISA Verification/ISA/SailVerifyKeyHashWriterInputAudit.lean
echo "Paired the RV64 regular writer through the effective input vector."
for name in SailVerifyKeyHashWriterOutput SailVerifyKeyHashWriterBlank \
    SailVerifyKeyHashWriterOutputRows SailVerifyKeyHashWriterOutputs \
    SailVerifyKeyHashWriterTrailer SailVerifyKeyHashWriterMessage \
    SailVerifyKeyHashWriterMessageWitness; do
    lake env lean -j1 -M3500 -R Verification/ISA -o "$work/$name.olean" \
        "Verification/ISA/$name.lean"
done
lake env lean -j1 -M3500 -R Verification/ISA Verification/ISA/SailVerifyKeyHashWriterOutputAudit.lean
echo "Paired the RV64 regular writer through both vectors and the method."
for name in SailVerifyKeyHashWriterDigest SailVerifyKeyHashWriterHash \
    SailVerifyKeyHashWriterHashWitness; do
    lake env lean -j1 -M3500 -R Verification/ISA -o "$work/$name.olean" \
        "Verification/ISA/$name.lean"
done
lake env lean -j1 -M3500 -R Verification/ISA Verification/ISA/SailVerifyKeyHashWriterHashAudit.lean
echo "Paired the RV64 regular signing digest through the checker resume."
for name in SailVerifyKeyHashWriterPublish SailVerifyKeyHashWriterResume \
    SailVerifyKeyHashWriterPublic SailVerifyKeyHashWriterArrival \
    SailVerifyKeyHashWriterPublicWitness SailVerifyKeyHashWriterCases \
    SailVerifyKeyHashWriterExamples; do
    lake env lean -j1 -M3500 -R Verification/ISA -o "$work/$name.olean" \
        "Verification/ISA/$name.lean"
done
lake env lean -j1 -M3500 -R Verification/ISA Verification/ISA/SailVerifyKeyHashWriterPublicAudit.lean
echo "Paired the RV64 regular signature results through the public return."
for name in SailVerifyKeyHashParserMove SailVerifyKeyHashParserRoute \
    SailVerifyKeyHashParserSlots SailVerifyKeyHashParserCompact \
    SailVerifyKeyHashParserCalls SailVerifyKeyHashParserParsed \
    SailVerifyKeyHashParserVerified; do
    lake env lean -j1 -M3500 -R Verification/ISA -o "$work/$name.olean" \
        "Verification/ISA/$name.lean"
done
lake env lean -j1 -M3500 -R Verification/ISA Verification/ISA/SailVerifyKeyHashParserCallsAudit.lean
echo "Paired the RV64 lax DER path through the verifier return."
for name in SailVerifyKeyHashParserReady SailVerifyKeyHashParserSingle \
    SailVerifyKeyHashParserExceptional SailVerifyKeyHashParserBranches \
    SailVerifyKeyHashParserBranchWitness SailVerifyKeyHashParserAccepted \
    SailVerifyKeyHashParserPublic SailVerifyKeyHashParserPublicWitness; do
    lake env lean -j1 -M3500 -R Verification/ISA -o "$work/$name.olean" \
        "Verification/ISA/$name.lean"
done
lake env lean -j1 -M3500 -R Verification/ISA Verification/ISA/SailVerifyKeyHashParserPublicAudit.lean
echo "Paired the RV64 parsed signatures through the public caller."
for name in SailVerifyKeyHashParserFailure SailVerifyKeyHashParserRejected \
    SailVerifyKeyHashParserRejectWitness SailVerifyKeyHashParserOutcome \
    SailVerifyKeyHashParserExecution; do
    lake env lean -j1 -M3500 -R Verification/ISA -o "$work/$name.olean" \
        "Verification/ISA/$name.lean"
done
lake env lean -j1 -M3500 -R Verification/ISA Verification/ISA/SailVerifyKeyHashParserRejectAudit.lean
echo "Paired both RV64 parse failures through the public caller."
for name in SailVerifyKeyHashParserCases SailVerifyKeyHashParserExamples; do
    lake env lean -j1 -M3500 -R Verification/ISA -o "$work/$name.olean" \
        "Verification/ISA/$name.lean"
done
lake env lean -j1 -M3500 -R Verification/ISA Verification/ISA/SailVerifyKeyHashParserExamplesAudit.lean
echo "Paired the RV64 long signatures through the public caller."
lake env lean -R Verification/ISA Verification/ISA/SailFinality.lean
lake env lean -R Verification/ISA -o "$work/SailScript.olean" Verification/ISA/SailScript.lean
lake env lean -R Verification/ISA Verification/ISA/SailParserExample.lean
lake env lean -R Verification/ISA Verification/ISA/SailScan.lean
lake env lean -R Verification/ISA -o "$work/SailError.olean" Verification/ISA/SailError.lean
lake env lean -R Verification/ISA Verification/ISA/SailScanError.lean
lake env lean -R Verification/ISA Verification/ISA/SailParseError.lean
lake env lean -R Verification/ISA Verification/ISA/SailPushOnly.lean
lake env lean -R Verification/ISA Verification/ISA/SailSigOps.lean
echo "Sail $rev matched 835 RV64 decodes and all four linker trampoline executions."
echo "Checked effects for 495 register/control and 340 ordinary memory instructions."
echo "Also matched the five instructions on the initialized C++ guard path."
echo "Matched the three executed instructions of the RV64 memset stub."
echo "Matched both word shifts in the RV64 Script number serializer."
echo "Matched all 15 instructions through the RV64 output count call, including MULW."
echo "Matched 34 RV64 instructions in mask setup, the disabled test and the selector."
echo "Checked paired RV64 finality returns for both Go layouts and Core."
echo "Checked the RV64 Execute loop through the last push and first excess push."
echo "Checked the paired constructor and public Execute returns at both depth branches."
echo "Checked the selected input and paired btcd returns through the first excess push."
echo "Checked all four push verdicts with both RV64 returns paired to Sail."
echo "Checked both paired RV64 returns and all four verdicts for one push per script."
echo "Checked both paired RV64 returns and all four verdicts for a push followed by OP_DUP."
echo "Read both concrete stack entries and the nil Go error on the paired two-push return."
echo "Checked paired RV64 GetScriptOp, GetSigOpCount and stopped or successful Next returns."
echo "Checked paired RV64 complete parses, both concrete constructor calls and scanner hits or exhaustion."
echo "Checked paired RV64 malformed Next, scanner and parser returns around both Go error responses."
echo "Checked paired RV64 IsPushOnlyScript returns on direct and failed reads."
