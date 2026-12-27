// Command isa binds the Lean images and Script symbol inventory to four pinned ELFs.
package main

import (
	"bytes"
	"crypto/sha256"
	"debug/elf"
	"encoding/binary"
	"flag"
	"fmt"
	"hash/crc32"
	"log"
	"os"
	"path/filepath"
	"strings"
)

type target struct {
	name, path          string
	machine             elf.Machine
	digest, debugDigest string
}

var targets = []target{
	{"btcdRV64", "btcd-riscv64", elf.EM_RISCV,
		"5f08d32a3528a30e10b483182bd11d31a923b8e355bdc146d1373aedfd0c575e", ""},
	{"btcdAMD64", "btcd-amd64", elf.EM_X86_64,
		"f38feea639256b2bed6c406afcf9d8593f1248345422daac2d7e7a78cd20bb69", ""},
	{"coreRV64", "core28/riscv64/bitcoind", elf.EM_RISCV,
		"29c882cb550c35c8a4844450e09f6d39a4c05a7644c40946bac517ad4b26d464",
		"c538eee1e0036ca2f2052e3d674038a544f7ed2b0f661d56a3ceb7545ace4ab5"},
	{"coreAMD64", "core28/x86_64/bitcoind", elf.EM_X86_64,
		"5d71700bdb7287a9f1cf524c5841be70f76d184648dc19d9c19cf3f2d71130d5",
		"72bed4a6643b01b9c72bed985e12281056ca3d68edcd4fa3a4f0c31b0d857c6b"},
}

const script = "github.com/btcsuite/btcd/txscript/v2."
const wire = "github.com/btcsuite/btcd/wire/v2."
const chainhash = "github.com/btcsuite/btcd/chainhash/v2."
const doubleHashRaw = chainhash + "DoubleHashRaw"
const precomputedTags = chainhash + "precomputedTags"
const zeroValue = "runtime.zeroVal"
const btcecSchnorr = "github.com/btcsuite/btcd/btcec/v2/schnorr."
const shaDigest = "crypto/internal/fips140/sha256."
const hashITab = "go:itab.*" + shaDigest + "Digest,hash.Hash"
const writerITab = "go:itab.*bytes.Buffer,io.Writer"
const writerAssert = "github.com/btcsuite/btcd/chainhash/v2..typeAssert.0"
const littleEndianITab = "go:itab.encoding/binary.littleEndian,encoding/binary.ByteOrder"
const binarySerializer = wire + "binarySerializer"
const zeroBase = "runtime.zerobase"
const emptyAssertCache = "runtime.emptyTypeAssertCache"
const scriptCrypto = "github.com/btcsuite/btcd/txscript/v2/internal/scriptcrypto."
const ripemdDigest = "golang.org/x/crypto/ripemd160.(*digest)."
const errorITab = "go:itab." + script + "Error,error"

var btcdSymbols = []string{
	"github.com/btcsuite/btcd/blockchain.IsFinalizedTransaction",
	script + "ScriptHasOpSuccess", script + "(*ScriptTokenizer).Next",
	script + "IsPushOnlyScript",
	script + "NewEngine", script + "(*Engine).Execute", script + "(*Engine).execute",
	script + "(*Engine).Step", script + "(*Engine).executeOpcode",
	script + "(*Engine).dispatchOpcode", script + "(*Engine).verifyWitnessProgram",
	script + "(*Engine).buildWitnessProgram", script + "IsWitnessProgram",
	script + "ExtractWitnessProgramInfo",
	script + "checkScriptParses", script + "(*Engine).CheckErrorCondition",
	script + "(*stack).PushInt", script + "(*stack).PopBool",
	script + "(*stack).DropN", script + "(*stack).nipN", script + "(*stack).DupN",
	script + "opcodeEqualVerify", script + "opcodeEqual", script + "abstractVerify",
	script + "opcodeCheckSig", script + "(*Engine).checkPubKeyEncoding",
	script + "newBaseSigVerifier", script + "(*sigVerifier).Verify",
	script + "parseBaseSigVerifier",
	script + "parseBaseSigAndPubkey",
	script + "(*Engine).checkSignatureEncoding",
	scriptCrypto + "ECDSAPubKeyParses",
	scriptCrypto + "ECDSASignatureParses",
	script + "(*baseSigVerifier).Verify",
	script + "removeSignature", script + "pushEncoding",
	script + "findAndDelete", script + "scriptOpEnd",
	script + "calcSignatureHash", script + "checkSignature", "runtime.memmove",
	script + "verifySigCheck", scriptCrypto + "ECDSAVerify",
	script + "removeOpcodeRaw", script + "shallowCopyTx",
	script + "calcSignatureHash.func1", doubleHashRaw,
	shaDigest + "(*Digest).Reset", shaDigest + "(*Digest).Sum", shaDigest + "(*Digest).Write",
	"runtime.typeAssert", hashITab, writerITab, writerAssert, emptyAssertCache,
	wire + "(*MsgTx).BtcEncode", wire + "(*MsgTx).BtcEncode.deferwrap1",
	wire + "(*MsgTx).btcEncode", wire + "binaryFreeList.Return",
	"runtime.selectnbrecv", "runtime.selectnbsend", binarySerializer,
	"encoding/binary.Write", littleEndianITab, zeroBase,
	"encoding/binary.intDataSize", "encoding/binary.encodeFast",
	"encoding/binary.(*littleEndian).PutUint32", "encoding/binary.(*littleEndian).PutUint64",
	wire + "writeOutPointBuf", wire + "writeTxInBuf", wire + "WriteTxOutBuf",
	wire + "WriteVarIntBuf", wire + "WriteVarBytesBuf",
	errECDSAParse, errorStringITab, "errors.As",
	"runtime.memequal", "runtime.concatstring2",
	script + "opcodeHash160", scriptCrypto + "Hash160", scriptCrypto + "Ripemd160",
	"crypto/sha256.Sum256", ripemdDigest + "Write", ripemdDigest + "Sum",
	"runtime.newobject", "runtime.makeslice",
	script + "opcodeArray", script + "successOpcodes", script + "opcodeArrayRef",
	"runtime.writeBarrier", "runtime.gcWriteBarrier2", "runtime.gcWriteBarrier3",
	"gcWriteBarrier", "runtime.wbBufFlush.abi0",
	"runtime.concatstring4", "runtime.convT", errorITab,
	"runtime.morestack_noctxt.abi0", "runtime.morestack.abi0",
}

// Each entry names a linked function and the suffix of its Lean image.
type image struct{ symbol, suffix string }

const bufferWrite = "bytes.(*Buffer).Write"
const growSlice = "runtime.growslice"

// The Taproot sighash writes its message to a bytes.Buffer. It reads the
// tag and its two static errors from writable package variables. The leaf
// commitment check reads three more tags and two more errors the same way.
const (
	bufferWriteByte  = "bytes.(*Buffer).WriteByte"
	bufferBytes      = "bytes.(*Buffer).Bytes"
	taprootAssert    = script + ".typeAssert.0"
	tapSighashTag    = "github.com/btcsuite/btcd/chainhash/v2.TagTapSighash"
	tapSighashText   = "github.com/btcsuite/btcd/chainhash/v2..gobytes.4"
	tapLeafTag       = "github.com/btcsuite/btcd/chainhash/v2.TagTapLeaf"
	tapLeafText      = "github.com/btcsuite/btcd/chainhash/v2..gobytes.5"
	tapBranchTag     = "github.com/btcsuite/btcd/chainhash/v2.TagTapBranch"
	tapBranchText    = "github.com/btcsuite/btcd/chainhash/v2..gobytes.6"
	tapTweakTag      = "github.com/btcsuite/btcd/chainhash/v2.TagTapTweak"
	tapTweakText     = "github.com/btcsuite/btcd/chainhash/v2..gobytes.7"
	errSighashIndex  = script + "errSigHashInputIndex"
	errSighashType   = script + "errInvalidTaprootSigHashType"
	errSighashSingle = script + "errSigHashSingleNoOutput"
	errTweakRange    = scriptCrypto + "ErrTapTweakOutOfRange"
	errTweakInfinity = scriptCrypto + "ErrTapTweakInfinity"
)

// The linked name of a tag does not show which tag it is, so the extractor
// checks the length of each.
var tagSizes = map[string]int{
	tapSighashText: len("TapSighash"), tapLeafText: len("TapLeaf"),
	tapBranchText: len("TapBranch"), tapTweakText: len("TapTweak"),
}

// The version-zero signing path. The sighash callback reads the midstate
// record filled by newTxSigHashes and its three byte-stream helpers.
var segwitSymbols = []image{
	{script + "calcWitnessSignatureHashRaw", "WitnessSignatureHash"},
	{script + "calcWitnessSignatureHashRaw.func1", "WitnessSignatureHashFunc"},
	{script + "calcWitnessSignatureHashRaw.func1.1", "WitnessSingleOutputFunc"},
	{script + "newBaseSegwitSigVerifier", "NewBaseSegwitSigVerifier"},
	{script + "(*baseSigVerifier).verifySegwitV0", "VerifySegwitV0"},
	{script + "NewTxSigHashes", "NewTxSigHashes"},
	{script + "newTxSigHashes", "NewTxSigHashesBody"},
	{script + "fetchPrevOuts", "FetchPrevOuts"},
	{script + "calcHashPrevOuts", "HashPrevOuts"},
	{script + "calcHashSequence", "HashSequence"},
	{script + "calcHashOutputs", "HashOutputs"},
	{wire + "WriteVarBytes", "WriteVarBytes"},
	{wire + "WriteTxOut", "WriteTxOut"},
	{bufferWrite, "BufferWrite"},
}

// Taproot key and script paths, the BIP341 message and the BIP340 boundary.
var taprootSymbols = []image{
	{script + "calcHashInputAmounts", "HashInputAmounts"},
	{script + "calcHashInputScripts", "HashInputScripts"},
	{script + "calcTaprootSignatureHashRaw", "TaprootSignatureHash"},
	{script + "(*taprootSigHashOptions).writeDigestExtensions", "WriteDigestExtensions"},
	{script + "newTaprootSigVerifier", "NewTaprootSigVerifier"},
	{script + "parseTaprootSigAndPubKey", "ParseTaprootSigAndPubKey"},
	{script + "(*taprootSigVerifier).Verify", "TaprootSigVerifierVerify"},
	{script + "(*taprootSigVerifier).Verify.WithAnnex.func1", "KeyPathWithAnnex"},
	{script + "newBaseTapscriptSigVerifier", "NewBaseTapscriptSigVerifier"},
	{script + "(*sigVerifier).verifyTapscript", "VerifyTapscript"},
	{script + "(*sigVerifier).verifyTapscript.WithBaseTapscriptVersion.func1", "ScriptPathWithVersion"},
	{script + "(*sigVerifier).verifyTapscript.WithAnnex.func2", "ScriptPathWithAnnex"},
	{script + "verifyTaprootKeySpend", "VerifyTaprootKeySpend"},
	{script + "verifyTaprootLeafCommitmentFields", "VerifyTaprootLeafCommitment"},
	{script + "tapscriptRootHash", "TapscriptRootHash"},
	{script + "tapLeafHash", "TapLeafHash"},
	{script + "tapBranchHash", "TapBranchHash"},
	{script + "parseControlBlockFields", "ParseControlBlockFields"},
	{"internal/bytealg.Compare", "BytesCompare"},
	{"runtime.ifaceeq", "InterfaceEqual"},
	{"github.com/btcsuite/btcd/chainhash/v2.TaggedHash", "TaggedHash"},
	{"github.com/btcsuite/btcd/chainhash/v2.HashB", "HashB"},
	{bufferWriteByte, "BufferWriteByte"},
	{bufferBytes, "BufferBytes"},
	{wire + "WriteOutPoint", "WriteOutPoint"},
	{taprootAssert, "TaprootWriterAssert"},
	{tapSighashTag, "TapSighashTag"},
	{tapSighashText, "TapSighashText"},
	{tapLeafTag, "TapLeafTag"},
	{tapLeafText, "TapLeafText"},
	{tapBranchTag, "TapBranchTag"},
	{tapBranchText, "TapBranchText"},
	{tapTweakTag, "TapTweakTag"},
	{tapTweakText, "TapTweakText"},
	{errTweakRange, "ErrTweakRange"},
	{errTweakInfinity, "ErrTweakInfinity"},
	{errSighashIndex, "ErrSighashIndex"},
	{errSighashType, "ErrSighashType"},
	{errSighashSingle, "ErrSighashSingle"},
	{scriptCrypto + "SchnorrSignatureParse", "SchnorrSignatureParse"},
	{scriptCrypto + "SchnorrVerify", "SchnorrVerify"},
	{scriptCrypto + "TapTweakHash", "TapTweakHash"},
	{scriptCrypto + "TaprootOutputKey", "TaprootOutputKey"},
	{scriptCrypto + "taprootOutputKeyFromTweak", "TaprootOutputKeyFromTweak"},
	{btcecSchnorr + "ParsePubKey", "SchnorrParsePubKey"},
	{btcecSchnorr + "ParseSignature", "SchnorrParseSignature"},
	{btcecSchnorr + "(*Signature).Verify", "SchnorrSignatureVerify"},
	{btcecSchnorr + "schnorrVerify", "SchnorrVerifyBody"},
}

// Step copies the data stack around a P2SH locking script. A redeem
// script is appended to a two-entry slice, so it needs growslice.
var savedSymbols = []image{
	{script + "getStack", "GetStack"},
	{script + "setStack", "SetStack"},
	{growSlice, "GrowSlice"},
}

// opcodeCheckMultiSig reads both counts from the data stack and keeps
// each signature in a record of its own. The VERIFY forms of both
// signature checks call the check and then abstractVerify.
var multisigSymbols = []image{
	{script + "opcodeCheckMultiSig", "OpCheckMultiSig"},
	{script + "(*stack).PopInt", "StackPopInt"},
	{script + "MakeScriptNum", "MakeScriptNum"},
	{"runtime.gcWriteBarrier1", "GCWriteBarrier1"},
	{script + "opcodeCheckSigVerify", "OpCheckSigVerify"},
	{script + "opcodeCheckMultiSigVerify", "OpCheckMultiSigVerify"},
}

// WriteVarBytes, WriteTxOut and WriteOutPoint get a buffer of eight bytes and
// defer its return. The compiler wraps each deferred call in a function of its
// own.
var wireSymbols = []image{
	{wire + "WriteVarBytes.deferwrap1", "WriteVarBytesDefer"},
	{wire + "WriteTxOut.deferwrap1", "WriteTxOutDefer"},
	{wire + "WriteOutPoint.deferwrap1", "WriteOutPointDefer"},
}

// TaggedHash looks its tag up in the map precomputedTags and copies the result
// with Hash.SetBytes.
var tagSymbols = []image{
	{"runtime.mapaccess2_faststr", "MapAccess2FastStr"},
	{chainhash + "(*Hash).SetBytes", "HashSetBytes"},
	{precomputedTags, "PrecomputedTags"},
	{zeroValue, "ZeroValue"},
}

// calcHashInputAmounts passes each amount to binary.Write as an int64.
var amountSymbols = []image{
	{"encoding/binary.(*littleEndian).PutUint64", "PutUint64"},
	{"Int64Type", "Int64Type"},
	{"BinaryFastInt64", "BinaryFastInt64"},
	{"BinarySizeInt64", "BinarySizeInt64"},
}

// newTxSigHashes allocates its result, an object with eight hashes.
var sigHashesSymbols = []image{
	{"SigHashesType", "SigHashesType"},
}

// The methods Write and WriteByte of bytes.Buffer call grow. For a long message
// growSlice allocates the new slice.
var growSymbols = []image{
	{"bytes.(*Buffer).grow", "BufferGrow"},
	{"bytes.growSlice", "BufferGrowSlice"},
	{"bytes.growSlice.func1", "BufferGrowSliceDefer"},
	{"runtime.memclrNoHeapPointers", "MemClear"},
	{"runtime.gorecover", "GoRecover"},
}

// buildWitnessProgram reads the redeem script of a P2SH input from the last
// push of the unlocking script. It then checks that the unlocking script is the
// canonical push of that script.
var finalDataSymbols = []image{
	{script + "finalOpcodeData", "FinalOpcodeData"},
	{script + "canonicalDataPushScript", "CanonicalDataPush"},
}

// checkSignature calls the method of a signature cache when the engine has one.
// The method looks the check up and adds it after a successful verification.
var sigCacheSymbols = []image{
	{script + "(*SigCache).checkSignature", "SigCacheCheck"},
	{script + "(*SigCache).Exists", "SigCacheExists"},
	{script + "(*SigCache).Add", "SigCacheAdd"},
}

// Exists and Add take the lock of the cache and use its Go map. The compiler
// wraps the deferred release of the lock in a function of its own. The linker
// adds trampolines on RV64.
var sigCacheCallSymbols = []image{
	{script + "(*SigCache).Add.deferwrap1", "SigCacheAddDefer"},
	{"sync.runtime_SemacquireRWMutexR", "SemacquireRead"},
	{"sync.(*RWMutex).rUnlockSlow", "ReadUnlockSlow"},
	{"sync.(*RWMutex).Lock", "RWMutexLock"},
	{"sync.(*RWMutex).Unlock", "RWMutexUnlock"},
	{"runtime.mapaccess2", "MapAccess2"},
	{"runtime.mapIterStart", "MapIterStart"},
	{"runtime.mapdelete", "MapDelete"},
	{"runtime.mapassign", "MapAssign"},
	{"runtime.wbMove", "BarrierMove"},
}

// The RV64 trampolines to these functions.
var sigCacheTrampolines = []image{
	{"sync.runtime_SemacquireRWMutexR-tramp0", "SemacquireReadTrampoline"},
	{"sync.(*RWMutex).rUnlockSlow-tramp0", "ReadUnlockSlowTrampoline"},
	{"sync.(*RWMutex).Lock-tramp0", "RWMutexLockTrampoline"},
	{"sync.(*RWMutex).Unlock-tramp0", "RWMutexUnlockTrampoline"},
	{"runtime.mapdelete-tramp0", "MapDeleteTrampoline"},
	{"runtime.mapaccess2-tramp1", "MapAccess2Trampoline"},
	{"runtime.mapIterStart-tramp1", "MapIterStartTrampoline"},
	{"runtime.mapassign-tramp1", "MapAssignTrampoline"},
	{"runtime.wbMove-tramp1", "BarrierMoveTrampoline"},
}

// The numeric, hash and timelock opcodes each have a handler of their own.
// dispatchOpcode contains the code of the opcodes that only push a constant,
// do nothing or fail.
var handlerSymbols = []image{
	{script + "opcode1Add", "Op1Add"},
	{script + "opcode1Sub", "Op1Sub"},
	{script + "opcodeNegate", "OpNegate"},
	{script + "opcodeAbs", "OpAbs"},
	{script + "opcodeNot", "OpNot"},
	{script + "opcode0NotEqual", "Op0NotEqual"},
	{script + "opcodeAdd", "OpAdd"},
	{script + "opcodeSub", "OpSub"},
	{script + "opcodeBoolAnd", "OpBoolAnd"},
	{script + "opcodeBoolOr", "OpBoolOr"},
	{script + "opcodeNumEqual", "OpNumEqual"},
	{script + "opcodeNumEqualVerify", "OpNumEqualVerify"},
	{script + "opcodeNumNotEqual", "OpNumNotEqual"},
	{script + "opcodeLessThan", "OpLessThan"},
	{script + "opcodeGreaterThan", "OpGreaterThan"},
	{script + "opcodeLessThanOrEqual", "OpLessThanOrEqual"},
	{script + "opcodeGreaterThanOrEqual", "OpGreaterThanOrEqual"},
	{script + "opcodeMin", "OpMin"},
	{script + "opcodeMax", "OpMax"},
	{script + "opcodeWithin", "OpWithin"},
	{script + "opcodeRipemd160", "OpRipemd160"},
	{script + "opcodeSha1", "OpSha1"},
	{script + "opcodeSha256", "OpSha256"},
	{script + "opcodeHash256", "OpHash256"},
	{script + "opcodeCheckLockTimeVerify", "OpCheckLockTimeVerify"},
	{script + "opcodeCheckSequenceVerify", "OpCheckSequenceVerify"},
	{"github.com/btcsuite/btcd/chainhash/v2.DoubleHashH", "DoubleHashH"},
	{"crypto/sha1.Sum", "Sha1Sum"},
}

// verifyWitnessProgram turns a 20-byte program into a P2PKH script. The
// constructor looks up the spent output with fetchInputPrevOut.
var programSymbols = []image{
	{script + "fetchInputPrevOut", "FetchInputPrevOut"},
	{script + "payToPubKeyHashScript", "PayToPubKeyHashScript"},
	{"runtime.growsliceBuf", "GrowSliceBuf"},
	{"runtime.moveSliceNoScan", "MoveSliceNoScan"},
}

// OP_CHECKSIGADD counts the valid signatures of a tapscript.
var sigAddSymbols = []image{
	{script + "opcodeCheckSigAdd", "OpcodeCheckSigAdd"},
}

// Core reaches the BIP341 signature hash through CheckSchnorrSignature and
// the leaf commitment through CheckTapTweak. The last three functions belong
// to libsecp256k1.
const coreCheckerStem = "_ZNK34GenericTransactionSignatureCheckerI12CTransactionE"

var coreTaprootSymbols = []image{
	{"_Z20SignatureHashSchnorrI12CTransactionEbR7uint256R19ScriptExecutionDataRKT_jh10SigVersionRK26PrecomputedTransactionData19MissingDataBehavior", "SignatureHashSchnorr"},
	{coreCheckerStem + "21CheckSchnorrSignatureE4SpanIKhES4_10SigVersionR19ScriptExecutionDataP13ScriptError_t", "CheckSchnorrSignature"},
	{coreCheckerStem + "22VerifySchnorrSignatureE4SpanIKhERK11XOnlyPubKeyRK7uint256", "VerifySchnorrSignature"},
	{"_ZN11XOnlyPubKeyC1E4SpanIKhE", "XOnlyPubKeyCtor"},
	{"_ZNK11XOnlyPubKey13VerifySchnorrERK7uint2564SpanIKhE", "XOnlyVerifySchnorr"},
	{"_ZNK11XOnlyPubKey13CheckTapTweakERKS_RK7uint256b", "XOnlyCheckTapTweak"},
	{"_ZNK11XOnlyPubKey19ComputeTapTweakHashEPK7uint256", "ComputeTapTweakHash"},
	{"_Z18ComputeTapleafHashh4SpanIKhE", "ComputeTapleafHash"},
	{"_Z20ComputeTapbranchHash4SpanIKhES1_", "ComputeTapbranchHash"},
	{"_Z24ComputeTaprootMerkleRoot4SpanIKhERK7uint256", "ComputeTaprootMerkleRoot"},
	{"secp256k1_xonly_pubkey_parse", "SecpXOnlyParse"},
	{"secp256k1_schnorrsig_verify", "SecpSchnorrVerify"},
	{"secp256k1_xonly_pubkey_tweak_add_check", "SecpXOnlyTweakCheck"},
}

// Block validation gives EvalScript a checker with a cache of the signatures
// which were already checked. Its two verification methods derive an entry from
// a salted SHA-256 state, look it up and call the plain method when it is new.
var coreCacheSymbols = []image{
	{cachingChecker + "20VerifyECDSASignatureERKSt6vectorIhSaIhEERK7CPubKeyRK7uint256", "CachingVerifyECDSASignature"},
	{cachingChecker + "22VerifySchnorrSignatureE4SpanIKhERK11XOnlyPubKeyRK7uint256", "CachingVerifySchnorrSignature"},
	{"_ZNK14SignatureCache17ComputeEntryECDSAER7uint256RKS0_RKSt6vectorIhSaIhEERK7CPubKey", "ComputeEntryECDSA"},
	{"_ZNK14SignatureCache19ComputeEntrySchnorrER7uint256RKS0_4SpanIKhERK11XOnlyPubKey", "ComputeEntrySchnorr"},
	{"_ZN14SignatureCache3GetERK7uint256b", "SignatureCacheGet"},
	{"_ZN14SignatureCache3SetERK7uint256", "SignatureCacheSet"},
	{cuckooCache + "6insertES1_", "CuckooInsert"},
	{cuckooCache + "11epoch_checkEv", "CuckooEpochCheck"},
	{cachingCheckerVTable, "CachingCheckerVTable"},
}

// Each tagged hash starts from a copy of a HashWriter in BSS. A static
// constructor fills it with the state after the two tag digests.
var coreHashers = []image{
	{"HASHER_TAPSIGHASH", "HasherTapSighash"},
	{"HASHER_TAPLEAF", "HasherTapLeaf"},
	{"HASHER_TAPBRANCH", "HasherTapBranch"},
	{"_ZL15HASHER_TAPTWEAK", "HasherTapTweak"},
}

// The other opcodes on the data stack and the alternate stack share a few
// methods. nipN moves the items above the removed one with typedslicecopy.
var stackOpcodeSymbols = []image{
	{script + "(*stack).OverN", "OverN"},
	{script + "(*stack).RotN", "RotN"},
	{script + "(*stack).SwapN", "SwapN"},
	{script + "(*stack).RollN", "RollN"},
	{script + "(*stack).Tuck", "Tuck"},
	{script + "opcodeToAltStack", "OpToAltStack"},
	{script + "opcodeFromAltStack", "OpFromAltStack"},
	{script + "opcodeIfDup", "OpIfDup"},
	{script + "opcodePick", "OpPick"},
	{script + "opcodeRoll", "OpRoll"},
	{script + "opcodeSize", "OpSize"},
	{"runtime.typedslicecopy", "TypedSliceCopy"},
}

// OP_IF and OP_NOTIF pop their argument with popIfBool, which also checks the
// MINIMALIF rule. dispatchOpcode contains the code of OP_ELSE and OP_ENDIF.
var conditionalSymbols = []image{
	{script + "opcodeIf", "OpIf"},
	{script + "opcodeNotIf", "OpNotIf"},
	{script + "popIfBool", "PopIfBool"},
}

// lookup returns the Lean suffix for a symbol in one of the tables above.
func lookup(table []image, symbol string) (string, bool) {
	for _, entry := range table {
		if entry.symbol == symbol {
			return entry.suffix, true
		}
	}
	return "", false
}

// The Go entry points reach these RV64 trampolines on runtime and hash calls.
var rv64Trampolines = []string{
	"crypto/sha256.Sum256-tramp0", "errors.As-tramp0",
	doubleHashRaw + "-tramp0", wire + "(*MsgTx).BtcEncode-tramp0",
	shaDigest + "(*Digest).Reset-tramp1", shaDigest + "(*Digest).Sum-tramp1",
	"runtime.typeAssert-tramp1",
	"runtime.selectnbrecv-tramp0", "runtime.selectnbsend-tramp0", "encoding/binary.Write-tramp0",
	"runtime.memequal-tramp1", "runtime.concatstring2-tramp1",
	"runtime.gcWriteBarrier2-tramp1", "runtime.gcWriteBarrier3-tramp1",
	"runtime.concatstring4-tramp1", "runtime.convT-tramp1",
	"runtime.morestack_noctxt-tramp1",
	"runtime.newobject-tramp1", "runtime.makeslice-tramp1", "runtime.memmove-tramp1", growSlice + "-tramp1",
	bufferWrite + "-tramp0", bufferWriteByte + "-tramp0", bufferBytes + "-tramp0",
	"internal/bytealg.Compare-tramp1", "runtime.ifaceeq-tramp1",
	"runtime.gcWriteBarrier1-tramp1", "runtime.growsliceBuf-tramp0", "runtime.moveSliceNoScan-tramp0",
	"runtime.typedslicecopy-tramp1",
	"crypto/sha1.Sum-tramp0",
	"runtime.concatstring4-tramp0",
	"runtime.mapaccess2_faststr-tramp1", shaDigest + "(*Digest).Write-tramp1",
}

const verifyStem = "12VerifyScriptRK7CScriptS1_PK14CScriptWitnessjRK20BaseSignatureCheckerP13ScriptError_t"
const evalStem = "10EvalScriptRSt6vectorIS_IhSaIhEESaIS1_EERK7CScriptjRK20BaseSignatureChecker10SigVersionR19ScriptExecutionDataP13ScriptError_t"

const (
	verify       = "_Z" + verifyStem
	eval         = "_Z" + evalStem
	acquire      = "__cxa_guard_acquire"
	release      = "__cxa_guard_release"
	emptyWitness = "_ZZ" + verifyStem + "E12emptyWitness"
	witnessGuard = "_ZGVZ" + verifyStem + "E12emptyWitness"
	zeroGuard    = "_ZGVZ" + evalStem + "E6bnZero"
	oneGuard     = "_ZGVZ" + evalStem + "E5bnOne"
	falseGuard   = "_ZGVZ" + evalStem + "E8vchFalse"
	trueGuard    = "_ZGVZ" + evalStem + "E7vchTrue"
	falseVector  = "_ZZ" + evalStem + "E8vchFalse"
	trueVector   = "_ZZ" + evalStem + "E7vchTrue"
)

const coreLegacyOne = "_ZN7uint2563ONEE"
const coreLegacyOneSlot = "LegacyOneSlot"
const coreContextGOT = "SecpContextGOT"
const getScriptOp = "_Z11GetScriptOpRN9prevectorILj28EhjiE14const_iteratorES1_R10opcodetypePSt6vectorIhSaIhEE"
const getSigOpCount = "_ZNK7CScript13GetSigOpCountEb"
const operatorNew = "_Znwm"
const sizedDelete = "_ZdlPvm"
const scriptNum = "_ZN10CScriptNum9serializeERKl.isra.0"
const isWitnessProgram = "_ZNK7CScript16IsWitnessProgramERiRSt6vectorIhSaIhEE"
const isPayToScriptHash = "_ZNK7CScript17IsPayToScriptHashEv"

// The member without an argument passes the start of the script to the
// overload that reads the tokens.
const coreIsPushOnly = "_ZNK7CScript10IsPushOnlyEv"
const coreIsPushOnlyFrom = "_ZNK7CScript10IsPushOnlyEN9prevectorILj28EhjiE14const_iteratorE"

// The multisig handlers read two counts and push their answer by copying it.
// The x86-64 compiler keeps the bounds check of the stack out of line.
const readNumber = "_ZN10CScriptNumC1ERKSt6vectorIhSaIhEEbm"
const stackPush = "_ZNSt6vectorIS_IhSaIhEESaIS1_EE9push_backERKS1_"
const stackRange = "_ZNKSt6vectorIS_IhSaIhEESaIS1_EE14_M_range_checkEm.isra.0"

// VerifyWitnessProgram and its callee are static functions beside
// EvalScript. The resize leaves one row on the stack for the final test.
const coreVerifyWitnessProgram = "_ZL20VerifyWitnessProgramRK14CScriptWitnessiRKSt6vectorIhSaIhEEjRK20BaseSignatureCheckerP13ScriptError_tb"
const coreExecuteWitnessScript = "_ZL20ExecuteWitnessScriptRK4SpanIKSt6vectorIhSaIhEEERK7CScriptj10SigVersionRK20BaseSignatureCheckerR19ScriptExecutionDataP13ScriptError_t.isra.0"
const coreScriptInsert = "ScriptInsert"
const coreStackResize = "_ZNSt6vectorIS_IhSaIhEESaIS1_EE6resizeEm"

// VerifyScript releases its copy of a nested program with this destructor.
const coreVectorRelease = "_ZNSt12_Vector_baseIhSaIhEED2Ev"

// VerifyWitnessProgram asks this member whether a program without a rule is
// an anchor. The answer does not change the result of a spend.
const coreIsPayToAnchor = "_ZN7CScript13IsPayToAnchorEiRKSt6vectorIhSaIhEE"
const evalCheckSig = "_ZL12EvalChecksigRKSt6vectorIhSaIhEES3_N9prevectorILj28EhjiE14const_iteratorES6_R19ScriptExecutionDatajRK20BaseSignatureChecker10SigVersionP13ScriptError_tRb.constprop.0"
const popStack = "_ZL8popstackRSt6vectorIS_IhSaIhEESaIS1_EE"
const stackMove = "_ZNSt6vectorIS_IhSaIhEESaIS1_EE12emplace_backIJS1_EEERS1_DpOT_.isra.0"
const stackCopy = "_ZNSt6vectorIS_IhSaIhEESaIS1_EE17_M_realloc_insertIJRKS1_EEEvN9__gnu_cxx17__normal_iteratorIPS1_S3_EEDpOT_"

// These ranges have no names in the Core debug symbols. The names below
// identify the read-only bytes addressed by the linked interpreter and vectors.
var evalConstants = []elf.Symbol{
	{Name: "EvalDispatch", Value: 0x9af1e4, Size: 108 * 4},
	{Name: "InverseThree", Value: 0x8f44c8, Size: 8},
	{Name: "InverseFive", Value: 0x8f44b8, Size: 8},
	{Name: "InverseThirteen", Value: 0x8fb430, Size: 8},
	{Name: "VectorMax", Value: 0x8f7358, Size: 8},
	{Name: "VectorOverflow", Value: 0x8f44d0, Size: 8},
}

// On x86-64 the stack helpers embed the size constants as immediates.
// The first dispatch table still contains 108 signed relative offsets.
// The hash constructors load eight SHA-256 words and the first
// four RIPEMD-160 words from two aligned read-only ranges.
var amd64Constants = []elf.Symbol{
	{Name: "EvalDispatch", Value: 0xc87d58, Size: 108 * 4},
	{Name: "Sha256IV", Value: 0xc8a600, Size: 32},
	{Name: "Ripemd160IV", Value: 0xc89f60, Size: 16},
}

// The Go x86-64 dispatcher indexes this read-only table by an unsigned
// opcode byte. Every entry holds an absolute eight-byte code address.
// The uint32 type hash selects entry 91 in both x86-64 encoder switches.
var goFastUint32 = elf.Symbol{Name: "BinaryFastUint32", Value: 0xb11f20 + 91*8, Size: 8}
var goSizeUint32 = elf.Symbol{Name: "BinarySizeUint32", Value: 0xb12320 + 91*8, Size: 8}

// The int32 type hash selects entry 2 in both switches.
var goFastInt32 = elf.Symbol{Name: "BinaryFastInt32", Value: 0xb11f20 + 2*8, Size: 8}
var goSizeInt32 = elf.Symbol{Name: "BinarySizeInt32", Value: 0xb12320 + 2*8, Size: 8}

// The int64 type hash selects entry 69 in both switches.
var goFastInt64 = elf.Symbol{Name: "BinaryFastInt64", Value: 0xb11f20 + 69*8, Size: 8}
var goSizeInt64 = elf.Symbol{Name: "BinarySizeInt64", Value: 0xb12320 + 69*8, Size: 8}

// Both encoder switches on RV64 load these two type hashes from memory on the
// way to the case of int32.
var goLowHash = elf.Symbol{Name: "BinaryLowHash", Value: 0x5d0940, Size: 8}
var goHighHash = elf.Symbol{Name: "BinaryHighHash", Value: 0x5d1020, Size: 8}

var goDispatch = elf.Symbol{Name: "OpcodeTargets", Value: 0xb155e0, Size: 256 * 8}

// The earlier executeOpcode switch uses 28 absolute targets for opcodes
// 126 through 153 on x86-64.
var goExecute = elf.Symbol{Name: "ExecuteTargets", Value: 0xb0ada0, Size: 28 * 8}

// The failure message concatenates the name in the opcode record and
// the static suffix addressed by abstractVerify.
func verifyText(machine elf.Machine) []elf.Symbol {
	name, suffix := uint64(0x58e458), uint64(0x587f22)
	if machine == elf.EM_X86_64 {
		name, suffix = 0xab5c9f, 0xaaf953
	}
	return []elf.Symbol{
		{Name: "EqualVerifyName", Value: name, Size: 14},
		{Name: "VerifyFailed", Value: suffix, Size: 7},
	}
}

// The Go allocator takes a type pointer. The first 24 bytes of each
// descriptor include the size, pointer prefix, alignment and kind.
// These local labels identify addresses without individual ELF symbols.
type allocation struct {
	name        string
	rv64, amd64 uint64
	size, ptrs  uint64
	align, kind byte
}

func (typ allocation) address(machine elf.Machine) uint64 {
	if machine == elf.EM_X86_64 {
		return typ.amd64
	}
	return typ.rv64
}

func (typ allocation) byteArray() bool {
	return typ.name == "DigestType" || typ.name == "TrueType" || typ.name == "SingleType" ||
		typ.name == "Bytes3Type" || typ.name == "Bytes4Type" || typ.name == "Bytes8Type" ||
		typ.name == "Bytes32Type"
}

// In this Go ABI pointer and array descriptors store their element
// at offset 48. Arrays also store their length at offset 64.
func (typ allocation) descriptorSize() uint64 {
	if _, ok := pointerElements[typ.name]; ok {
		return 56
	}
	if typ.byteArray() {
		return 72
	}
	if typ.name == tagMapType.name {
		return 108
	}
	return 24
}

var byteType = allocation{"ByteType", 0x4a1a40, 0x9c8d00, 1, 0, 1, 8}

var scriptErrorType = allocation{"ScriptErrorType", 0x51b880, 0xa42ec0, 24, 16, 8, 25}

var txInType = allocation{"TxInType", 0x532940, 0xa59f80, 96, 72, 8, 25}
var txOutType = allocation{"TxOutType", 0x509b40, 0xa31220, 32, 16, 8, 25}

var shaDigestType = allocation{"ShaDigestType", 0x540780, 0xa67e80, 120, 0, 8, 25}
var shaDigestPointerType = allocation{"ShaDigestPointerType", 0x544e60, 0xa6c640, 8, 8, 8, 22}
var writerType = allocation{"WriterType", 0x4cf360, 0x9f66c0, 16, 16, 8, 20}

// A parsed signature holds a byte slice and two flags.
var parsedSigType = allocation{"ParsedSigType", 0x5214c0, 0xa48b00, 32, 8, 8, 25}

// The map precomputedTags has a string for its key and a hash for its value.
var tagMapType = allocation{"TagMapType", 0x4dc160, 0xa034c0, 8, 8, 8, 21}
var hashType = allocation{"SingleType", 0x4e33c0, 0xa0a820, 32, 0, 1, 17}

// errors.New returns a pointer to this structure with one string.
var errorStringType = allocation{"ErrorStringType", 0x4e2740, 0xa09ba0, 16, 8, 8, 25}
var errorPointerType = allocation{"ErrorStringPointerType", 0x4c06a0, 0x9e7ac0, 8, 8, 8, 22}

var pointerElements = map[string]allocation{
	errorPointerType.name:    errorStringType,
	"ParsedSigPointerType":   parsedSigType,
	"ScriptErrorPointerType": scriptErrorType,
	"ShaDigestPointerType":   shaDigestType,
	"TxInPointerType":        txInType,
	"TxOutPointerType":       txOutType,
}

var allocationTypes = []allocation{
	shaDigestType, shaDigestPointerType, writerType,
	{"Uint32Type", 0x4a1b40, 0x9c8e00, 4, 0, 4, 10},
	{"EngineType", 0x5728c0, 0xa99fa0, 440, 440, 8, 25},
	{"ScriptPairType", 0x4b1f00, 0x9d9380, 48, 32, 8, 17},
	{"ByteSliceType", 0x498640, 0x9bf900, 24, 8, 8, 23},
	byteType,
	{"TrueType", 0x4acb00, 0x9d3e00, 1, 0, 1, 17},
	{"DigestType", 0x4a8940, 0x9cfc40, 20, 0, 1, 17},
	hashType,
	{"Bytes3Type", 0x4ab040, 0x9d2340, 3, 0, 1, 17},
	{"Bytes4Type", 0x4ab340, 0x9d2640, 4, 0, 1, 17},
	{"Bytes8Type", 0x4ac620, 0x9d3920, 8, 0, 1, 17},
	{"Bytes32Type", 0x4a8820, 0x9cfb20, 32, 0, 1, 17},
	{"BufferType", 0x521b80, 0xa491c0, 40, 8, 8, 25},
	{"TaprootOptionsType", 0x53e020, 0xa65720, 64, 40, 8, 25},
	{"TaprootContextType", 0x53e1e0, 0xa658e0, 72, 8, 8, 25},
	{"AnnexClosureType", 0x4f35c0, 0xa1aa20, 32, 16, 8, 25},
	{"VersionClosureType", 0x519c80, 0xa412c0, 40, 16, 8, 25},
	{"TaprootVerifierType", 0x559ca0, 0xa81200, 160, 144, 8, 25},
	{"Int32Type", 0x4a1b00, 0x9c8dc0, 4, 0, 4, 5},
	{"Int64Type", 0x4a1b80, 0x9c8e40, 8, 0, 8, 6},
	tagMapType, errorPointerType,
	{"IntType", 0x4a1c00, 0x9c8ec0, 8, 0, 8, 2},
	txInType,
	txOutType,
	{"TxInPointerType", 0x4c1240, 0x9e8660, 8, 8, 8, 22},
	{"TxOutPointerType", 0x4c12a0, 0x9e86c0, 8, 8, 8, 22},
	scriptErrorType,
	{"ScriptErrorPointerType", 0x4c1600, 0x9e8a20, 8, 8, 8, 22},
	parsedSigType,
	{"ParsedSigPointerType", 0x48ba00, 0x9b2c40, 8, 8, 8, 22},
	{"SigHashesType", 0x50a680, 0xa31d60, 256, 0, 1, 25},
}

func allocationType(name string) bool {
	for _, typ := range allocationTypes {
		if name == typ.name {
			return true
		}
	}
	return false
}

func checkAllocationType(machine elf.Machine, name string, body []byte) error {
	for _, typ := range allocationTypes {
		if name != typ.name {
			continue
		}
		if uint64(len(body)) != typ.descriptorSize() ||
			binary.LittleEndian.Uint64(body) != typ.size ||
			binary.LittleEndian.Uint64(body[8:]) != typ.ptrs ||
			body[21] != typ.align || body[23]&31 != typ.kind {

			return fmt.Errorf("%s: unexpected Go allocation descriptor", name)
		}
		if elem, ok := pointerElements[name]; ok &&
			binary.LittleEndian.Uint64(body[48:]) != elem.address(machine) {

			return fmt.Errorf("%s: expected a pointer to %s", name, elem.name)
		}
		if typ.byteArray() &&
			(binary.LittleEndian.Uint64(body[48:]) != byteType.address(machine) ||
				binary.LittleEndian.Uint64(body[64:]) != typ.size) {

			return fmt.Errorf("%s: expected [%d]byte", name, typ.size)
		}
		// A group has 8 control bytes and 8 entries. An entry has a string of
		// 16 bytes and then the hash.
		if name == tagMapType.name &&
			(binary.LittleEndian.Uint64(body[56:]) != hashType.address(machine) ||
				binary.LittleEndian.Uint64(body[80:]) != 8+8*48 ||
				binary.LittleEndian.Uint64(body[88:]) != 48 ||
				binary.LittleEndian.Uint64(body[96:]) != 16) {

			return fmt.Errorf("%s: expected a map from strings to hashes", name)
		}
		return nil
	}
	return fmt.Errorf("unknown Go allocation type %q", name)
}

func evalConstant(name string) bool {
	for _, ranges := range [][]elf.Symbol{evalConstants, amd64Constants} {
		for _, sym := range ranges {
			if sym.Name == name {
				return true
			}
		}
	}
	return false
}

// Use the complete-object constructor for each hash context. The
// base-object constructor is an alias at the same linked address.
const (
	coreShaCtor          = "_ZN7CSHA256C1Ev"
	coreWriteCompactSize = "_Z16WriteCompactSizeI10HashWriterEvRT_m"
	coreOutputWriter     = "_Z13SerializeManyI10HashWriterJl7CScriptEEvRT_DpRKT0_.isra.0"
	coreShaReset         = "_ZN7CSHA2565ResetEv"
	coreShaWrite         = "_ZN7CSHA2565WriteEPKhm"
	coreShaFinalize      = "_ZN7CSHA2568FinalizeEPh"
	coreRipemdCtor       = "_ZN10CRIPEMD160C1Ev"
	coreRipemdWrite      = "_ZN10CRIPEMD1605WriteEPKhm"
	coreRipemdFinalize   = "_ZN10CRIPEMD1608FinalizeEPh"
	coreSha1Ctor         = "_ZN5CSHA1C1Ev"
	coreSha1Write        = "_ZN5CSHA15WriteEPKhm"
	coreSha1Finalize     = "_ZN5CSHA18FinalizeEPh"
)

// The checker's two methods for lock times. They read the transaction and
// call no other function.
const (
	coreCheckLockTime = "_ZNK34GenericTransactionSignatureCheckerI12CTransactionE13CheckLockTimeERK10CScriptNum"
	coreCheckSequence = "_ZNK34GenericTransactionSignatureCheckerI12CTransactionE13CheckSequenceERK10CScriptNum"
)

// ExecuteWitnessScript scans a tapscript for these opcodes before it runs it.
const coreOpSuccess = "_Z11IsOpSuccessRK10opcodetype"

var coreSymbols = []string{
	"_Z9IsFinalTxRK12CTransactionil", getScriptOp, getSigOpCount, verify, eval,
	operatorNew, sizedDelete, acquire, release, emptyWitness, witnessGuard,
	zeroGuard, oneGuard, falseGuard, trueGuard,
	popStack, falseVector, trueVector, evalCheckSig,
	buildSignatureScript, findAndDelete, checkSignatureEncoding, isValidSignatureEncoding,
	checkPubKeyEncoding,
	checkECDSASignature, transactionCheckerVTable, prevectorInsert, prevectorChange,
	coreSignatureHash, coreVerifyECDSASignature, corePubKeyVerify, coreParseDerLax,
	coreSecpPubKeyParse, coreSecpParseCompact, coreSecpSignatureNormalize, coreSecpVerify,
	coreSecpContextSlot, coreSecpContext, coreLegacyOne,
	coreShaCtor, coreShaWrite, coreShaFinalize, coreWriteCompactSize,
	coreOutputWriter, coreShaReset,
	coreRipemdCtor, coreRipemdWrite, coreRipemdFinalize,
	coreSha1Ctor, coreSha1Write, coreSha1Finalize, coreCheckLockTime, coreCheckSequence,
	coreOpSuccess,
}

// Several translation units define local copies of these helpers.
// Pin the copies reached from the selected interpreter's call sites.
func matchesSymbol(machine elf.Machine, name string, sym elf.Symbol) bool {
	if sym.Name != name {
		return false
	}
	switch name {
	case prevectorInsert:
		return machine == elf.EM_RISCV && sym.Value == 0x3b96ac ||
			machine == elf.EM_X86_64 && sym.Value == 0x517d80
	case scriptNum:
		return machine == elf.EM_RISCV && sym.Value == 0x648e44 ||
			machine == elf.EM_X86_64 && sym.Value == 0x829320
	case stackMove:
		return machine == elf.EM_RISCV && sym.Value == 0x647b4e ||
			machine == elf.EM_X86_64 && sym.Value == 0x827ad0
	default:
		return true
	}
}

func must[T any](v T, err error) T {
	if err != nil {
		log.Fatal(err)
	}
	return v
}

// Check the whole file before using any metadata, including the separate Core symbol table.
func (t target) read(path, digest string) (*elf.File, []byte) {
	raw := must(os.ReadFile(path))
	if fmt.Sprintf("%x", sha256.Sum256(raw)) != digest {
		log.Fatalf("%s: unexpected SHA-256 %x", path, sha256.Sum256(raw))
	}
	f := must(elf.NewFile(bytes.NewReader(raw)))
	kind := elf.ET_EXEC
	if t.debugDigest != "" {
		kind = elf.ET_DYN
	}
	if f.Class != elf.ELFCLASS64 || f.Data != elf.ELFDATA2LSB || f.Type != kind || f.Machine != t.machine {
		log.Fatalf("%s: wrong ELF format", path)
	}
	return f, raw
}

func contains(base, length, address, size uint64) bool {
	return size != 0 && size <= length && base <= address &&
		length-1 <= ^uint64(0)-base && address-base <= length-size
}

func debugMatches(link, data []byte) bool {
	return len(link) == 20 && string(link[:16]) == "bitcoind.dbg\x00\x00\x00\x00" &&
		binary.LittleEndian.Uint32(link[16:]) == crc32.ChecksumIEEE(data)
}

// Record the file-backed bytes and the size of the zero-filled suffix separately.
func (t target) loads(f *elf.File, raw []byte, segments *bytes.Buffer) {
	for _, p := range f.Progs {
		if p.Type != elf.PT_LOAD {
			continue
		}
		if p.Filesz > p.Memsz || !contains(0, uint64(len(raw)), p.Off, p.Filesz) ||
			!contains(p.Vaddr, p.Memsz, p.Vaddr, p.Memsz) {
			log.Fatalf("%s: inconsistent load range at %#x", t.name, p.Vaddr)
		}
		digest := sha256.Sum256(raw[p.Off : p.Off+p.Filesz])
		fmt.Fprintf(segments, "%s\t%#x\t%#x\t%s\t%d\t%d\t%x\n",
			t.name, p.Vaddr, p.Off, p.Flags, p.Filesz, p.Memsz-p.Filesz, digest)
	}
}

// Core's debug file supplies addresses only. Read the bytes from the executable's
// load segment and require the corresponding section to give the same file offset.
func extract(f *elf.File, raw []byte, s elf.Symbol) ([]byte, error) {
	kind, flags := elf.STT_FUNC, elf.PF_R|elf.PF_X
	var zeroSize uint64
	switch s.Name {
	case emptyWitness, falseVector, trueVector, emptyAssertCache:
		zeroSize = 24
	case binarySerializer, precomputedTags, zeroBase, script + "opcodeArrayRef", witnessGuard, zeroGuard, oneGuard, falseGuard, trueGuard:
		zeroSize = 8
	case "runtime.writeBarrier":
		zeroSize = 16
	case zeroValue:
		zeroSize = 1024
	}
	if _, ok := lookup(coreHashers, s.Name); ok {
		zeroSize = 104
	}
	if zeroSize != 0 || s.Name == script+"opcodeArray" || s.Name == script+"successOpcodes" {
		kind, flags = elf.STT_OBJECT, elf.PF_R|elf.PF_W
	}
	switch s.Name {
	case littleEndianITab:
		if s.Size != 80 {
			return nil, fmt.Errorf("%s: expected a seven-method interface table", s.Name)
		}
		kind, flags = elf.STT_OBJECT, elf.PF_R
	case writerAssert, taprootAssert:
		if s.Size != 24 {
			return nil, fmt.Errorf("%s: expected three assertion words", s.Name)
		}
		kind, flags = elf.STT_OBJECT, elf.PF_R|elf.PF_W
	case hashITab:
		if s.Size != 64 {
			return nil, fmt.Errorf("%s: expected a five-method interface table", s.Name)
		}
		kind, flags = elf.STT_OBJECT, elf.PF_R
	case tapSighashTag, tapLeafTag, tapBranchTag, tapTweakTag:
		if s.Size != 24 {
			return nil, fmt.Errorf("%s: expected three slice words", s.Name)
		}
		kind, flags = elf.STT_OBJECT, elf.PF_R|elf.PF_W
	case tapSighashText, tapLeafText, tapBranchText, tapTweakText:
		if want := uint64(tagSizes[s.Name]); s.Size != want {
			return nil, fmt.Errorf("%s: expected %d tag bytes", s.Name, want)
		}
		kind, flags = elf.STT_OBJECT, elf.PF_R|elf.PF_W
	case errECDSAParse, "ECDSAParseError", errSighashIndex, errSighashType, errSighashSingle,
		errTweakRange, errTweakInfinity:
		if s.Size != 16 {
			return nil, fmt.Errorf("%s: expected two error words", s.Name)
		}
		kind, flags = elf.STT_OBJECT, elf.PF_R|elf.PF_W
	case coreLegacyOne:
		if s.Size != 32 {
			return nil, fmt.Errorf("%s: expected a 32-byte legacy digest", s.Name)
		}
	case coreSecpContextSlot, coreSecpContext, coreLegacyOneSlot, coreContextGOT:
		want := uint64(8)
		if s.Name == coreSecpContext {
			want = 208
		}
		if s.Size != want {
			return nil, fmt.Errorf("%s: expected %d bytes", s.Name, want)
		}
		kind, flags = elf.STT_OBJECT, elf.PF_R|elf.PF_W
	case transactionCheckerVTable, cachingCheckerVTable:
		if s.Size != 80 {
			return nil, fmt.Errorf("%s: expected ten vtable words", s.Name)
		}
		kind, flags = elf.STT_OBJECT, elf.PF_R|elf.PF_W
	case errorITab, errorStringITab, writerITab:
		if s.Size != 32 {
			return nil, fmt.Errorf("%s: expected a 32-byte interface table", s.Name)
		}
		kind, flags = elf.STT_OBJECT, elf.PF_R
	}
	constant := evalConstant(s.Name) || allocationType(s.Name) || s.Name == coreLegacyOne ||
		s.Name == goDispatch.Name || s.Name == goExecute.Name ||
		s.Name == goFastUint32.Name || s.Name == goSizeUint32.Name ||
		s.Name == goFastInt32.Name || s.Name == goSizeInt32.Name ||
		s.Name == goFastInt64.Name || s.Name == goSizeInt64.Name ||
		s.Name == goLowHash.Name || s.Name == goHighHash.Name ||
		s.Name == "EqualVerifyName" || s.Name == "VerifyFailed" || s.Name == "ECDSAParseText"
	if constant {
		kind, flags = elf.STT_OBJECT, elf.PF_R
	}
	if elf.ST_TYPE(s.Info) != kind || int(s.Section) >= len(f.Sections) {
		return nil, fmt.Errorf("%s: wrong type or section", s.Name)
	}
	sec := f.Sections[s.Section]
	if constant && (sec.Name != ".rodata" || sec.Type != elf.SHT_PROGBITS ||
		sec.Flags != elf.SHF_ALLOC) {
		return nil, fmt.Errorf("%s: expected read-only data", s.Name)
	}
	if sec.Flags&elf.SHF_ALLOC == 0 || !contains(sec.Addr, sec.Size, s.Value, s.Size) {
		return nil, fmt.Errorf("%s: outside allocated section", s.Name)
	}
	var seg *elf.Prog
	for _, p := range f.Progs {
		if p.Type == elf.PT_LOAD && contains(p.Vaddr, p.Memsz, s.Value, s.Size) {
			if seg != nil {
				return nil, fmt.Errorf("%s: ambiguous mapping", s.Name)
			}
			seg = p
		}
	}
	if seg == nil || seg.Flags != flags {
		return nil, fmt.Errorf("%s: missing mapping or wrong permissions", s.Name)
	}
	off := s.Value - seg.Vaddr
	if zeroSize != 0 {
		if sec.Type != elf.SHT_NOBITS || off < seg.Filesz || s.Size != zeroSize {
			return nil, fmt.Errorf("%s: expected %d zero-filled bytes", s.Name, zeroSize)
		}
		return nil, nil
	}
	if sec.Type == elf.SHT_NOBITS || !contains(0, seg.Filesz, off, s.Size) ||
		!contains(0, uint64(len(raw)), seg.Off, seg.Filesz) ||
		!contains(0, uint64(len(raw)), sec.Offset, sec.Size) ||
		seg.Off+off != sec.Offset+(s.Value-sec.Addr) || !contains(0, uint64(len(raw)), seg.Off+off, s.Size) {
		return nil, fmt.Errorf("%s: inconsistent file mapping", s.Name)
	}
	start := seg.Off + off
	return raw[start : start+s.Size], nil
}

// emitBytes writes the linked bytes in address order.
func emitBytes(dst *bytes.Buffer, name string, body []byte) {
	fmt.Fprintf(dst, "def %s : Array (BitVec 8) := #[", name)
	for j, b := range body {
		if j != 0 {
			dst.WriteString(",")
		}
		if j%12 == 0 {
			dst.WriteString("\n   ")
		}
		fmt.Fprintf(dst, " 0x%02x", b)
	}
	dst.WriteString("]\n")
}

// emitRecords packs all bytes of each record into a little-endian integer.
// Lean extracts the opcode and signed width from the 256-bit words.
func emitRecords(dst *bytes.Buffer, name string, body []byte) {
	fmt.Fprintf(dst, "def %s : Array (BitVec 256) := #[", name)
	for i := 0; i < len(body); i += 32 {
		if i != 0 {
			dst.WriteString(",")
		}
		dst.WriteString("\n    0x")
		for j := 31; j >= 0; j-- {
			fmt.Fprintf(dst, "%02x", body[i+j])
		}
	}
	dst.WriteString("]\n")
}

// symbolImage records the live pointer and barrier addresses separately
// from the tables and functions whose contents come from the file.
func (t target) symbolImage(dst, spend, interpreter, pushOnly, witness, stack, signature, legacy, check, serializer, binaryWriter, move, coreHash, coreStack, coreSignature, coreCompact, coreWriter, segwit, taproot, saved, multisig, program, sigAdd, coreTaproot, coreScript, coreOpcode, opcodes, handler, coreWitness, coreSha1, coreTimelock, coreTapscript, conditional, writers, tags, growth, amounts, hashes, interfaces, finals, sigCache, cacheCalls, coreCache *bytes.Buffer, s elf.Symbol, body []byte) {
	var suffix string
	symbol, trampoline := strings.CutSuffix(s.Name, "-tramp1")
	switch symbol {
	case "runtime.writeBarrier":
		fmt.Fprintf(dst, "\n/-- Address of the %s runtime write barrier state. -/\n", t.name)
		fmt.Fprintf(dst, "def %sBarrier : BitVec 64 := %#x\n", t.name, s.Value)
		return
	case "runtime.gcWriteBarrier2":
		suffix = "GCWriteBarrier2"
	case "runtime.gcWriteBarrier3":
		suffix = "GCWriteBarrier3"
	case "gcWriteBarrier":
		suffix = "GCWriteBarrier"
	case "runtime.wbBufFlush.abi0":
		suffix = "WBFlushABI"
	case "runtime.concatstring4":
		suffix = "ConcatString4"
	case "runtime.convT":
		suffix = "ConvT"
	case errorITab:
		suffix = "ErrorITab"
	case errECDSAParse:
		dst, suffix = signature, "ErrECDSAParse"
	case errorStringITab:
		dst, suffix = signature, "ErrorStringITab"
	case "errors.As":
		dst, suffix = signature, "ErrorsAs"
	case "errors.As-tramp0":
		dst, suffix = signature, "ErrorsAsTrampoline"
	case "Bytes4Type", "Bytes8Type":
		dst, suffix = segwit, symbol
	case "BufferType", "TaprootOptionsType", "TaprootContextType", "AnnexClosureType",
		"VersionClosureType", "TaprootVerifierType", "Int32Type":
		dst, suffix = taproot, symbol
	case "Bytes32Type":
		dst, suffix = handler, symbol
	case tagMapType.name:
		dst, suffix = tags, symbol
	case errorPointerType.name:
		dst, suffix = interfaces, symbol
	case "crypto/sha1.Sum-tramp0":
		dst, suffix = handler, "Sha1SumTrampoline"
	case "runtime.mapaccess2_faststr-tramp1":
		dst, suffix = tags, "MapAccess2FastStrTrampoline"
	case shaDigest + "(*Digest).Write-tramp1":
		dst, suffix = tags, "ShaWriteTrampoline"
	case "IntType":
		dst, suffix = conditional, symbol
	case "runtime.concatstring4-tramp0":
		dst, suffix = conditional, "ConcatString4Tramp0"
	case "ParsedSigType", "ParsedSigPointerType":
		dst, suffix = multisig, symbol
	case script + "(*Engine).verifyWitnessProgram":
		dst, suffix = program, "VerifyWitnessProgram"
	case "Bytes3Type":
		dst, suffix = program, symbol
	case "runtime.growsliceBuf-tramp0":
		dst, suffix = program, "GrowSliceBufTrampoline"
	case "runtime.moveSliceNoScan-tramp0":
		dst, suffix = program, "MoveSliceNoScanTrampoline"
	case bufferWriteByte + "-tramp0":
		dst, suffix = taproot, "BufferWriteByteTrampoline"
	case "internal/bytealg.Compare-tramp1":
		dst, suffix = taproot, "BytesCompareTrampoline"
	case "runtime.ifaceeq-tramp1":
		dst, suffix = taproot, "InterfaceEqualTrampoline"
	case bufferBytes + "-tramp0":
		dst, suffix = taproot, "BufferBytesTrampoline"
	case bufferWrite + "-tramp0":
		dst, suffix = segwit, "BufferWriteTrampoline"
	case "ECDSAParseError", "ECDSAParseText", "ScriptErrorType", "ScriptErrorPointerType":
		dst, suffix = signature, symbol
	case script + "opcodeArrayRef":
		fmt.Fprintf(dst, "\n/-- Address of the %s opcode table pointer after initialization. -/\n", t.name)
		fmt.Fprintf(dst, "def %sSlot : BitVec 64 := %#x\n", t.name, s.Value)
		return
	case script + "opcodeArray":
		suffix = "Opcodes"
	case script + "successOpcodes":
		suffix = "Success"
	case script + "(*ScriptTokenizer).Next":
		suffix = "Next"
	case script + "ScriptHasOpSuccess":
		suffix = "Scan"
	case script + "IsPushOnlyScript":
		dst, suffix = pushOnly, "PushOnly"
	case script + "(*Engine).buildWitnessProgram":
		dst, suffix = witness, "BuildWitnessProgram"
	case script + "IsWitnessProgram":
		dst, suffix = witness, "IsWitnessProgram"
	case script + "ExtractWitnessProgramInfo":
		dst, suffix = witness, "ExtractWitnessProgramInfo"
	case script + "NewEngine":
		dst, suffix = spend, "NewEngine"
	case script + "(*Engine).Execute":
		dst, suffix = spend, "Execute"
	case script + "(*Engine).execute":
		dst, suffix = spend, "ExecuteLoop"
	case script + "(*Engine).Step":
		dst, suffix = spend, "EngineStep"
	case script + "(*Engine).executeOpcode":
		dst, suffix = spend, "ExecuteOpcode"
	case script + "(*Engine).dispatchOpcode":
		dst, suffix = spend, "DispatchOpcode"
	case script + "(*Engine).CheckErrorCondition":
		dst, suffix = spend, "CheckErrorCondition"
	case script + "checkScriptParses":
		dst, suffix = spend, "CheckScriptParses"
	case script + "(*stack).PushInt":
		dst, suffix = spend, "PushInt"
	case script + "(*stack).PopBool":
		dst, suffix = spend, "PopBool"
	case script + "(*stack).DropN":
		dst, suffix = spend, "DropN"
	case script + "(*stack).DupN":
		dst, suffix = stack, "DupN"
	case script + "opcodeEqualVerify":
		dst, suffix = stack, "OpcodeEqualVerify"
	case script + "opcodeEqual":
		dst, suffix = stack, "OpcodeEqual"
	case script + "abstractVerify":
		dst, suffix = stack, "AbstractVerify"
	case script + "opcodeCheckSig":
		dst, suffix = stack, "OpcodeCheckSig"
	case script + "(*Engine).checkPubKeyEncoding":
		dst, suffix = signature, "CheckPubKeyEncoding"
	case script + "newBaseSigVerifier":
		dst, suffix = signature, "NewBaseSigVerifier"
	case script + "(*sigVerifier).Verify":
		dst, suffix = signature, "SigVerifierVerify"
	case script + "parseBaseSigVerifier":
		dst, suffix = signature, "ParseBaseSigVerifier"
	case script + "parseBaseSigAndPubkey":
		dst, suffix = signature, "ParseBaseSigAndPubkey"
	case script + "(*Engine).checkSignatureEncoding":
		dst, suffix = signature, "CheckSignatureEncoding"
	case scriptCrypto + "ECDSAPubKeyParses":
		dst, suffix = signature, "ECDSAPubKeyParses"
	case scriptCrypto + "ECDSASignatureParses":
		dst, suffix = signature, "ECDSASignatureParses"
	case script + "(*baseSigVerifier).Verify":
		dst, suffix = signature, "BaseSigVerifierVerify"
	case script + "removeSignature":
		dst, suffix = legacy, "RemoveSignature"
	case script + "pushEncoding":
		dst, suffix = legacy, "PushEncoding"
	case script + "findAndDelete":
		dst, suffix = legacy, "FindAndDelete"
	case script + "scriptOpEnd":
		dst, suffix = legacy, "ScriptOpEnd"
	case script + "removeOpcodeRaw":
		dst, suffix = legacy, "RemoveOpcodeRaw"
	case script + "shallowCopyTx":
		dst, suffix = legacy, "ShallowCopyTx"
	case "SingleType", "TxInType", "TxOutType", "TxInPointerType", "TxOutPointerType":
		dst, suffix = legacy, symbol
	case script + "calcSignatureHash":
		dst, suffix = legacy, "CalcSignatureHash"
	case binarySerializer:
		fmt.Fprintln(serializer, "\n/-- Address of the buffer channel slot before runtime initialization. -/")
		fmt.Fprintf(serializer, "def %sBinarySerializer : BitVec 64 := %#x\n", t.name, s.Value)
		return
	case zeroBase:
		fmt.Fprintln(serializer, "\n/-- Address used for the zero-sized byte order receiver. -/")
		fmt.Fprintf(serializer, "def %sZeroBase : BitVec 64 := %#x\n", t.name, s.Value)
		return
	case littleEndianITab:
		dst, suffix = serializer, "LittleEndianITab"
	case goFastUint32.Name, goSizeUint32.Name:
		dst, suffix = binaryWriter, symbol
	case goFastInt32.Name, goSizeInt32.Name:
		dst, suffix = taproot, symbol
	case goLowHash.Name, goHighHash.Name:
		dst, suffix = amounts, symbol
	case "encoding/binary.intDataSize":
		dst, suffix = binaryWriter, "BinaryDataSize"
	case "encoding/binary.encodeFast":
		dst, suffix = binaryWriter, "BinaryFast"
	case "encoding/binary.(*littleEndian).PutUint32":
		dst, suffix = binaryWriter, "PutUint32"
	case "encoding/binary.Write":
		dst, suffix = serializer, "BinaryWrite"
	case "encoding/binary.Write-tramp0":
		dst, suffix = serializer, "BinaryWriteTrampoline"
	case "runtime.selectnbrecv":
		dst, suffix = serializer, "SelectRecv"
	case "runtime.selectnbsend":
		dst, suffix = serializer, "SelectSend"
	case "runtime.selectnbrecv-tramp0":
		dst, suffix = serializer, "SelectRecvTrampoline"
	case "runtime.selectnbsend-tramp0":
		dst, suffix = serializer, "SelectSendTrampoline"
	case "ShaDigestType", "ShaDigestPointerType", "WriterType", "Uint32Type":
		dst, suffix = serializer, symbol
	case shaDigest + "(*Digest).Reset":
		dst, suffix = serializer, "ShaReset"
	case shaDigest + "(*Digest).Sum":
		dst, suffix = serializer, "ShaSum"
	case shaDigest + "(*Digest).Write":
		dst, suffix = serializer, "ShaWrite"
	case "runtime.typeAssert":
		dst, suffix = serializer, "TypeAssert"
	case hashITab:
		dst, suffix = serializer, "HashITab"
	case writerITab:
		dst, suffix = serializer, "WriterITab"
	case writerAssert:
		dst, suffix = serializer, "WriterAssert"
	case emptyAssertCache:
		fmt.Fprintln(serializer, "\n/-- Address of the initial zero-filled type assertion cache. -/")
		fmt.Fprintf(serializer, "def %sEmptyAssertCache : BitVec 64 := %#x\n", t.name, s.Value)
		return
	case script + "calcSignatureHash.func1":
		dst, suffix = serializer, "CalcSignatureHashFunc"
	case doubleHashRaw:
		dst, suffix = serializer, "DoubleHashRaw"
	case doubleHashRaw + "-tramp0":
		dst, suffix = serializer, "DoubleHashRawTrampoline"
	case wire + "(*MsgTx).BtcEncode":
		dst, suffix = serializer, "TxEncode"
	case wire + "(*MsgTx).BtcEncode-tramp0":
		dst, suffix = serializer, "TxEncodeTrampoline"
	case wire + "(*MsgTx).BtcEncode.deferwrap1":
		dst, suffix = serializer, "TxEncodeDefer"
	case wire + "(*MsgTx).btcEncode":
		dst, suffix = serializer, "TxEncodeBody"
	case wire + "binaryFreeList.Return":
		dst, suffix = serializer, "ReturnBuffer"
	case wire + "writeOutPointBuf":
		dst, suffix = serializer, "WriteOutPointBuf"
	case wire + "writeTxInBuf":
		dst, suffix = serializer, "WriteTxInBuf"
	case wire + "WriteTxOutBuf":
		dst, suffix = serializer, "WriteTxOutBuf"
	case wire + "WriteVarIntBuf":
		dst, suffix = serializer, "WriteVarIntBuf"
	case wire + "WriteVarBytesBuf":
		dst, suffix = serializer, "WriteVarBytesBuf"
	case script + "verifySigCheck":
		dst, suffix = check, "VerifySigCheck"
	case scriptCrypto + "ECDSAVerify":
		dst, suffix = check, "ECDSAVerify"
	case script + "checkSignature":
		dst, suffix = legacy, "CheckSignature"
	case "runtime.memmove":
		dst, suffix = legacy, "Memmove"
	case "runtime.memmove-tramp1":
		dst, suffix = legacy, "MemmoveTrampoline"
	case "runtime.memequal":
		dst, suffix = stack, "MemEqual"
	case script + "opcodeHash160":
		dst, suffix = stack, "OpcodeHash160"
	case scriptCrypto + "Hash160":
		dst, suffix = stack, "Hash160"
	case scriptCrypto + "Ripemd160":
		dst, suffix = stack, "Ripemd160"
	case ripemdDigest + "Write":
		dst, suffix = stack, "RipemdWrite"
	case ripemdDigest + "Sum":
		dst, suffix = stack, "RipemdSum"
	case "crypto/sha256.Sum256":
		dst, suffix = stack, "Sha256"
	case "crypto/sha256.Sum256-tramp0":
		dst, suffix = stack, "Sha256Trampoline"
	case "runtime.concatstring2":
		dst, suffix = stack, "ConcatString2"
	case "memeqbody":
		dst, suffix = stack, "MemEqualBody"
	case "DigestType", "TrueType", "EqualVerifyName", "VerifyFailed", goExecute.Name:
		dst, suffix = stack, symbol
	case script + "(*stack).nipN":
		dst, suffix = spend, "NipN"
	case "runtime.newobject":
		dst, suffix = spend, "NewObject"
	case "runtime.makeslice":
		dst, suffix = spend, "MakeSlice"
	case "runtime.morestack_noctxt.abi0", "runtime.morestack_noctxt":
		dst, suffix = spend, "MoreStackNoCtxt"
	case "runtime.morestack.abi0":
		dst, suffix = spend, "MoreStack"
	case coreLegacyOne:
		dst, suffix = coreHash, "LegacyOne"
	case coreLegacyOneSlot, coreContextGOT, "InverseFive", "InverseThirteen", "Sha256IV", "Ripemd160IV":
		dst, suffix = coreHash, symbol
	case coreShaCtor:
		dst, suffix = coreHash, "Sha256Ctor"
	case coreShaWrite:
		dst, suffix = coreHash, "Sha256Write"
	case coreShaFinalize:
		dst, suffix = coreHash, "Sha256Finalize"
	case coreRipemdCtor:
		dst, suffix = coreHash, "Ripemd160Ctor"
	case coreRipemdWrite:
		dst, suffix = coreHash, "Ripemd160Write"
	case coreRipemdFinalize:
		dst, suffix = coreHash, "Ripemd160Finalize"
	case coreSha1Ctor:
		dst, suffix = coreSha1, "Sha1Ctor"
	case coreSha1Write:
		dst, suffix = coreSha1, "Sha1Write"
	case coreSha1Finalize:
		dst, suffix = coreSha1, "Sha1Finalize"
	case coreCheckLockTime:
		dst, suffix = coreTimelock, "CheckLockTime"
	case coreCheckSequence:
		dst, suffix = coreTimelock, "CheckSequence"
	case coreOpSuccess:
		dst, suffix = coreTapscript, "IsOpSuccess"
	case eval:
		dst, suffix = interpreter, "EvalScript"
	case eval + ".cold":
		dst, suffix = interpreter, "EvalScriptCold"
	case scriptNum:
		dst, suffix = interpreter, "ScriptNum"
	case isWitnessProgram:
		dst, suffix = interpreter, "IsWitnessProgram"
	case isPayToScriptHash:
		dst, suffix = interpreter, "IsPayToScriptHash"
	case evalCheckSig:
		dst, suffix = coreSignature, "EvalCheckSig"
	case buildSignatureScript:
		dst, suffix = coreSignature, "BuildSignatureScript"
	case prevectorInsert:
		dst, suffix = coreSignature, "PrevectorInsert"
	case prevectorChange:
		dst, suffix = coreSignature, "PrevectorChange"
	case "malloc@plt":
		dst, suffix = coreSignature, "MallocPLT"
	case "memcpy@plt":
		dst, suffix = coreSignature, "MemcpyPLT"
	case "free@plt":
		dst, suffix = coreSignature, "FreePLT"
	case findAndDelete:
		dst, suffix = coreSignature, "FindAndDelete"
	case checkSignatureEncoding:
		dst, suffix = coreSignature, "CheckSignatureEncoding"
	case isValidSignatureEncoding:
		dst, suffix = coreSignature, "IsValidSignatureEncoding"
	case checkPubKeyEncoding:
		dst, suffix = coreSignature, "CheckPubKeyEncoding"
	case checkECDSASignature:
		dst, suffix = coreSignature, "CheckECDSASignature"
	case coreWriteCompactSize:
		dst, suffix = coreCompact, "WriteCompactSize"
	case coreOutputWriter:
		dst, suffix = coreWriter, "OutputWriter"
	case coreIsPushOnly:
		dst, suffix = coreScript, "IsPushOnly"
	case coreIsPushOnlyFrom:
		dst, suffix = coreScript, "IsPushOnlyFrom"
	case readNumber:
		dst, suffix = coreOpcode, "ReadNumber"
	case stackPush:
		dst, suffix = coreOpcode, "StackPush"
	case stackRange:
		dst, suffix = coreOpcode, "StackRange"
	case coreVerifyWitnessProgram:
		dst, suffix = coreWitness, "VerifyWitnessProgram"
	case coreExecuteWitnessScript:
		dst, suffix = coreWitness, "ExecuteWitnessScript"
	case coreStackResize:
		dst, suffix = coreWitness, "StackResize"
	case coreVectorRelease:
		dst, suffix = coreWitness, "VectorRelease"
	case coreIsPayToAnchor:
		dst, suffix = coreWitness, "IsPayToAnchor"
	case coreScriptInsert:
		dst, suffix = coreWitness, "ScriptInsert"
	case coreShaReset:
		dst, suffix = coreWriter, "Sha256Reset"
	case coreSignatureHash:
		dst, suffix = coreSignature, "SignatureHash"
	case coreVerifyECDSASignature:
		dst, suffix = coreSignature, "VerifyECDSASignature"
	case corePubKeyVerify:
		dst, suffix = coreSignature, "PubKeyVerify"
	case coreParseDerLax:
		dst, suffix = coreSignature, "ParseDerLax"
	case coreSecpPubKeyParse:
		dst, suffix = coreSignature, "SecpPubKeyParse"
	case coreSecpParseCompact:
		dst, suffix = coreSignature, "SecpParseCompact"
	case coreSecpSignatureNormalize:
		dst, suffix = coreSignature, "SecpSignatureNormalize"
	case coreSecpVerify:
		dst, suffix = coreSignature, "SecpVerify"
	case coreSecpContextSlot:
		dst, suffix = coreSignature, "SecpContextSlot"
	case coreSecpContext:
		dst, suffix = coreSignature, "SecpContext"
	case transactionCheckerVTable:
		dst, suffix = coreSignature, "TransactionCheckerVTable"
	case popStack:
		dst, suffix = coreStack, "PopStack"
	case falseVector, trueVector:
		suffix := "FalseVector"
		if symbol == trueVector {
			suffix = "TrueVector"
		}
		fmt.Fprintf(coreStack, "\n/-- Linked address of the %d-byte %s in BSS. -/\n", s.Size, symbol)
		fmt.Fprintf(coreStack, "def %s%s : BitVec 64 := %#x\n", t.name, suffix, s.Value)
		return
	case stackMove:
		dst, suffix = interpreter, "StackMove"
	case stackCopy:
		dst, suffix = interpreter, "StackCopy"
	case acquire:
		dst, suffix = spend, "GuardAcquire"
	case release:
		dst, suffix = spend, "GuardRelease"
	case "memcmp@plt":
		dst, suffix = spend, "MemcmpPLT"
	case "memset@plt":
		dst, suffix = spend, "MemsetPLT"
	case "memmove@plt":
		dst, suffix = spend, "MemmovePLT"
		if t.machine == elf.EM_X86_64 {
			dst = move
		}
	case emptyWitness, witnessGuard, zeroGuard, oneGuard, falseGuard, trueGuard:
		suffix := map[string]string{
			emptyWitness: "EmptyWitness", witnessGuard: "WitnessGuard",
			zeroGuard: "ZeroGuard", oneGuard: "OneGuard",
			falseGuard: "FalseGuard", trueGuard: "TrueGuard",
		}[symbol]
		fmt.Fprintf(spend, "\n/-- Linked address of %s before the loader bias. -/\n", symbol)
		fmt.Fprintf(spend, "def %s%s : BitVec 64 := %#x\n", t.name, suffix, s.Value)
		return
	case verify:
		dst, suffix = spend, "VerifyScript"
	case verify + ".cold":
		dst, suffix = spend, "VerifyScriptCold"
	case getScriptOp:
		suffix = "GetOp"
	case getSigOpCount:
		suffix = "SigOps"
	case operatorNew:
		suffix = "OperatorNew"
	case sizedDelete:
		suffix = "SizedDelete"
	default:
		if name, ok := lookup(segwitSymbols, symbol); ok {
			dst, suffix = segwit, name
			break
		}
		if name, ok := lookup(taprootSymbols, symbol); ok {
			dst, suffix = taproot, name
			break
		}
		if name, ok := lookup(savedSymbols, symbol); ok {
			dst, suffix = saved, name
			break
		}
		if name, ok := lookup(multisigSymbols, symbol); ok {
			dst, suffix = multisig, name
			break
		}
		if name, ok := lookup(wireSymbols, symbol); ok {
			dst, suffix = writers, name
			break
		}
		if name, ok := lookup(tagSymbols, symbol); ok {
			if symbol == precomputedTags || symbol == zeroValue {
				fmt.Fprintf(tags, "\n/-- Linked address of the %d-byte %s in BSS. -/\n", s.Size, symbol)
				fmt.Fprintf(tags, "def %s%s : BitVec 64 := %#x\n", t.name, name, s.Value)
				return
			}
			dst, suffix = tags, name
			break
		}
		if name, ok := lookup(growSymbols, symbol); ok {
			dst, suffix = growth, name
			break
		}
		if name, ok := lookup(amountSymbols, symbol); ok {
			dst, suffix = amounts, name
			break
		}
		if name, ok := lookup(sigHashesSymbols, symbol); ok {
			dst, suffix = hashes, name
			break
		}
		if name, ok := lookup(finalDataSymbols, symbol); ok {
			dst, suffix = finals, name
			break
		}
		if name, ok := lookup(sigCacheSymbols, symbol); ok {
			dst, suffix = sigCache, name
			break
		}
		if name, ok := lookup(sigCacheCallSymbols, symbol); ok {
			dst, suffix = cacheCalls, name
			break
		}
		if name, ok := lookup(sigCacheTrampolines, symbol); ok {
			dst, suffix = cacheCalls, name
			break
		}
		if name, ok := lookup(handlerSymbols, symbol); ok {
			dst, suffix = handler, name
			break
		}
		if name, ok := lookup(programSymbols, symbol); ok {
			dst, suffix = program, name
			break
		}
		if name, ok := lookup(sigAddSymbols, symbol); ok {
			dst, suffix = sigAdd, name
			break
		}
		if name, ok := lookup(coreTaprootSymbols, symbol); ok {
			dst, suffix = coreTaproot, name
			break
		}
		if name, ok := lookup(coreCacheSymbols, symbol); ok {
			dst, suffix = coreCache, name
			break
		}
		if name, ok := t.cacheStub(symbol); ok {
			dst, suffix = coreCache, name
			break
		}
		if name, ok := lookup(coreHashers, symbol); ok {
			fmt.Fprintf(coreTaproot, "\n/-- Linked address of the %d-byte %s in BSS. -/\n", s.Size, symbol)
			fmt.Fprintf(coreTaproot, "def %s%s : BitVec 64 := %#x\n", t.name, name, s.Value)
			return
		}
		if name, ok := lookup(stackOpcodeSymbols, symbol); ok {
			dst, suffix = opcodes, name
			break
		}
		if name, ok := lookup(conditionalSymbols, symbol); ok {
			dst, suffix = conditional, name
			break
		}
		switch {
		case allocationType(symbol) || symbol == goDispatch.Name:
			dst, suffix = spend, symbol
		case evalConstant(symbol):
			dst, suffix = interpreter, symbol
		default:
			return
		}
	}
	if trampoline {
		suffix += "Trampoline"
	}
	name := t.name + suffix
	fmt.Fprintf(dst, "\n/-- Linked address of %s. -/\n", s.Name)
	fmt.Fprintf(dst, "def %sBase : BitVec 64 := %#x\n", name, s.Value)
	if suffix == "Opcodes" {
		if len(body) != 256*32 {
			log.Fatalf("%s: expected 256 opcode records of 32 bytes", t.name)
		}
		dst.WriteString("\n/-- Each word contains a complete record, low byte first in memory. -/\n")
		emitRecords(dst, name, body)
		return
	}
	fmt.Fprintf(dst, "\n/-- File-backed bytes of %s in increasing address order. -/\n", s.Name)
	emitBytes(dst, name, body)
}

// Each pinned linker emits 16-byte entries in relocation order. The
// Lean proof checks that the stub reads the slot named by the import.
func pltEntry(machine elf.Machine, name string, relocs []elf.Rela64,
	symbols []elf.Symbol) (int, error) {

	var version string
	var kind uint32
	switch machine {
	case elf.EM_RISCV:
		version, kind = "GLIBC_2.27", uint32(elf.R_RISCV_JUMP_SLOT)
		if strings.HasPrefix(name, "__atomic_") {
			version = "LIBATOMIC_1.0"
		}
	case elf.EM_X86_64:
		version, kind = "GLIBC_2.2.5", uint32(elf.R_X86_64_JMP_SLOT)
		if name == "memcpy" {
			version = "GLIBC_2.14"
		}
	default:
		return 0, fmt.Errorf("unsupported PLT for %v", machine)
	}

	index := -1
	for i, rel := range relocs {
		id := elf.R_SYM64(rel.Info)
		if id == 0 || int(id) > len(symbols) {
			return 0, fmt.Errorf("invalid PLT symbol index %d", id)
		}

		// DynamicSymbols omits the null symbol.
		sym := symbols[id-1]
		if sym.Name != name {
			continue
		}
		if sym.Section != elf.SHN_UNDEF || sym.Version != version ||
			elf.R_TYPE64(rel.Info) != kind ||
			rel.Addend != 0 || index >= 0 {

			return 0, fmt.Errorf("unexpected %s relocation at entry %d", name, i)
		}
		index = i
	}
	if index < 0 {
		return 0, fmt.Errorf("missing %s relocation", name)
	}
	return index, nil
}

// The debug symbols give one name to several local copies of the
// insertion. Rename the copy that VerifyWitnessProgram calls.
func (t target) scriptInsert(table []elf.Symbol) elf.Symbol {
	addr := uint64(0x827d20)
	if t.machine == elf.EM_RISCV {
		addr = 0x647d74
	}
	var found []elf.Symbol
	for _, sym := range table {
		if sym.Name == prevectorInsert && sym.Value == addr {
			found = append(found, sym)
		}
	}
	if len(found) != 1 {
		log.Fatalf("%s: found %d script insertions at %#x", t.name, len(found), addr)
	}
	found[0].Name = coreScriptInsert
	return found[0]
}

// Bind the imported function by its stub in the hashed executable.
func (t target) libraryStub(f *elf.File, dst *bytes.Buffer, name, suffix string) elf.Symbol {
	header := uint64(32)
	if f.Machine == elf.EM_X86_64 {
		header = 16
	}

	var plt *elf.Section
	var section elf.SectionIndex
	for i, s := range f.Sections {
		if s.Name == ".plt" {
			plt, section = s, elf.SectionIndex(i)
			break
		}
	}
	rela := f.Section(".rela.plt")
	if plt == nil || rela == nil || rela.Type != elf.SHT_RELA ||
		rela.Entsize != 24 || rela.Size%24 != 0 ||
		plt.Entsize != 16 || plt.Size != header+16*(rela.Size/24) ||
		int(rela.Link) >= len(f.Sections) || f.Sections[rela.Link] != f.Section(".dynsym") {

		log.Fatalf("unexpected %v PLT layout", f.Machine)
	}

	relocs := make([]elf.Rela64, rela.Size/24)
	if err := binary.Read(rela.Open(), f.ByteOrder, relocs); err != nil {
		log.Fatal(err)
	}
	index := must(pltEntry(f.Machine, name, relocs, must(f.DynamicSymbols())))
	fmt.Fprintf(dst, "\n/-- Linked address of the dynamic %s jump slot. -/\n", name)
	fmt.Fprintf(dst, "def %s%sSlot : BitVec 64 := %#x\n", t.name, suffix, relocs[index].Off)

	return elf.Symbol{
		Name:    name + "@plt",
		Section: section,
		Info:    byte(elf.STT_FUNC),
		Value:   plt.Addr + header + 16*uint64(index),
		Size:    16,
	}
}

func (t target) bind(root string, inventory, images, segments, tokenizer, spend, interpreter, pushOnly, witness, stack, signature, legacy, check, serializer, binaryWriter, move, coreHash, coreStack, coreSignature, coreCompact, coreWriter, segwit, taproot, saved, multisig, program, sigAdd, coreTaproot, coreScript, coreOpcode, opcodes, handler, coreWitness, coreSha1, coreTimelock, coreTapscript, conditional, writers, tags, growth, amounts, hashes, interfaces, finals, sigCache, cacheCalls, coreCache *bytes.Buffer) {
	path := filepath.Join(root, t.path)
	f, raw := t.read(path, t.digest)
	t.loads(f, raw, segments)
	names, symbols := btcdSymbols, f
	if t.debugDigest != "" {
		debug, data := t.read(path+".dbg", t.debugDigest)
		link := must(f.Section(".gnu_debuglink").Data())
		if !debugMatches(link, data) {
			log.Fatalf("%s: debug link mismatch", path)
		}
		names, symbols = coreSymbols, debug
		if t.machine == elf.EM_X86_64 {
			names = append(names, verify+".cold", eval+".cold")
		}
		for _, table := range [][]image{coreTaprootSymbols, coreHashers, coreCacheSymbols} {
			for _, entry := range table {
				names = append(names, entry.symbol)
			}
		}
	} else if t.machine == elf.EM_RISCV {
		names = append(names, rv64Trampolines...)
		for _, entry := range sigCacheTrampolines {
			names = append(names, entry.symbol)
		}
	}
	if t.debugDigest == "" {
		for _, table := range [][]image{segwitSymbols, taprootSymbols, savedSymbols, multisigSymbols, programSymbols, sigAddSymbols, stackOpcodeSymbols, handlerSymbols, conditionalSymbols, wireSymbols, tagSymbols, growSymbols, finalDataSymbols, sigCacheSymbols, sigCacheCallSymbols} {
			for _, entry := range table {
				names = append(names, entry.symbol)
			}
		}
	}
	table := must(symbols.Symbols())
	var constants []elf.Symbol
	var relocs []elf.Rela64
	if t.debugDigest != "" {
		relocs = t.dynamicRelocations(f)
		for _, stub := range []elf.Symbol{
			t.mallocStub(f, coreSignature, relocs),
			t.libraryStub(f, coreSignature, "free", "Free"),
		} {
			names = append(names, stub.Name)
			table = append(table, stub)
		}
		for _, stub := range t.cacheImports(f, coreCache, relocs) {
			names = append(names, stub.Name)
			table = append(table, stub)
		}
		constants = evalConstants
		if t.machine == elf.EM_RISCV {
			// Each RV64 GOT load has a unique relative relocation to its named object.
			var got elf.SectionIndex
			for i, section := range f.Sections {
				if section.Name == ".got" {
					got = elf.SectionIndex(i)
					break
				}
			}
			if got == elf.SHN_UNDEF {
				log.Fatalf("%s: missing .got section", path)
			}
			for _, ref := range []struct {
				slot, target, name string
				address            uint64
			}{
				{coreLegacyOneSlot, coreLegacyOne, "LegacyOne", 0xd04f38},
				{coreContextGOT, coreSecpContextSlot, "SecpContextGOT", 0xd071f8},
			} {
				slot := elf.Symbol{Name: ref.slot, Value: ref.address, Size: 8, Info: byte(elf.STT_OBJECT), Section: got}
				addr := must(relativeTarget(t.machine, slot.Value, t.symbol(table, ref.target).Value, relocs))
				fmt.Fprintf(coreHash, "\n/-- The relative relocation for %s names this address before load bias. -/\n", ref.name)
				fmt.Fprintf(coreHash, "def %s%sTarget : BitVec 64 := %#x\n", t.name, ref.name, addr)
				names = append(names, slot.Name)
				table = append(table, slot)
			}
		}
		if t.machine == elf.EM_RISCV {
			for _, stub := range []elf.Symbol{
				t.libraryStub(f, spend, "memset", "Memset"),
				t.libraryStub(f, coreSignature, "memcpy", "Memcpy"),
				t.libraryStub(f, spend, "memmove", "Memmove"),
			} {
				names = append(names, stub.Name)
				table = append(table, stub)
			}
		} else {
			constants = amd64Constants
			stub := t.libraryStub(f, move, "memmove", "Memmove")
			names = append(names, stub.Name)
			table = append(table, stub)
		}
		compare := t.libraryStub(f, spend, "memcmp", "Memcmp")
		names = append(names, compare.Name)
		table = append(table, compare)
		names = append(names, scriptNum, stackMove, stackCopy)
		names = append(names, isWitnessProgram, isPayToScriptHash, coreIsPushOnly, coreIsPushOnlyFrom)
		names = append(names, readNumber, stackPush)
		if t.machine == elf.EM_X86_64 {
			names = append(names, stackRange)
		}
		names = append(names, coreVerifyWitnessProgram, coreExecuteWitnessScript, coreStackResize, coreVectorRelease,
			coreIsPayToAnchor)
		insert := t.scriptInsert(table)
		names = append(names, insert.Name)
		table = append(table, insert)
	} else {
		constants = append(constants, verifyText(t.machine)...)
		for _, typ := range allocationTypes {
			constants = append(constants, elf.Symbol{
				Name:  typ.name,
				Value: typ.address(t.machine),
				Size:  typ.descriptorSize(),
			})
		}
		if t.machine == elf.EM_X86_64 {
			names = append(names, "memeqbody")
			constants = append(constants, goDispatch, goExecute, goFastUint32, goSizeUint32,
				goFastInt32, goSizeInt32, goFastInt64, goSizeInt64)
		} else if t.machine == elf.EM_RISCV {
			constants = append(constants, goLowHash, goHighHash)
		}
	}
	var rodata elf.SectionIndex
	for i, section := range f.Sections {
		if section.Name == ".rodata" {
			rodata = elf.SectionIndex(i)
			break
		}
	}
	if rodata == elf.SHN_UNDEF {
		log.Fatalf("%s: missing .rodata section", path)
	}
	for _, sym := range constants {
		sym.Section, sym.Info = rodata, byte(elf.STT_OBJECT)
		names = append(names, sym.Name)
		table = append(table, sym)
	}
	if t.debugDigest == "" {
		for _, sym := range t.parseErrorData(f, raw, table, rodata) {
			names = append(names, sym.Name)
			table = append(table, sym)
		}
	}
	for i, name := range names {
		s := t.symbol(table, name)
		body := must(extract(f, raw, s))
		switch name {
		case hashITab:
			if binary.LittleEndian.Uint64(body[8:]) != shaDigestPointerType.address(t.machine) ||
				binary.LittleEndian.Uint64(body[32:]) != t.symbol(table, shaDigest+"(*Digest).Reset").Value ||
				binary.LittleEndian.Uint64(body[48:]) != t.symbol(table, shaDigest+"(*Digest).Sum").Value ||
				binary.LittleEndian.Uint64(body[56:]) != t.symbol(table, shaDigest+"(*Digest).Write").Value {
				log.Fatalf("%s: unexpected SHA-256 method table", path)
			}
		case writerITab:
			if binary.LittleEndian.Uint64(body) != writerType.address(t.machine) {
				log.Fatalf("%s: unexpected io.Writer descriptor", path)
			}
		case writerAssert:
			if binary.LittleEndian.Uint64(body) != t.symbol(table, emptyAssertCache).Value ||
				binary.LittleEndian.Uint64(body[8:]) != writerType.address(t.machine) ||
				binary.LittleEndian.Uint64(body[16:]) != 1 {
				log.Fatalf("%s: unexpected initial writer assertion", path)
			}
		}
		if name == errorITab && binary.LittleEndian.Uint64(body[8:]) != scriptErrorType.address(t.machine) {
			log.Fatalf("%s: unexpected concrete error type in txscript.Error table", path)
		}
		if name == transactionCheckerVTable {
			t.checkerRelocations(relocs, coreSignature, "TransactionChecker", s,
				t.symbol(table, checkECDSASignature), t.symbol(table, coreVerifyECDSASignature))
		}
		if name == cachingCheckerVTable {
			t.checkerRelocations(relocs, coreCache, "CachingChecker", s,
				t.symbol(table, checkECDSASignature), t.symbol(table, coreCacheSymbols[0].symbol))
		}
		if name == coreSecpContext {
			illegal := t.symbol(table, "secp256k1_default_illegal_callback_fn")
			failure := t.symbol(table, "secp256k1_default_error_callback_fn")
			loaded := must(loadedContext(t.machine, s.Value, body, illegal.Value, failure.Value, relocs))
			fmt.Fprintln(coreSignature, "\n/-- The static context after both callback relocations at zero image bias. -/")
			emitBytes(coreSignature, t.name+"SecpContextLoaded", loaded)
		}
		if name == coreSecpContextSlot {
			addr := must(relativeTarget(t.machine, s.Value, t.symbol(table, coreSecpContext).Value, relocs))
			fmt.Fprintln(coreSignature, "\n/-- The static secp256k1 context pointer before adding the image bias. -/")
			fmt.Fprintf(coreSignature, "def %sSecpContextTarget : BitVec 64 := %#x\n", t.name, addr)
		}
		if allocationType(name) {
			if err := checkAllocationType(t.machine, name, body); err != nil {
				log.Fatalf("%s: %v", path, err)
			}
		}
		hash := "BSS"
		if body != nil {
			hash = fmt.Sprintf("%x", sha256.Sum256(body))
		}
		fmt.Fprintf(inventory, "%s\t%#x\t%d\t%s\t%s\n", t.name, s.Value, s.Size, hash, name)
		if i == 0 {
			fmt.Fprintf(images, "\n/-- Linked virtual address of the %s finality helper before load bias. -/\n", t.name)
			fmt.Fprintf(images, "def %sEntry : BitVec 64 := %#x\n", t.name, s.Value)
			fmt.Fprintf(images, "\n/-- The %s finality instruction bytes in increasing address order. -/\n", t.name)
			emitBytes(images, t.name, body)
		} else {
			t.symbolImage(tokenizer, spend, interpreter, pushOnly, witness, stack, signature, legacy, check, serializer, binaryWriter, move, coreHash, coreStack, coreSignature, coreCompact, coreWriter, segwit, taproot, saved, multisig, program, sigAdd, coreTaproot, coreScript, coreOpcode, opcodes, handler, coreWitness, coreSha1, coreTimelock, coreTapscript, conditional, writers, tags, growth, amounts, hashes, interfaces, finals, sigCache, cacheCalls, coreCache, s, body)
		}
	}
	fmt.Printf("%s %s, %d symbols\n", t.name, t.digest, len(names))
}

func main() {
	log.SetFlags(0)
	write := flag.Bool("write", false, "regenerate the inventory and Lean images from the pinned files")
	flag.Parse()
	if flag.NArg() != 1 {
		log.Fatal("usage: go -C Verification/ISA run . [-write] ABSOLUTE_ARTIFACT_DIRECTORY")
	}
	var inventory, images, segments, tokenizer, spend, interpreter, pushOnly, witness, stack, signature, legacy, check, serializer, binaryWriter, move, hash, coreStack, coreSignature, coreCompact, coreWriter, segwit, taproot, saved, multisig, program, sigAdd, coreTaproot, coreScript, coreOpcode, opcodes, handler, coreWitness, coreSha1, coreTimelock, coreTapscript, conditional, writers, tags, growth, amounts, hashes, interfaces, finals, sigCache, cacheCalls, coreCache bytes.Buffer
	segments.WriteString("target\taddress\tfile_offset\tflags\tfile_bytes\tzero_bytes\tfile_sha256\n")
	inventory.WriteString("target\taddress\tbytes\tsha256\tsymbol\n")
	images.WriteString(`/-!
  # Finality in the four linked executables

  Verification/ISA generates these images from file-backed executable segments.
  Core addresses are relative to the loader's base. The btcd binaries have fixed addresses.
-/

namespace BtcLean.Impl.ISA.FinalityImages
`)
	tokenizer.WriteString(`/-!
  # Tokenizers, OP_SUCCESS scans and sigop counters in the linked binaries

  Verification/ISA copies each symbol from its load segment. The pointer
  slot and runtime write barrier state have no file-backed contents.
  Core addresses are relative to the loader's base.
-/

namespace BtcLean.Impl.ISA.TokenizerImages
`)
	spend.WriteString(`/-!
  # Linked Script spend entry points

  Verification/ISA extracts linked functions, Go allocation type descriptors
  and the x86-64 Go dispatch table. Both Core targets include the
  memcmp PLT stub and relocation slot. Core addresses require the loader bias.
-/

namespace BtcLean.Impl.ISA.SpendImages
`)
	pushOnly.WriteString(`/-!
  # Linked btcd push-only scans

  Verification/ISA extracts both functions from executable load segments.
-/

namespace BtcLean.Impl.ISA.SpendImages
`)
	witness.WriteString(`/-!
  # Linked btcd witness program helpers

  Verification/ISA extracts the constructor helper and the two
  exported witness recognizers from executable load segments.
-/

namespace BtcLean.Impl.ISA.SpendImages
`)
	stack.WriteString(`/-!
  # Linked btcd stack helpers

  Verification/ISA extracts DupN, opcodeHash160, scriptcrypto.Hash160,
  scriptcrypto.Ripemd160, crypto/sha256.Sum256 and the RV64 SHA-256
  trampoline from executable load segments. It also binds the RIPEMD-160
  Write and Sum methods in executable memory and the allocation
  type in .rodata. Both pins include opcodeEqualVerify, opcodeEqual,
  abstractVerify, opcodeCheckSig, runtime.memequal and runtime.concatstring2.
  The x86-64 pin includes memeqbody and the executeOpcode table.
  Both include the two failure strings and the one-byte array type.
-/

namespace BtcLean.Impl.ISA.SpendImages
`)
	signature.WriteString(`/-!
  # Linked btcd base signature helpers

  Verification/ISA extracts the signature and key checks, base
  verifier construction, parsing and verification methods from
  the executable segments of the two pinned btcd binaries.
  The error interface, its string header and table, and the message
  come from file-backed data before any runtime writes.
  The two txscript.Error type descriptors identify the destination
  of the linked errors.As call and the concrete type it tests.
-/

namespace BtcLean.Impl.ISA.SpendImages
`)
	check.WriteString(`/-!
  # Linked btcd ECDSA dispatch

  Both pinned btcd binaries pass the public key, signature and
  transaction digest through verifySigCheck to the crypto service.
  These images bind the two functions to executable bytes.
-/

namespace BtcLean.Impl.ISA.SpendImages
`)
	binaryWriter.WriteString(`/-!
  # Linked uint32 helpers in the btcd signing callback

  The callback writes the signature hash type after the modified
  transaction. These helpers measure the value, encode it and
  dispatch the little-endian uint32 store through the method table.
  On x86-64 both switch entries come from the read-only segment.
-/

namespace BtcLean.Impl.ISA.SpendImages
`)
	serializer.WriteString(`/-!
  # Linked btcd legacy serialization helpers

  The callback passed to DoubleHashRaw writes the modified transaction
  and the four-byte hash type. These images bind its code, the hash
  driver and the wire writers in each pinned executable. They include
  the RV64 linker trampolines for DoubleHashRaw and BtcEncode.
  The method table and digest descriptors identify the concrete writer.
  The writable assertion records its initial bytes before Go updates it.
  The pool slot starts at zero. Its initialized channel belongs to the
  runtime state. The callback uses a uint32 and the little-endian table.
-/

namespace BtcLean.Impl.ISA.SpendImages
`)
	legacy.WriteString(`/-!
  # Linked btcd legacy verification helpers

  Verification/ISA extracts the signature removal and script operations,
  legacy digest and signature check, transaction copy, and memmove
  entries from both pinned executables. It also binds the 32-byte
  array type used for SINGLE without a corresponding output and the
  four element descriptors used to copy the transaction.
-/

namespace BtcLean.Impl.ISA.SpendImages
`)
	segwit.WriteString(`/-!
  # Linked btcd version-zero witness signing

  Verification/ISA extracts the witness signature hash, its writer
  callback and the callback that hashes one output under SINGLE.
  The midstate constructor, its prevout, sequence and output hashes
  and the witness verifier come from the same two executables, as do
  the two array descriptors for the callback's scratch buffers.
-/

namespace BtcLean.Impl.ISA.SpendImages
`)
	saved.WriteString(`/-!
  # Linked btcd helpers for the saved P2SH stack

  Verification/ISA extracts getStack, setStack and the runtime's
  growslice from the two pinned btcd binaries. Step calls the first
  two around the locking script of a P2SH output.
-/

namespace BtcLean.Impl.ISA.SpendImages
`)
	multisig.WriteString(`/-!
  # Linked btcd OP_CHECKMULTISIG

  Verification/ISA extracts opcodeCheckMultiSig, the integer pop and its
  decoder from the two pinned btcd binaries. The opcode keeps every
  signature in a heap record, so both record descriptors come along.
-/

namespace BtcLean.Impl.ISA.SpendImages
`)
	writers.WriteString(`/-!
  # Linked btcd buffer returns of the wire writers

  Verification/ISA extracts the deferred functions of WriteVarBytes, WriteTxOut
  and WriteOutPoint from the two pinned btcd binaries. Each one offers the
  buffer of its writer to the channel binarySerializer.
-/

namespace BtcLean.Impl.ISA.SpendImages
`)
	tags.WriteString(`/-!
  # Linked btcd code and data of chainhash.TaggedHash

  Verification/ISA extracts these ranges from the two pinned btcd binaries.
  TaggedHash looks its tag up in the map precomputedTags, whose values are the
  SHA-256 digests of the keys. The package initialization fills the map. The
  lookup returns the address of zeroVal for an unknown key. TaggedHash copies
  its result with Hash.SetBytes.
-/

namespace BtcLean.Impl.ISA.SpendImages
`)
	amounts.WriteString(`/-!
  # Linked btcd code and data for the integers of encoding/binary

  Verification/ISA extracts these ranges from the two pinned btcd binaries.
  calcHashInputAmounts passes each amount to binary.Write as an int64. On x86-64
  the two jump tables of encoding/binary select the case of this type. On RV64
  the two switches compare the hash of a type with constants, and two of them on
  the way to the case of int32 are in memory.
-/

namespace BtcLean.Impl.ISA.SpendImages
`)
	hashes.WriteString(`/-!
  # Linked btcd type descriptor of the transaction hashes

  Verification/ISA extracts this descriptor from the two pinned btcd binaries.
  newTxSigHashes asks the allocator for an object of this type.
-/

namespace BtcLean.Impl.ISA.SpendImages
`)
	interfaces.WriteString(`/-!
  # Linked btcd descriptor for the comparison of two errors

  Verification/ISA extracts these ranges from the two pinned btcd binaries.
  runtime.ifaceeq reads the type descriptor of the error that errors.New made.
-/

namespace BtcLean.Impl.ISA.SpendImages
`)
	growth.WriteString(`/-!
  # Linked btcd code for the growth of a bytes.Buffer

  Verification/ISA extracts these ranges from the two pinned btcd binaries. The
  methods Write and WriteByte call grow if the slice of the buffer is too short.
  If neither a first array of 64 bytes nor the old array is large enough, grow
  calls growSlice. That method defers a function that turns a panic of the
  allocator into bytes.ErrTooLarge.
-/

namespace BtcLean.Impl.ISA.SpendImages
`)
	sigCache.WriteString(`/-!
  # Linked btcd signature cache

  Verification/ISA extracts the method checkSignature of SigCache and the two
  methods that it calls, Exists and Add, from the two pinned btcd binaries.
  checkSignature calls the method when the engine has a signature cache. The
  images identify their addresses and bytes. They make no claim about their
  behavior.
-/

namespace BtcLean.Impl.ISA.SpendImages
`)
	cacheCalls.WriteString(`/-!
  # The functions behind btcd's signature cache

  Verification/ISA extracts these ranges from the two pinned btcd binaries.
  Exists and Add of the signature cache take a lock of the package sync and use
  a Go map. Add releases the lock through a deferred call, which the compiler
  wraps in a function of its own. On RV64 the calls go through trampolines of
  the linker.
-/

namespace BtcLean.Impl.ISA.SpendImages
`)
	finals.WriteString(`/-!
  # Linked btcd functions for a witness program in a redeem script

  Verification/ISA extracts finalOpcodeData and canonicalDataPushScript from the
  two pinned btcd binaries. buildWitnessProgram calls the first one to get the
  redeem script of a P2SH input from the unlocking script, and the second one to
  check that the unlocking script is the canonical push of that script.
-/

namespace BtcLean.Impl.ISA.SpendImages
`)
	handler.WriteString(`/-!
  # Linked btcd handlers of the numeric, hash and timelock opcodes

  Verification/ISA extracts the handlers from the two pinned btcd binaries,
  together with the two hash functions that only these handlers call. The
  opcodes that push a constant, do nothing or fail have no handler of their
  own. Their code is part of dispatchOpcode and executeOpcode.
-/

namespace BtcLean.Impl.ISA.SpendImages
`)
	program.WriteString(`/-!
  # Linked btcd witness program verifier

  Verification/ISA extracts verifyWitnessProgram from the two pinned btcd
  binaries, along with the helper that writes a P2PKH script for a 20-byte
  program and the lookup of the spent output in the constructor.
-/

namespace BtcLean.Impl.ISA.SpendImages
`)
	sigAdd.WriteString(`/-!
  # Linked btcd OP_CHECKSIGADD

  Verification/ISA extracts opcodeCheckSigAdd from the two pinned btcd
  binaries. The images identify its address and bytes. They make no
  claim about its behavior.
-/

namespace BtcLean.Impl.ISA.SpendImages
`)
	opcodes.WriteString(`/-!
  # Linked btcd stack opcodes

  Verification/ISA extracts the stack methods and the opcode functions that
  rearrange, copy or move stack items from the two pinned btcd binaries.
  nipN calls runtime.typedslicecopy when it removes an item below the top.
-/

namespace BtcLean.Impl.ISA.SpendImages
`)
	conditional.WriteString(`/-!
  # Linked btcd conditional opcodes

  Verification/ISA extracts the functions that open a conditional from the two
  pinned btcd binaries. dispatchOpcode reaches the concatenation of four
  strings through a second trampoline on RV64.
-/

namespace BtcLean.Impl.ISA.SpendImages
`)
	taproot.WriteString(`/-!
  # Linked btcd Taproot signing and commitment helpers

  Verification/ISA extracts the BIP341 signature hash with its
  extensions, the key and script path verifiers, the leaf commitment
  check and the functions at the Schnorr boundary from the two
  pinned btcd binaries. The images identify call targets and bytes.
  They make no claim about any digest or signature verdict.
-/

namespace BtcLean.Impl.ISA.SpendImages
`)
	coreCompact.WriteString(`/-!
  # Core's CompactSize writer for HashWriter

  The legacy signature path writes transaction counts to a SHA-256
  receiver. These functions bind the two linked implementations to
  the executable bytes in the pinned Linux images.
-/

namespace BtcLean.Impl.ISA.EvalImages
`)
	coreWriter.WriteString(`/-!
  # Core's output writer and SHA-256 reset

  The legacy signing path writes the amount and locking script of
  each output and resets the receiver for the second SHA-256 pass.
  These definitions bind both helpers to their linked Linux images.
-/

namespace BtcLean.Impl.ISA.EvalImages
`)
	coreScript.WriteString(`/-!
  # Core's test for scripts that only push data

  VerifyScript applies this test to the unlocking script of a script
  hash. The member without an argument passes the start of the script to
  the overload that reads the tokens.
-/

namespace BtcLean.Impl.ISA.EvalImages
`)
	coreOpcode.WriteString(`/-!
  # Helpers of Core's opcode handlers

  The first helper reads a Script number from a stack element. The second
  one copies a byte vector to the top of the stack. On x86-64 the check of
  a stack index is a function of its own.
-/

namespace BtcLean.Impl.ISA.EvalImages
`)
	coreWitness.WriteString(`/-!
  # Core's execution of witness programs

  VerifyWitnessProgram selects the script of a witness program and
  ExecuteWitnessScript runs it on a copy of the witness stack. The
  insertion writes the opcodes of the key hash script. VerifyScript
  leaves one row on its own stack with the resize. It releases the
  vector for a program inside P2SH with a destructor. VerifyWitnessProgram
  tests a program without a rule for the pay-to-anchor form.
-/

namespace BtcLean.Impl.ISA.EvalImages
`)
	coreSignature.WriteString(`/-!
  # Linked Bitcoin Core EvalChecksig helpers

  Verification/ISA extracts the linked helpers and the transaction
  checker table from both Core executables. The table bytes precede
  relocation. The loader adds the image bias to each RELA addend.
-/

namespace BtcLean.Impl.ISA.EvalImages
`)
	coreTaproot.WriteString(`/-!
  # Linked Bitcoin Core Taproot functions

  Verification/ISA extracts the BIP341 signature hash, the Schnorr
  signature check, the leaf commitment functions and three libsecp256k1
  entry points from both Core executables. The four tagged hashers live
  in zero-filled memory, so only their addresses come from the files.
  The images make no claim about any digest or signature verdict.
-/

namespace BtcLean.Impl.ISA.EvalImages

set_option maxRecDepth 4096
`)
	coreStack.WriteString(`/-!
  # Linked Core stack removal and Boolean vectors

  Verification/ISA extracts popstack from executable bytes on both pins.
  It checks the two vector symbols against the writable zero-fill region.
  The loader adds the image bias. The addresses say nothing about the
  vectors' contents after initialization.
-/

namespace BtcLean.Impl.ISA.EvalImages
`)
	hash.WriteString(`/-!
  # Linked Bitcoin Core hash functions

  Verification/ISA extracts the constructor, Write and Finalize
  bodies for SHA-256 and RIPEMD-160 from executable load segments.
  The x86-64 constructors also load initial words from .rodata.
  Both executables contain the legacy SINGLE digest. RV64 loads its
  address through a relocated word and reads the two size multipliers
  from the same read-only segment as the digest.
-/

namespace BtcLean.Impl.ISA.EvalImages

set_option maxRecDepth 4096
`)
	coreSha1.WriteString(`/-!
  # Core's SHA-1 functions

  OP_SHA1 calls the constructor, Write and Finalize of CSHA1. The compression
  function that they call is not part of these images.
-/

namespace BtcLean.Impl.ISA.EvalImages
`)
	coreTapscript.WriteString(`/-!
  # Core's test for OP_SUCCESS

  ExecuteWitnessScript calls this function for every opcode of a tapscript
  before it runs the script.
-/

namespace BtcLean.Impl.ISA.EvalImages
`)
	coreCache.WriteString(`/-!
  # Core's transaction checker with a signature cache

  CScriptCheck, which checks one input of a block, gives VerifyScript a
  CachingTransactionSignatureChecker. This class overrides the two methods
  which verify a signature.
-/

namespace BtcLean.Impl.ISA.EvalImages
`)
	coreTimelock.WriteString(`/-!
  # The timelock checks of Core's transaction checker

  OP_CHECKLOCKTIMEVERIFY and OP_CHECKSEQUENCEVERIFY call these two methods
  through the method table of the checker.
-/

namespace BtcLean.Impl.ISA.EvalImages
`)
	move.WriteString(`/-!
  # The x86-64 Core memmove import

  Verification/ISA binds the jump slot to the dynamic relocation
  and extracts the stub from the executable load segment.
-/

namespace BtcLean.Impl.ISA.SpendImages
`)
	interpreter.WriteString(`/-!
  # Linked EvalScript bodies

  The pinned Core binaries supply code from executable segments and
  constants from read-only data. Add the loader bias to each address.
-/

namespace BtcLean.Impl.ISA.EvalImages

-- The largest array literal contains 23,650 instruction bytes.
set_option maxRecDepth 65536
`)
	for _, t := range targets {
		t.bind(flag.Arg(0), &inventory, &images, &segments, &tokenizer, &spend, &interpreter, &pushOnly, &witness, &stack, &signature, &legacy, &check, &serializer, &binaryWriter, &move, &hash, &coreStack, &coreSignature, &coreCompact, &coreWriter, &segwit, &taproot, &saved, &multisig, &program, &sigAdd, &coreTaproot, &coreScript, &coreOpcode, &opcodes, &handler, &coreWitness, &coreSha1, &coreTimelock, &coreTapscript, &conditional, &writers, &tags, &growth, &amounts, &hashes, &interfaces, &finals, &sigCache, &cacheCalls, &coreCache)
	}
	if err := checkWrittenImages(flag.Arg(0)); err != nil {
		log.Fatal(err)
	}
	if err := checkReflectedImages(flag.Arg(0)); err != nil {
		log.Fatal(err)
	}
	images.WriteString("\nend BtcLean.Impl.ISA.FinalityImages\n")
	tokenizer.WriteString("\nend BtcLean.Impl.ISA.TokenizerImages\n")
	spend.WriteString("\nend BtcLean.Impl.ISA.SpendImages\n")
	pushOnly.WriteString("\nend BtcLean.Impl.ISA.SpendImages\n")
	stack.WriteString("\nend BtcLean.Impl.ISA.SpendImages\n")
	signature.WriteString("\nend BtcLean.Impl.ISA.SpendImages\n")
	legacy.WriteString("\nend BtcLean.Impl.ISA.SpendImages\n")
	check.WriteString("\nend BtcLean.Impl.ISA.SpendImages\n")
	binaryWriter.WriteString("\nend BtcLean.Impl.ISA.SpendImages\n")
	serializer.WriteString("\nend BtcLean.Impl.ISA.SpendImages\n")
	move.WriteString("\nend BtcLean.Impl.ISA.SpendImages\n")
	segwit.WriteString("\nend BtcLean.Impl.ISA.SpendImages\n")
	saved.WriteString("\nend BtcLean.Impl.ISA.SpendImages\n")
	multisig.WriteString("\nend BtcLean.Impl.ISA.SpendImages\n")
	writers.WriteString("\nend BtcLean.Impl.ISA.SpendImages\n")
	tags.WriteString("\nend BtcLean.Impl.ISA.SpendImages\n")
	growth.WriteString("\nend BtcLean.Impl.ISA.SpendImages\n")
	amounts.WriteString("\nend BtcLean.Impl.ISA.SpendImages\n")
	hashes.WriteString("\nend BtcLean.Impl.ISA.SpendImages\n")
	interfaces.WriteString("\nend BtcLean.Impl.ISA.SpendImages\n")
	finals.WriteString("\nend BtcLean.Impl.ISA.SpendImages\n")
	sigCache.WriteString("\nend BtcLean.Impl.ISA.SpendImages\n")
	cacheCalls.WriteString("\nend BtcLean.Impl.ISA.SpendImages\n")
	program.WriteString("\nend BtcLean.Impl.ISA.SpendImages\n")
	sigAdd.WriteString("\nend BtcLean.Impl.ISA.SpendImages\n")
	opcodes.WriteString("\nend BtcLean.Impl.ISA.SpendImages\n")
	handler.WriteString("\nend BtcLean.Impl.ISA.SpendImages\n")
	conditional.WriteString("\nend BtcLean.Impl.ISA.SpendImages\n")
	taproot.WriteString("\nend BtcLean.Impl.ISA.SpendImages\n")
	witness.WriteString("\nend BtcLean.Impl.ISA.SpendImages\n")
	hash.WriteString("\nend BtcLean.Impl.ISA.EvalImages\n")
	coreSha1.WriteString("\nend BtcLean.Impl.ISA.EvalImages\n")
	coreTapscript.WriteString("\nend BtcLean.Impl.ISA.EvalImages\n")
	coreCache.WriteString("\nend BtcLean.Impl.ISA.EvalImages\n")
	coreTimelock.WriteString("\nend BtcLean.Impl.ISA.EvalImages\n")
	coreStack.WriteString("\nend BtcLean.Impl.ISA.EvalImages\n")
	coreCompact.WriteString("\nend BtcLean.Impl.ISA.EvalImages\n")
	coreWriter.WriteString("\nend BtcLean.Impl.ISA.EvalImages\n")
	coreTaproot.WriteString("\nend BtcLean.Impl.ISA.EvalImages\n")
	coreScript.WriteString("\nend BtcLean.Impl.ISA.EvalImages\n")
	coreOpcode.WriteString("\nend BtcLean.Impl.ISA.EvalImages\n")
	coreWitness.WriteString("\nend BtcLean.Impl.ISA.EvalImages\n")
	coreSignature.WriteString("\nend BtcLean.Impl.ISA.EvalImages\n")
	interpreter.WriteString("\nend BtcLean.Impl.ISA.EvalImages\n")
	for path, data := range map[string][]byte{
		"../../BtcLean/Impl/ISA/CoreCompactImages.lean":      coreCompact.Bytes(),
		"../../BtcLean/Impl/ISA/CoreWriterImages.lean":       coreWriter.Bytes(),
		"../../BtcLean/Impl/ISA/CorePushOnlyImages.lean":     coreScript.Bytes(),
		"../../BtcLean/Impl/ISA/CoreOpcodeImages.lean":       coreOpcode.Bytes(),
		"../../BtcLean/Impl/ISA/CoreWitnessImages.lean":      coreWitness.Bytes(),
		"../../BtcLean/Impl/ISA/CoreSignatureImages.lean":    coreSignature.Bytes(),
		"../../BtcLean/Impl/ISA/CoreTaprootImages.lean":      coreTaproot.Bytes(),
		"../../BtcLean/Impl/ISA/CoreStackImages.lean":        coreStack.Bytes(),
		"../../BtcLean/Impl/ISA/CoreHashImages.lean":         hash.Bytes(),
		"../../BtcLean/Impl/ISA/CoreSha1Images.lean":         coreSha1.Bytes(),
		"../../BtcLean/Impl/ISA/CoreTimelockImages.lean":     coreTimelock.Bytes(),
		"../../BtcLean/Impl/ISA/CoreTapscriptImages.lean":    coreTapscript.Bytes(),
		"../../BtcLean/Impl/ISA/SignatureCacheImages.lean":   coreCache.Bytes(),
		"../../BtcLean/Impl/ISA/EvalImages.lean":             interpreter.Bytes(),
		"../../BtcLean/Impl/ISA/PushOnlyImages.lean":         pushOnly.Bytes(),
		"../../BtcLean/Impl/ISA/WitnessImages.lean":          witness.Bytes(),
		"../../BtcLean/Impl/ISA/SegwitImages.lean":           segwit.Bytes(),
		"../../BtcLean/Impl/ISA/TaprootImages.lean":          taproot.Bytes(),
		"../../BtcLean/Impl/ISA/SavedStackImages.lean":       saved.Bytes(),
		"../../BtcLean/Impl/ISA/MultisigImages.lean":         multisig.Bytes(),
		"../../BtcLean/Impl/ISA/WireImages.lean":             writers.Bytes(),
		"../../BtcLean/Impl/ISA/TagImages.lean":              tags.Bytes(),
		"../../BtcLean/Impl/ISA/GrowImages.lean":             growth.Bytes(),
		"../../BtcLean/Impl/ISA/AmountImages.lean":           amounts.Bytes(),
		"../../BtcLean/Impl/ISA/SigHashesImages.lean":        hashes.Bytes(),
		"../../BtcLean/Impl/ISA/InterfaceImages.lean":        interfaces.Bytes(),
		"../../BtcLean/Impl/ISA/FinalDataImages.lean":        finals.Bytes(),
		"../../BtcLean/Impl/ISA/SigCacheImages.lean":         sigCache.Bytes(),
		"../../BtcLean/Impl/ISA/SigCacheCallImages.lean":     cacheCalls.Bytes(),
		"../../BtcLean/Impl/ISA/ProgramImages.lean":          program.Bytes(),
		"../../BtcLean/Impl/ISA/SigAddImages.lean":           sigAdd.Bytes(),
		"../../BtcLean/Impl/ISA/StackOpcodeImages.lean":      opcodes.Bytes(),
		"../../BtcLean/Impl/ISA/HandlerImages.lean":          handler.Bytes(),
		"../../BtcLean/Impl/ISA/ConditionalImages.lean":      conditional.Bytes(),
		"../../BtcLean/Impl/ISA/LegacyCheckImages.lean":      check.Bytes(),
		"../../BtcLean/Impl/ISA/BinaryWriterImages.lean":     binaryWriter.Bytes(),
		"../../BtcLean/Impl/ISA/LegacySerializerImages.lean": serializer.Bytes(),
		"../../BtcLean/Impl/ISA/LegacyImages.lean":           legacy.Bytes(),
		"../../BtcLean/Impl/ISA/SignatureImages.lean":        signature.Bytes(),
		"../../BtcLean/Impl/ISA/StackImages.lean":            stack.Bytes(),
		"../../BtcLean/Impl/ISA/MemmoveImage.lean":           move.Bytes(),
		"symbols.tsv":  inventory.Bytes(),
		"segments.tsv": segments.Bytes(),
		"../../BtcLean/Impl/ISA/FinalityImages.lean":  images.Bytes(),
		"../../BtcLean/Impl/ISA/TokenizerImages.lean": tokenizer.Bytes(),
		"../../BtcLean/Impl/ISA/SpendImages.lean":     spend.Bytes(),
	} {
		if *write {
			if err := os.MkdirAll(filepath.Dir(path), 0755); err != nil {
				log.Fatal(err)
			}
			if err := os.WriteFile(path, data, 0644); err != nil {
				log.Fatal(err)
			}
		} else if !bytes.Equal(must(os.ReadFile(path)), data) {
			log.Fatalf("%s differs from pinned ELF data", path)
		}
	}
	if err := checkBlockImages(flag.Arg(0), *write); err != nil {
		log.Fatal(err)
	}
}
