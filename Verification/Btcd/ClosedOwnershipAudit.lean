import ClosedOwnershipCheck
import Blockchain.Activation
import Blockchain.Audit
import Blockchain.FlagWord
import Blockchain.Flags
import Blockchain.HashCache
import Blockchain.Struct
import Blockchain.ValidateInput
import Blockchain.ValidateInputMinimal
import Blockchain.ValidateInputStandard
import Blockchain.Validator
import Blockchain.ValidatorTx
import Blockchain.View
import BlockchainGoose
import BlockchainGoose.Blockchain
import BlockchainGoose.Btcutil
import BlockchainGoose.External
import ScriptAudit
import Shrincs.Address
import Shrincs.Audit
import Shrincs.Base2b
import Shrincs.Code
import Shrincs.Fors
import Shrincs.Fxmss
import Shrincs.FxmssSign
import Shrincs.GenerateKey
import Shrincs.GoSemantics
import Shrincs.HGrind
import Shrincs.Hasher
import Shrincs.HasherRep
import Shrincs.Hmac
import Shrincs.Hypertree
import Shrincs.LeafSelect
import Shrincs.MessageHash
import Shrincs.NewHasher
import Shrincs.PrfMsg
import Shrincs.SemanticsConsistent
import Shrincs.SemanticsGuard
import Shrincs.SemanticsModel
import Shrincs.Sha256Marshal
import Shrincs.Sign
import Shrincs.SignStateful
import Shrincs.SignStateless
import Shrincs.Std
import Shrincs.StdBigEndian
import Shrincs.TreeKeygen
import Shrincs.TreeSign
import Shrincs.Verify
import Shrincs.VerifyParts
import Shrincs.VerifyStateful
import Shrincs.VerifyStateless
import Shrincs.WotsCMap
import Shrincs.WotsChain
import Shrincs.WotsIndexes
import Shrincs.WotsKeygen
import Shrincs.WotsPubKey
import Shrincs.WotsSign
import Shrincs.Xmss
import ShrincsGoose
import ShrincsGoose.Encoding
import ShrincsGoose.Proof
import ShrincsGoose.Shrincs
import Txscript.Crypto.Audit
import Txscript.Crypto.Bytes
import Txscript.Crypto.Contracts
import Txscript.Crypto.Ecdsa
import Txscript.Crypto.Hash.Audit
import Txscript.Crypto.Hash.Fips140
import Txscript.Crypto.Hash.GoStd
import Txscript.Crypto.Hash.HmacGoose
import Txscript.Crypto.Hash.HmacGooseProof
import Txscript.Crypto.Hash.Ripemd160
import Txscript.Crypto.Hash.Ripemd160Base
import Txscript.Crypto.Hash.Ripemd160Block
import Txscript.Crypto.Hash.Ripemd160Digest
import Txscript.Crypto.Hash.Ripemd160Pure
import Txscript.Crypto.Hash.Sha1
import Txscript.Crypto.Hash.Sha1Base
import Txscript.Crypto.Hash.Sha1Block
import Txscript.Crypto.Hash.Sha1Digest
import Txscript.Crypto.Hash.Sha1Equiv
import Txscript.Crypto.Hash.Sha1Pure
import Txscript.Crypto.Hash.Sha256
import Txscript.Crypto.Hash.Sha256Block
import Txscript.Crypto.Hash.Sha256Contracts
import Txscript.Crypto.Hash.Sha256Digest
import Txscript.Crypto.Hash.Sha256Equiv
import Txscript.Crypto.Hash.Sha256Goose
import Txscript.Crypto.Hash.Sha256GooseProof
import Txscript.Crypto.Hash.Sha256MarshalGoose
import Txscript.Crypto.Hash.Sha256Pure
import Txscript.Crypto.Hash.TaggedHash
import Txscript.Crypto.Hashes
import Txscript.Crypto.HighS
import Txscript.Crypto.LaxDer
import Txscript.Crypto.LaxDerSpec
import Txscript.Crypto.NormalizeS
import Txscript.Crypto.Scalar
import Txscript.Crypto.ScalarRange
import Txscript.Crypto.Secp.Arith
import Txscript.Crypto.Secp.Audit
import Txscript.Crypto.Secp.BaseMult
import Txscript.Crypto.Secp.BytePointsState
import Txscript.Crypto.Secp.Copy
import Txscript.Crypto.Secp.EcdsaFacts
import Txscript.Crypto.Secp.EcdsaVerify
import Txscript.Crypto.Secp.EcdsaVerifyRS
import Txscript.Crypto.Secp.FieldBasic
import Txscript.Crypto.Secp.Goose
import Txscript.Crypto.Secp.Goose.Btcec
import Txscript.Crypto.Secp.Goose.BtcecEcdsa
import Txscript.Crypto.Secp.Goose.BtcecSchnorr
import Txscript.Crypto.Secp.Goose.Proof
import Txscript.Crypto.Secp.Goose.Scriptcrypto
import Txscript.Crypto.Secp.Goose.SecpBase
import Txscript.Crypto.Secp.Goose.SecpCurve
import Txscript.Crypto.Secp.Goose.SecpEcdsa
import Txscript.Crypto.Secp.Goose.SecpField
import Txscript.Crypto.Secp.Goose.SecpPubKey
import Txscript.Crypto.Secp.Goose.SecpScalar
import Txscript.Crypto.Secp.Goose.SecpSchnorr
import Txscript.Crypto.Secp.Goose.SecpTypes
import Txscript.Crypto.Secp.Hyps
import Txscript.Crypto.Secp.Init
import Txscript.Crypto.Secp.KeyParse
import Txscript.Crypto.Secp.Limbs
import Txscript.Crypto.Secp.Math
import Txscript.Crypto.Secp.Repr
import Txscript.Crypto.Secp.ScalarInverse
import Txscript.Crypto.Secp.Schnorr
import Txscript.Crypto.Secp.SchnorrArith
import Txscript.Crypto.Secp.SchnorrHyps
import Txscript.Crypto.Secp.Table
import Txscript.Crypto.Secp.Taproot
import Txscript.Crypto.Secp.TaprootHyps
import Txscript.Crypto.Spec
import Txscript.Engine.Arith.Audit
import Txscript.Engine.Arith.Binary
import Txscript.Engine.Arith.BinaryMinimal
import Txscript.Engine.Arith.MinimalAudit
import Txscript.Engine.Arith.NumEqualVerify
import Txscript.Engine.Arith.NumEqualVerifyMinimal
import Txscript.Engine.Arith.Unary
import Txscript.Engine.Arith.UnaryMinimal
import Txscript.Engine.Arith.Within
import Txscript.Engine.Arith.WithinMinimal
import Txscript.Engine.Audit
import Txscript.Engine.CodeSep
import Txscript.Engine.Compare
import Txscript.Engine.Cond
import Txscript.Engine.CondStack
import Txscript.Engine.Flags
import Txscript.Engine.FlagsDecode
import Txscript.Engine.FlagsMinimal
import Txscript.Engine.Handler
import Txscript.Engine.HandlerMinimal
import Txscript.Engine.Hash
import Txscript.Engine.Helpers
import Txscript.Engine.If
import Txscript.Engine.IfMinimal
import Txscript.Engine.Lift
import Txscript.Engine.LiftMinimal
import Txscript.Engine.Loop.Audit
import Txscript.Engine.Loop.CheckOrder
import Txscript.Engine.Loop.CodeReach
import Txscript.Engine.Loop.Dispatch
import Txscript.Engine.Loop.DispatchBytes.Range0
import Txscript.Engine.Loop.DispatchBytes.Range1
import Txscript.Engine.Loop.DispatchBytes.Range2
import Txscript.Engine.Loop.DispatchBytes.Range3
import Txscript.Engine.Loop.DispatchBytes.Range4
import Txscript.Engine.Loop.DispatchBytes.Range5
import Txscript.Engine.Loop.DispatchBytes.Range6
import Txscript.Engine.Loop.DispatchBytes.Range7
import Txscript.Engine.Loop.ExecAudit
import Txscript.Engine.Loop.ExecBetween
import Txscript.Engine.Loop.ExecBetweenMinimal
import Txscript.Engine.Loop.ExecCheckError
import Txscript.Engine.Loop.ExecCover
import Txscript.Engine.Loop.ExecEndRule
import Txscript.Engine.Loop.ExecEndRuleMinimal
import Txscript.Engine.Loop.ExecEngine
import Txscript.Engine.Loop.ExecHyps
import Txscript.Engine.Loop.ExecLoop
import Txscript.Engine.Loop.ExecLoopMinimal
import Txscript.Engine.Loop.ExecLoopState
import Txscript.Engine.Loop.ExecLoopStateMinimal
import Txscript.Engine.Loop.ExecMid
import Txscript.Engine.Loop.ExecMidMinimal
import Txscript.Engine.Loop.ExecMinimalAudit
import Txscript.Engine.Loop.ExecModel
import Txscript.Engine.Loop.ExecNextRead
import Txscript.Engine.Loop.ExecPos
import Txscript.Engine.Loop.ExecPre
import Txscript.Engine.Loop.ExecRun
import Txscript.Engine.Loop.ExecStage
import Txscript.Engine.Loop.ExecStepEnd
import Txscript.Engine.Loop.ExecStepEndMinimal
import Txscript.Engine.Loop.ExecTop
import Txscript.Engine.Loop.ExecTopMinimal
import Txscript.Engine.Loop.ExecWitnessAudit
import Txscript.Engine.Loop.ExecWitnessBetween
import Txscript.Engine.Loop.ExecWitnessBetweenMinimal
import Txscript.Engine.Loop.ExecWitnessCall
import Txscript.Engine.Loop.ExecWitnessCallMinimal
import Txscript.Engine.Loop.ExecWitnessJoin
import Txscript.Engine.Loop.ExecWitnessJoinMinimal
import Txscript.Engine.Loop.ExecWitnessKinds
import Txscript.Engine.Loop.ExecWitnessLoop
import Txscript.Engine.Loop.ExecWitnessLoopMinimal
import Txscript.Engine.Loop.ExecWitnessMid
import Txscript.Engine.Loop.ExecWitnessMidMinimal
import Txscript.Engine.Loop.ExecWitnessRule
import Txscript.Engine.Loop.ExecWitnessStep
import Txscript.Engine.Loop.ExecWitnessStepMinimal
import Txscript.Engine.Loop.ExecWitnessTame
import Txscript.Engine.Loop.ExecWitnessTop
import Txscript.Engine.Loop.ExecWitnessTopMinimal
import Txscript.Engine.Loop.ExecWitnessTopMinimalIff
import Txscript.Engine.Loop.Execute
import Txscript.Engine.Loop.ExecuteMinimal
import Txscript.Engine.Loop.ExecuteTable
import Txscript.Engine.Loop.ExecuteTableMinimal
import Txscript.Engine.Loop.HandlerOf
import Txscript.Engine.Loop.MinimalAudit
import Txscript.Engine.Loop.OpcodeClass
import Txscript.Engine.Loop.PushCheckMinimal
import Txscript.Engine.Loop.Refines
import Txscript.Engine.Loop.RefinesMinimal
import Txscript.Engine.Loop.RuleBounds
import Txscript.Engine.Loop.RunSteps
import Txscript.Engine.Loop.SigCodePre
import Txscript.Engine.Loop.SizeFits
import Txscript.Engine.Loop.Step
import Txscript.Engine.Loop.StepInv
import Txscript.Engine.Loop.StepMinimal
import Txscript.Engine.Loop.StepOfInv
import Txscript.Engine.Loop.StepRep
import Txscript.Engine.Loop.StepRepProved
import Txscript.Engine.Loop.Table
import Txscript.Engine.Loop.TableMinimal
import Txscript.Engine.Loop.TableProved
import Txscript.Engine.Loop.TableProvedMinimal
import Txscript.Engine.MinimalAudit
import Txscript.Engine.NopMinimal
import Txscript.Engine.Numeric
import Txscript.Engine.NumericMinimal
import Txscript.Engine.Push.Audit
import Txscript.Engine.Push.Cltv
import Txscript.Engine.Push.CltvMinimal
import Txscript.Engine.Push.Csv
import Txscript.Engine.Push.CsvMinimal
import Txscript.Engine.Push.Data
import Txscript.Engine.Push.Hashes
import Txscript.Engine.Push.Lift
import Txscript.Engine.Push.LockTime
import Txscript.Engine.Push.MinimalAudit
import Txscript.Engine.Rearrange.Audit
import Txscript.Engine.Rearrange.Inspect
import Txscript.Engine.Rearrange.MinimalAudit
import Txscript.Engine.Rearrange.PickRoll
import Txscript.Engine.Rearrange.PickRollMinimal
import Txscript.Engine.Rearrange.Shuffle
import Txscript.Engine.Setup.Audit
import Txscript.Engine.Setup.CanonicalPush
import Txscript.Engine.Setup.EngineStruct
import Txscript.Engine.Setup.Extras
import Txscript.Engine.Setup.ExtrasState
import Txscript.Engine.Setup.Fetch
import Txscript.Engine.Setup.NewEngineEarly
import Txscript.Engine.Setup.NewEngineFlags
import Txscript.Engine.Setup.NewEngineFull
import Txscript.Engine.Setup.NewEngineFullAudit
import Txscript.Engine.Setup.NewEngineFullFrame
import Txscript.Engine.Setup.NewEngineFullRule
import Txscript.Engine.Setup.NewEngineInvalidFlags
import Txscript.Engine.Setup.NewEngineRule
import Txscript.Engine.Setup.PrevOuts
import Txscript.Engine.Setup.Tokenizer
import Txscript.Engine.Setup.Views
import Txscript.Engine.Setup.WitnessAudit
import Txscript.Engine.Setup.WitnessBuild
import Txscript.Engine.Setup.WitnessContracts
import Txscript.Engine.Setup.WitnessContractsProved
import Txscript.Engine.Setup.WitnessDetect
import Txscript.Engine.Setup.WitnessFetch
import Txscript.Engine.Setup.WitnessKeySpend
import Txscript.Engine.Setup.WitnessParse
import Txscript.Engine.Setup.WitnessProgram
import Txscript.Engine.Setup.WitnessProgramAudit
import Txscript.Engine.Setup.WitnessProgramContracts
import Txscript.Engine.Setup.WitnessProgramContractsProved
import Txscript.Engine.Setup.WitnessProgramDeps
import Txscript.Engine.Setup.WitnessProgramModel
import Txscript.Engine.Setup.WitnessProgramOther
import Txscript.Engine.Setup.WitnessProgramOutcome
import Txscript.Engine.Setup.WitnessProgramSpec
import Txscript.Engine.Setup.WitnessProgramStack
import Txscript.Engine.Setup.WitnessProgramTapCtx
import Txscript.Engine.Setup.WitnessProgramTaproot
import Txscript.Engine.Setup.WitnessProgramV0
import Txscript.Engine.Setup.WitnessRule
import Txscript.Engine.Setup.WitnessStack
import Txscript.Engine.Sig.Audit
import Txscript.Engine.Sig.CheckSig
import Txscript.Engine.Sig.CheckSigAdd
import Txscript.Engine.Sig.CheckSigAddMinimal
import Txscript.Engine.Sig.Encoding
import Txscript.Engine.Sig.EncodingMinimal
import Txscript.Engine.Sig.Env
import Txscript.Engine.Sig.Error
import Txscript.Engine.Sig.Go.Audit
import Txscript.Engine.Sig.Go.Basic
import Txscript.Engine.Sig.Go.CheckSigAddCoverMinimal
import Txscript.Engine.Sig.Go.CheckSigAddRefines
import Txscript.Engine.Sig.Go.CheckSigAddRefinesMinimal
import Txscript.Engine.Sig.Go.CheckSigAddTapscript
import Txscript.Engine.Sig.Go.CheckSigAddTapscriptMinimal
import Txscript.Engine.Sig.Go.CheckSigLegacy
import Txscript.Engine.Sig.Go.CheckSigWitnessV0
import Txscript.Engine.Sig.Go.Deps
import Txscript.Engine.Sig.Go.DepsProved
import Txscript.Engine.Sig.Go.Encoding
import Txscript.Engine.Sig.Go.HashCacheRep
import Txscript.Engine.Sig.Go.Helpers
import Txscript.Engine.Sig.Go.LegacySigCoverMinimal
import Txscript.Engine.Sig.Go.MinimalAudit
import Txscript.Engine.Sig.Go.MultiSigAudit
import Txscript.Engine.Sig.Go.MultiSigLegacy
import Txscript.Engine.Sig.Go.MultiSigLegacyMinimal
import Txscript.Engine.Sig.Go.MultiSigOwn
import Txscript.Engine.Sig.Go.MultiSigRefines
import Txscript.Engine.Sig.Go.MultiSigRefinesMinimal
import Txscript.Engine.Sig.Go.MultiSigShape
import Txscript.Engine.Sig.Go.MultiSigStruct
import Txscript.Engine.Sig.Go.MultiSigTapscript
import Txscript.Engine.Sig.Go.MultiSigWitnessV0
import Txscript.Engine.Sig.Go.MultiSigWitnessV0Minimal
import Txscript.Engine.Sig.Go.MultiSigWitnessV0Refines
import Txscript.Engine.Sig.Go.MultiSigWitnessV0RefinesMinimal
import Txscript.Engine.Sig.Go.NewBase
import Txscript.Engine.Sig.Go.ParseBase
import Txscript.Engine.Sig.Go.RefinesCheckSig
import Txscript.Engine.Sig.Go.RefinesCheckSigLegacyMinimal
import Txscript.Engine.Sig.Go.RefinesCheckSigWitnessV0
import Txscript.Engine.Sig.Go.RefinesCheckSigWitnessV0Minimal
import Txscript.Engine.Sig.Go.SigEncoding
import Txscript.Engine.Sig.Go.SigHandlerMinimal
import Txscript.Engine.Sig.Go.StdAudit
import Txscript.Engine.Sig.Go.StdCheckSignature
import Txscript.Engine.Sig.Go.StdErrorsAs
import Txscript.Engine.Sig.Go.StdErrorsAsWalk
import Txscript.Engine.Sig.Go.Struct
import Txscript.Engine.Sig.Go.TapscriptAny
import Txscript.Engine.Sig.Go.TapscriptAudit
import Txscript.Engine.Sig.Go.TapscriptCheckSig
import Txscript.Engine.Sig.Go.TapscriptDeps
import Txscript.Engine.Sig.Go.TapscriptNew
import Txscript.Engine.Sig.Go.TapscriptParse
import Txscript.Engine.Sig.Go.TapscriptRefines
import Txscript.Engine.Sig.Go.TapscriptRefinesMinimal
import Txscript.Engine.Sig.Go.TapscriptRep
import Txscript.Engine.Sig.Go.TapscriptVerify
import Txscript.Engine.Sig.Go.VerifyBase
import Txscript.Engine.Sig.Go.VerifySegwitV0
import Txscript.Engine.Sig.Go.WitnessV0SigCoverMinimal
import Txscript.Engine.Sig.Link
import Txscript.Engine.Sig.LinkOn
import Txscript.Engine.Sig.MinimalAudit
import Txscript.Engine.Sig.MultiSig
import Txscript.Engine.Sig.MultiSigMinimal
import Txscript.Engine.Sig.Ops
import Txscript.Engine.Sig.ParsedSigInfo
import Txscript.Engine.Sig.PolicyClear
import Txscript.Engine.Sig.SigRep
import Txscript.Engine.Sig.Stack
import Txscript.Engine.Sig.StackMinimal
import Txscript.Engine.Sig.TapReadyMono
import Txscript.Engine.Sig.Verifier
import Txscript.Engine.Sig.VerifyResult
import Txscript.Engine.StackOps
import Txscript.Engine.State
import Txscript.Engine.StdAudit
import Txscript.Engine.StdBytesEqual
import Txscript.Engine.Trivial
import Txscript.FindAndDelete.Audit
import Txscript.FindAndDelete.Delete
import Txscript.FindAndDelete.OpEnd
import Txscript.FindAndDelete.PushEncoding
import Txscript.FindAndDelete.RemoveOpcode
import Txscript.FindAndDelete.Spec
import Txscript.Init.Audit
import Txscript.Init.ClosedOwnership
import Txscript.Init.HashInit
import Txscript.Init.LittleEndian
import Txscript.Init.OpcodeInit
import Txscript.Init.PkgFact
import Txscript.Init.ScriptPkgs
import Txscript.Init.SigDeps
import Txscript.Init.SigDepsResidual
import Txscript.Init.SpendPath
import Txscript.Init.SpendPathPkgs
import Txscript.Init.SpendPathState
import Txscript.Sighash.Audit
import Txscript.Sighash.Bytes
import Txscript.Sighash.Contracts
import Txscript.Sighash.ContractsProved
import Txscript.Sighash.Hashcache
import Txscript.Sighash.LegacyBody
import Txscript.Sighash.LegacyHash
import Txscript.Sighash.LegacySighash
import Txscript.Sighash.NewTxSigHashes
import Txscript.Sighash.Repr
import Txscript.Sighash.Residual
import Txscript.Sighash.Serialize
import Txscript.Sighash.ShallowCopy
import Txscript.Sighash.StdAudit
import Txscript.Sighash.StdBinaryWrite
import Txscript.Sighash.StdBuffer
import Txscript.Sighash.StdBufferGrow
import Txscript.Sighash.StdDoubleHashRaw
import Txscript.Sighash.StdSerialize
import Txscript.Sighash.StdWire
import Txscript.Sighash.Struct
import Txscript.Sighash.TaprootOpts
import Txscript.Sighash.TaprootSighash
import Txscript.Sighash.WitnessV0
import Txscript.Sighash.Writer
import Txscript.Stack.Audit
import Txscript.Stack.Depth
import Txscript.Stack.ListLemmas
import Txscript.Stack.Loops
import Txscript.Stack.Nip
import Txscript.Stack.Peek
import Txscript.Stack.PeekValue
import Txscript.Stack.Pop
import Txscript.Stack.Push
import Txscript.Stack.Rearrange
import Txscript.Taproot.Audit
import Txscript.Taproot.BranchHash
import Txscript.Taproot.Commitment
import Txscript.Taproot.Contracts
import Txscript.Taproot.ContractsProved
import Txscript.Taproot.ControlBlock
import Txscript.Taproot.KeySpend
import Txscript.Taproot.LeafHash
import Txscript.Taproot.Order
import Txscript.Taproot.RootHash
import Txscript.Taproot.StdAudit
import Txscript.Taproot.StdBytesCompare
import Txscript.Taproot.Struct
import Txscript.Tokenizer.Accessors
import Txscript.Tokenizer.Audit
import Txscript.Tokenizer.FinalData
import Txscript.Tokenizer.Iterate
import Txscript.Tokenizer.Next
import Txscript.Tokenizer.OpSuccess
import Txscript.Tokenizer.Parses
import Txscript.Tokenizer.PushOnly
import Txscript.Tokenizer.SigOps
import Txscript.Tokenizer.State
import Txscript.Tokenizer.StdAudit
import Txscript.Tokenizer.StdLittleEndian
import Txscript.Tokenizer.Table
import TxscriptAsBool
import TxscriptGoose
import TxscriptGoose.Alloc
import TxscriptGoose.Base
import TxscriptGoose.Chainhash
import TxscriptGoose.Engine
import TxscriptGoose.Error
import TxscriptGoose.Findanddelete
import TxscriptGoose.Hashcache
import TxscriptGoose.Hex
import TxscriptGoose.Opcode
import TxscriptGoose.OpcodeDispatch
import TxscriptGoose.Ripemd160
import TxscriptGoose.Script
import TxscriptGoose.Scriptcrypto
import TxscriptGoose.Scriptnum
import TxscriptGoose.Sighash
import TxscriptGoose.Sigvalidate
import TxscriptGoose.SpendpathInit
import TxscriptGoose.Stack
import TxscriptGoose.Standard
import TxscriptGoose.TaprootVerify
import TxscriptGoose.Tokenizer
import TxscriptGoose.Types
import TxscriptGoose.Wire
import TxscriptGooseProof
import TxscriptScriptNum
import TxscriptStack

/-!
  # Closed-ownership audit of the spend-path Go proofs

  Runs the check of `ClosedOwnershipCheck.lean` over every declaration of the
  modules under `Txscript/`, `Blockchain/` and `Shrincs/`, the Goose
  translations they import (`TxscriptGoose`, `BlockchainGoose`,
  `ShrincsGoose`) and the top-level txscript modules (`TxscriptGooseProof`,
  `TxscriptAsBool`, `TxscriptScriptNum`, `TxscriptStack`, `ScriptAudit`).
  The build of this module fails if one of them takes a closed entailment of
  owned state as a hypothesis and is not in the allowlist below, if an
  allowlist entry is no longer flagged, or if a module under those
  directories is not imported here. The finality snapshot (`BtcdGoose` and
  the modules above it) declares the same Go packages as `TxscriptGoose`, so
  no module imports both; `ClosedOwnershipAuditFinality.lean` checks it.
-/

/-- The top-level modules of the spend-path snapshot. -/
def closedOwnershipSpendRoots : List Lean.Name :=
  [`Txscript, `Blockchain, `Shrincs, `TxscriptGoose, `BlockchainGoose, `ShrincsGoose,
    `TxscriptGooseProof, `TxscriptAsBool, `TxscriptScriptNum, `TxscriptStack, `ScriptAudit]

/-- The declarations the check flags whose hypothesis is satisfiable or intended, with the
reason. -/
def closedOwnershipSpendAllowlist : List (Lean.Name × String) :=
  [(``Perennial.TxscriptInit.iOwn_closed_false,
      "the refutation lemma: it derives False from the closed ownership"),
    (``Perennial.TxscriptInit.spendPathGlobals_closed_false,
      "the refutation lemma: it derives False from the closed package state"),
    (``Perennial.TxscriptTokenizer.littleEndianUint16Spec_of_global,
      "binary.LittleEndian is a field-less struct: satisfiable by littleEndian_global"),
    (``Perennial.TxscriptTokenizer.littleEndianUint32Spec_of_global,
      "binary.LittleEndian is a field-less struct: satisfiable by littleEndian_global"),
    (``Perennial.TxscriptEngine.Sig.calcSignatureHashSpec_of,
      "binary.LittleEndian is a field-less struct: satisfiable by littleEndian_global"),
    (``Perennial.TxscriptSighash.writeOutPointBufContract_of,
      "wire's littleEndian is a field-less struct: its points-to is the non-null address"),
    (``Perennial.TxscriptSighash.writeTxOutBufContract_of,
      "wire's littleEndian is a field-less struct: its points-to is the non-null address"),
    (``Perennial.TxscriptSighash.writeVarBytesBufContract_of,
      "wire's littleEndian is a field-less struct: its points-to is the non-null address"),
    (``Perennial.TxscriptSighash.wpWriteTxInBuf,
      "wire's littleEndian is a field-less struct: its points-to is the non-null address"),
    (``Perennial.TxscriptSighash.wpBtcEncodeBase,
      "wire's littleEndian is a field-less struct: its points-to is the non-null address"),
    (``Perennial.TxscriptSighash.serializeNoWitnessContract_of,
      "wire's littleEndian is a field-less struct: its points-to is the non-null address")]

open Lean Elab Command in
run_cmd liftCoreM do
  ClosedOwnership.requireImported "Verification/Btcd"
    ["Txscript", "Blockchain", "Shrincs", "TxscriptGoose", "BlockchainGoose", "ShrincsGoose"]
    ["TxscriptGoose", "BlockchainGoose", "ShrincsGoose", "TxscriptGooseProof",
      "TxscriptAsBool", "TxscriptScriptNum", "TxscriptStack", "ScriptAudit"]
  ClosedOwnership.runAudit (fun m => closedOwnershipSpendRoots.contains m.getRoot)
    closedOwnershipSpendAllowlist
