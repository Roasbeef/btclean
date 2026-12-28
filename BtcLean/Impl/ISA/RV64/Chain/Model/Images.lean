import BtcLean.Impl.ISA.BlockImages.BtcdAcceptRV64
import BtcLean.Impl.ISA.BlockImages.BtcdBestRV64
import BtcLean.Impl.ISA.BlockImages.BtcdBlockContextRV64
import BtcLean.Impl.ISA.BlockImages.BtcdBlockRV64
import BtcLean.Impl.ISA.BlockImages.BtcdCheckpointRV64
import BtcLean.Impl.ISA.BlockImages.BtcdContextRV64
import BtcLean.Impl.ISA.BlockImages.BtcdDecodeRV64
import BtcLean.Impl.ISA.BlockImages.BtcdDeploymentRV64
import BtcLean.Impl.ISA.BlockImages.BtcdHeaderRV64
import BtcLean.Impl.ISA.BlockImages.BtcdIndexRV64
import BtcLean.Impl.ISA.BlockImages.BtcdJumpsRV64
import BtcLean.Impl.ISA.BlockImages.BtcdLockRV64
import BtcLean.Impl.ISA.BlockImages.BtcdMerkleRV64
import BtcLean.Impl.ISA.BlockImages.BtcdProcessRV64
import BtcLean.Impl.ISA.BlockImages.BtcdSanityRV64
import BtcLean.Impl.ISA.BlockImages.BtcdSigOpsRV64
import BtcLean.Impl.ISA.BlockImages.BtcdSizesRV64
import BtcLean.Impl.ISA.BlockImages.BtcdViewRV64
import BtcLean.Impl.ISA.BlockImages.BtcdWitnessRV64
import BtcLean.Impl.ISA.BlockImages.BtcdWorkRV64
import BtcLean.Impl.ISA.RV64.Chain.BtcdGlobals
import BtcLean.Impl.ISA.RV64.Chain.BtcdTables
import BtcLean.Impl.ISA.RV64.Chain.BtcdTypes
import BtcLean.Impl.ISA.RV64.Chain.BuilderTypes
import BtcLean.Impl.ISA.RV64.Chain.Go.Globals
import BtcLean.Impl.ISA.RV64.Chain.Go.OpcodeRecords
import BtcLean.Impl.ISA.RV64.Chain.Go.WitnessMagic
import BtcLean.Impl.ISA.RV64.Chain.LogTypes
import BtcLean.Impl.ISA.RV64.Chain.MerkleTypes
import BtcLean.Impl.ISA.RV64.Chain.Model.BigBytes
import BtcLean.Impl.ISA.RV64.Chain.Model.Start
import BtcLean.Impl.ISA.RV64.Chain.SwitchTypes
import BtcLean.Impl.ISA.RV64.Chain.VoteInput
import BtcLean.Impl.ISA.RV64.Chain.VoteTables

/-!
  # The code of the block validation of btcd in one memory

  The memory has all functions and constants that the proofs of this
  directory use. It also has room for the inputs of a function at one lower
  address.

  Checked claims:
  * `images_fit`: these ranges do not overlap.
  * `above_free`, `behind_free`: no range has the bytes behind the inputs.
  * `jumps_linked`, `work_linked`, `header_linked`, `sizes_linked`,
    `time_linked`, `sanity_linked`, `merkle_linked`, `context_linked`,
    `sigOps_linked`, `checkpoint_linked`, `witness_linked`, `accept_linked`,
    `index_linked`, `view_linked`, `lock_linked`, `block_linked`, `best_linked`,
    `process_linked`, `hash_linked`, `storeClosureType_loaded`,
    `opcodes_loaded`, `builderTypes_loaded`, `weightLimit_constant`,
    `listType_constant`, `elementType_constant`, `spentOutputType_loaded`,
    `switchTypes_loaded`, `viewMethod_loaded`, `bigIntType_constant`,
    `wordType_constant`, `types_loaded`, `merkleTypes_loaded`, `logTypes_loaded`,
    `tables_loaded`, `globals_loaded`, `scriptLimits_constant`, `globals`, `logVar_loaded`,
    `logMethod_loaded`, `infoMethod_loaded`, `updateMethod_loaded`,
    `fourValuesType_loaded`, `nodePointerType_loaded`, `flushClosureType_loaded`,
    `hashBytesType_constant`, `magic_loaded`, `queryClosureType_loaded`, `votes_linked`,
    `traceMethod_loaded`, `voteTables_loaded` and `voteInput_loaded`: the memory has the code,
    the constants and the global variables.
  * `null_free`: no range has the address zero.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word State)
open BtcLean.Impl.ISA.BlockImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Symbolic Go Wide

/-- The address of the inputs. -/
abbrev input : Word := 0x0f001000#64

/-- The functions of BtcdJumpsRV64. -/
def jumps : List BtcdJumpsRV64 := [
  .newObjectJump, .makeSliceJump, .memmoveJump, .convTJump, .convT32Jump, .convT64Jump,
  .convTSliceJump, .barrier1Jump, .barrier2Jump, .barrier4Jump, .barrierMoveJump, .sprintfJump,
  .sortJump, .timeAfterJump, .timeBeforeJump, .timeEqualJump, .timeAddJump, .natSetBytesJump,
  .natLshJump, .bigBytesJump, .bigRshJump, .bigAddJump, .bigDivJump, .bigMulJump, .bigCmpJump,
  .memequalJump, .randJump, .mapFindJump, .mapInsertJump, .growSliceJump, .barrier3Jump]

/-- The functions of BtcdWorkRV64. -/
def work : List BtcdWorkRV64 := [
  .hashToBig, .compactToBig, .bigToCompact, .calcWork]

/-- The functions of BtcdHeaderRV64. -/
def header : List BtcdHeaderRV64 := [
  .checkPow, .headerSanity, .headerContext, .noTimeWarp, .nextDifficulty, .testNetDifficulty,
  .medianTime, .initNode, .nodeBits, .nodeHeight, .nodeTimestamp, .nodeParent, .nodeRelative,
  .nodeBuildAncestor, .nodeEquals, .nodeIsAncestor]

/-- The functions of BtcdSizesRV64. -/
def sizes : List BtcdSizesRV64 := [
  .txBaseSize, .txSize, .blockBaseSize, .blockSize, .blockWeight]

/-- The functions of BtcdTimeRV64. -/
def time : List BtcdTimeRV64 := [
  .timeAfter, .timeBefore, .timeEqual, .timeAdd, .timeAddSec]

/-- The functions of BtcdSanityRV64. -/
def sanity : List BtcdSanityRV64 := [.txSanity, .blockSanity, .convTnoptrJump]

/-- The functions of BtcdMerkleRV64. -/
def merkle : List BtcdMerkleRV64 := [
  .merkleBranches, .merkleAdd, .merkleStore, .merkleRoot, .txHash, .txWitnessHash,
  .wireWitnessHash, .blockTransactions]

/-- The functions of BtcdSigOpsRV64. -/
def sigOps : List BtcdSigOpsRV64 := [.tokenNext, .countScript, .countTx, .concatJump]

/-- The functions of BtcdContextRV64. -/
def context : List BtcdContextRV64 := [
  .chainParams, .chainInterval, .chainMinTimespan, .chainMaxTimespan]

/-- The functions of BtcdCheckpointRV64. -/
def checkpoint : List BtcdCheckpointRV64 := [
  .verifyCheckpoint, .findCheckpoint, .matchCheckpoint, .searchCheckpoint]

/-- The functions of BtcdWitnessRV64. -/
def witness : List BtcdWitnessRV64 := [
  .extractWitness, .checkWitness, .doubleHashSlice, .sum256Jump]

/-- The functions of BtcdBlockContextRV64. -/
def block : List BtcdBlockContextRV64 := [
  .isFinalized, .coinbaseHeight, .serializedHeight, .compareScript, .allocOption, .newBuilder,
  .addInt, .addData, .pushData, .blockContext]

/-- The functions of BtcdAcceptRV64. The list BtcdSanityRV64 already has its
jump. -/
def accept : List BtcdAcceptRV64 := [.acceptHeader]

/-- The functions of BtcdIndexRV64. -/
def index : List BtcdIndexRV64 := [
  .indexHave, .indexLookup, .indexAdd, .indexStatus, .indexSetStatus, .indexFlush, .mapReadJump,
  .mapStartJump, .mapNextJump, .mapSmallJump]

/-- The functions of BtcdViewRV64. -/
def view : List BtcdViewRV64 := [
  .viewTip, .viewSetTip, .viewFill, .viewContains, .viewNode, .viewFork, .viewSearch,
  .sliceCopyJump]

/-- The functions of BtcdLockRV64. -/
def lock : List BtcdLockRV64 := [
  .writeLock, .writeUnlock, .writeLockJump, .writeUnlockJump, .mapAssignJump]

/-- The functions of BtcdBestRV64. -/
def best : List BtcdBestRV64 := [
  .bestConnect, .bestNodes, .bestReorganize, .bestVerify, .barrier5Jump]

/-- The functions of BtcdDeploymentRV64. -/
def voteCode : List BtcdDeploymentRV64 := [
  .deploymentState, .thresholdState, .thresholdStep, .pastMedianTime, .nodeHeader,
  .starterStarted, .enderEnded, .checkerStarted, .checkerEnded, .checkerForced, .pointerStarted,
  .pointerEnded, .pointerForced, .pointerSignals, .pointerEligible, .pointerSpeedy,
  .pointerThreshold, .pointerWindow, .timeAfterNearJump, .barrierMove]

/-- The functions of BtcdBlockRV64. -/
def process : List BtcdBlockRV64 := [
  .blockAccept, .blockNotice, .blockRelock, .blockProcess, .blockProcessUnlock, .blockExists,
  .blockOrphans]

/-- The functions for the choice of the chain, for the contextual checks of a block and for the
soft forks. -/
def choice : List CodeImage :=
  accept.map BtcdAcceptRV64.image ++ (index.map BtcdIndexRV64.image ++
    (view.map BtcdViewRV64.image ++ (lock.map BtcdLockRV64.image ++
      (block.map BtcdBlockContextRV64.image ++ (best.map BtcdBestRV64.image ++
        (voteCode.map BtcdDeploymentRV64.image ++ (process.map BtcdBlockRV64.image ++
          [BtcdProcessRV64.image .blockHash])))))))

/-- All functions. -/
def codes : List CodeImage :=
  jumps.map BtcdJumpsRV64.image ++ (work.map BtcdWorkRV64.image ++
    (header.map BtcdHeaderRV64.image ++ (sizes.map BtcdSizesRV64.image ++
      (time.map BtcdTimeRV64.image ++ (sanity.map BtcdSanityRV64.image ++
        (merkle.map BtcdMerkleRV64.image ++ (context.map BtcdContextRV64.image ++
          (sigOps.map BtcdSigOpsRV64.image ++ (checkpoint.map BtcdCheckpointRV64.image ++
            (witness.map BtcdWitnessRV64.image ++ choice))))))))))

/-- The variable `time.Local`. -/
def zone : Word × Array (BitVec 8) := (0xa6d018, Pinned.words [localZone])

/-- The variable `zeroHash`. -/
def zeroHash : Word × Array (BitVec 8) := (0xaac120#64, (List.replicate 32 0#8).toArray)

/-- The variables for the integers 1 and 2 ^ 256 of the package `workmath`. -/
def bigVars : Word × Array (BitVec 8) :=
  (0xa87250#64, Pinned.words [0x0e000000#64, 0x0e000028#64])

/-- The bytes of these integers. -/
def bigBoth : List (BitVec 8) := bigBytes 0x0e000000 1 ++ bigBytes 0x0e000028 (2 ^ 256)

/-- These integers. -/
def bigVals : Word × Array (BitVec 8) := (0x0e000000#64, bigBoth.toArray)

/-- The object of the logger of the package `blockchain`. -/
abbrev logObject : Word := 0x0e000400#64

/-- The variable `log` of the package `blockchain`. -/
def logVar : Word × Array (BitVec 8) := (0xa87720#64, Pinned.words [0x5f0840#64, logObject])

/-- The entry for `Debugf` in the table of the methods of a logger. -/
def logMethod : Word × Array (BitVec 8) := (0x5f0870#64, Pinned.words [0x2bd950#64])

/-- The entry for `Infof` in this table. -/
def infoMethod : Word × Array (BitVec 8) := (0x5f0890#64, Pinned.words [0x2bda40#64])

/-- The function that the simple library has for `Tracef`. -/
abbrev traceFunction : Word := 0x0e000800#64

/-- The entry for `Tracef` in the table of the methods of a logger. -/
def traceMethod : Word × Array (BitVec 8) := (0x5f08b0#64, Pinned.words [traceFunction])

/-- The entry for `Update` in the table of the methods of a database. -/
def updateMethod : Word × Array (BitVec 8) := (0x5edb98#64, Pinned.words [0x34bfc0#64])

/-- The entry for `View` in this table. -/
def viewMethod : Word × Array (BitVec 8) := (0x5edba0#64, Pinned.words [0x34beb0#64])

/-- The variable that points to the opcode table of the package `txscript`. -/
def opcodeVar : Word × Array (BitVec 8) := (0xa87048#64, Pinned.words [0xa84c60#64])

/-- The bytes of this table. -/
def opcodeTable : Word × Array (BitVec 8) :=
  (0xa84c60#64, ((List.range 8192).map fun k =>
    (btcdRV64Opcodes[k / 32]! >>> (8 * (k % 32))).truncate 8).toArray)

/-- The variable `WitnessMagicBytes` of the package `blockchain`. -/
def magicVar : Word × Array (BitVec 8) :=
  (0xa71ac0#64, Pinned.words [0xa10e8c#64, 6#64, 6#64])

/-- The bytes of this variable. -/
def magicText : Word × Array (BitVec 8) :=
  (0xa10e8c#64, (BlockRules.commitmentHeader.map UInt8.toBitVec).toArray)

/-- The limits of the script of a coinbase transaction and the numbers of the soft fork
states. They lie on top of each other in the binary. -/
def scriptPage : Word × Array (BitVec 8) :=
  (btcdRV64EarlyStatesBase,
    (btcdRV64EarlyStates.toList.take 8 ++ btcdRV64ScriptLimits.toList).toArray)

/-- The constants, the global variables and the inputs. -/
abbrev constants (bytes : Array (BitVec 8)) : List (Word × Array (BitVec 8)) :=
  [(btcdRV64BigIntTypeBase, btcdRV64BigIntType), (btcdRV64WordTypeBase, btcdRV64WordType),
    (btcdRV64RuleErrorTypeBase, btcdRV64RuleErrorType), (btcdRV64HashTypeBase, btcdRV64HashType),
    (btcdRV64TimeTypeBase, btcdRV64TimeType), (btcdRV64BlockNodeTypeBase, btcdRV64BlockNodeType),
    (btcdRV64MedianTimeTableBase, btcdRV64MedianTimeTable),
    (btcdRV64BlockNodeTableBase, btcdRV64BlockNodeTable),
    (btcdRV64ChainTableBase, btcdRV64ChainTable),
    zone, guard,
    (btcdRV64LimitsBase, btcdRV64Limits), scriptPage,
    zeroHash, (btcdRV64BranchesTypeBase, btcdRV64BranchesType),
    (btcdRV64ByteTypeBase, btcdRV64ByteType), (btcdRV64BoolTypeBase, btcdRV64BoolType),
    (btcdRV64TxPointerTypeBase, btcdRV64TxPointerType),
    (btcdRV64TxBoxTypeBase, btcdRV64TxBoxType),
    (btcdRV64Int64TypeBase, btcdRV64Int64Type), bigVars, bigVals,
    (btcdRV64LimbTypeBase, btcdRV64LimbType),
    (btcdRV64OneValueTypeBase, btcdRV64OneValueType),
    (btcdRV64TwoValuesTypeBase, btcdRV64TwoValuesType),
    (btcdRV64ThreeValuesTypeBase, btcdRV64ThreeValuesType), logVar, logMethod,
    (btcdRV64ScriptErrorTypeBase, btcdRV64ScriptErrorType), opcodeVar, opcodeTable,
    (btcdRV64FourValuesTypeBase, btcdRV64FourValuesType),
    (btcdRV64NodePointerTypeBase, btcdRV64NodePointerType),
    (btcdRV64FlushClosureTypeBase, btcdRV64FlushClosureType), infoMethod, updateMethod,
    (btcdRV64HashBytesTypeBase, btcdRV64HashBytesType), magicVar, magicText,
    (btcdRV64BuilderConfigTypeBase, btcdRV64BuilderConfigType),
    (btcdRV64BuilderTypeBase, btcdRV64BuilderType),
    (btcdRV64WeightLimitBase, btcdRV64WeightLimit), (btcdRV64ListTypeBase, btcdRV64ListType),
    (btcdRV64ElementTypeBase, btcdRV64ElementType),
    (btcdRV64SpentOutputTypeBase, btcdRV64SpentOutputType),
    (btcdRV64BlockPointerTypeBase, btcdRV64BlockPointerType),
    (btcdRV64SpentListTypeBase, btcdRV64SpentListType),
    (btcdRV64ErrorTypeBase, btcdRV64ErrorType),
    (btcdRV64LoadClosureTypeBase, btcdRV64LoadClosureType),
    (btcdRV64SpentClosureTypeBase, btcdRV64SpentClosureType),
    (btcdRV64ViewpointTypeBase, btcdRV64ViewpointType), viewMethod,
    (btcdRV64StoreClosureTypeBase, btcdRV64StoreClosureType), traceMethod,
    (btcdRV64NodeHeaderTypeBase, btcdRV64NodeHeaderType),
    (btcdRV64CheckerTypeBase, btcdRV64CheckerType),
    (btcdRV64CheckerTableBase, btcdRV64CheckerTable),
    (btcdRV64StarterTableBase, btcdRV64StarterTable),
    (btcdRV64EnderTableBase, btcdRV64EnderTable),
    (btcdRV64ClockTableBase, btcdRV64ClockTable),
    (btcdRV64SmallWordsBase, btcdRV64SmallWords),
    (btcdRV64QueryClosureTypeBase, btcdRV64QueryClosureType), (input, bytes)]

/-- All ranges of the memory. -/
def parts (bytes : Array (BitVec 8)) : List (Word × Array (BitVec 8)) :=
  codes.map (fun i => (i.base, i.bytes)) ++ constants bytes

variable {bytes : Array (BitVec 8)} {serve : Word → Btcd.RiscV.State → Btcd.RiscV.State}

private theorem sizes_eq : Pinned.sizes (parts bytes) =
    Pinned.sizes ((parts #[]).dropLast) ++ [(input.toNat, bytes.size)] := by
  simp [parts, Pinned.sizes, List.dropLast_append_of_ne_nil, List.dropLast]

private theorem most_fit : Fit (Pinned.sizes ((parts #[]).dropLast)) ∧
    ∀ a ∈ Pinned.sizes ((parts #[]).dropLast), a.1 + a.2 ≤ input.toNat ∧ 0 < a.1 := by
  decide +kernel

/-- No two ranges overlap. -/
theorem images_fit (small : bytes.size ≤ 0x100000) : Fit (Pinned.sizes (parts bytes)) := by
  obtain ⟨⟨apart, below⟩, lower⟩ := most_fit
  rw [sizes_eq]
  refine ⟨List.pairwise_append.mpr ⟨apart, List.pairwise_singleton _ _, fun a mem b one => ?_⟩,
    fun a mem => ?_⟩
  · obtain rfl := List.mem_singleton.mp one
    exact .inl (lower a mem).1
  · rcases List.mem_append.mp mem with mem | one
    · exact below a mem
    · obtain rfl := List.mem_singleton.mp one
      change 0x0f001000 + _ ≤ _
      omega

/-- The addresses behind the inputs belong to no range. -/
theorem above_free {x : Word} (le : 0x0f001000 + bytes.size ≤ x.toNat) :
    ¬(given (parts bytes)).I x := by
  intro own
  obtain ⟨t, mem, at_⟩ := List.any_eq_true.mp own
  have at_ := of_decide_eq_true at_
  have mem := List.mem_map_of_mem
    (f := fun t : Word × Array (BitVec 8) => (t.1.toNat, t.2.size)) mem
  change _ ∈ Pinned.sizes (parts bytes) at mem
  rw [sizes_eq] at mem
  rcases List.mem_append.mp mem with mem | one
  · have := most_fit.2 _ mem
    change _ ≤ 0x0f001000 ∧ _ at this
    dsimp only at this
    omega
  · have one := List.mem_singleton.mp one
    obtain ⟨first, second⟩ := Prod.mk.inj one
    change _ = 0x0f001000 at first
    omega

/-- The page behind the inputs is not in use. -/
theorem behind_free (small : bytes.size ≤ 0x100000) {x : Word}
    (hit : Hits (BitVec.ofNat 64 (0x0f001000 + bytes.size), 0x1000) x) :
    0x0f001000 ≤ x.toNat ∧ x.toNat < 0x10000000 ∧ ¬(given (parts bytes)).I x := by
  have hit : (x - BitVec.ofNat 64 (0x0f001000 + bytes.size)).toNat < 0x1000 := hit
  have near : 0x0f001000 + bytes.size ≤ x.toNat ∧ x.toNat < 0x0f002000 + bytes.size := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat] at hit
    omega
  exact ⟨by omega, by omega, above_free near.1⟩

/-- The address zero belongs to no range. -/
theorem null_free : ¬(given (parts bytes)).I 0#64 := by
  intro own
  obtain ⟨t, mem, at_⟩ := List.any_eq_true.mp own
  have zero := (of_decide_eq_true at_).1
  have mem := List.mem_map_of_mem
    (f := fun t : Word × Array (BitVec 8) => (t.1.toNat, t.2.size)) mem
  change _ ∈ Pinned.sizes (parts bytes) at mem
  rw [sizes_eq] at mem
  rcases List.mem_append.mp mem with mem | one
  · exact absurd zero (Nat.not_le.mpr (most_fit.2 _ mem).2)
  · have first : t.1.toNat = 0x0f001000 := (Prod.mk.inj (List.mem_singleton.mp one)).1
    exact absurd zero (first ▸ by decide)

private theorem text_fit : ∀ i ∈ codes,
    i.base.toNat % 2 = 0 ∧ i.base.toNat + i.bytes.size ≤ 0xa00000 := by
  decide +kernel

private theorem loaded (small : bytes.size ≤ 0x100000) {i : CodeImage}
    (mem : i ∈ codes) : Loaded access i (first (parts bytes)) :=
  start_loaded (images_fit small)
    (List.mem_append_left _ (List.mem_map_of_mem (f := fun i : CodeImage => (i.base, i.bytes)) mem))
    (text_fit i mem)

/-- The jumps to the library are loaded. -/
theorem jumps_linked (small : bytes.size ≤ 0x100000) :
    Linked access BtcdJumpsRV64.image (first (parts bytes)) := fun k =>
  loaded small (List.mem_append_left _ (List.mem_map_of_mem (by cases k <;> simp [jumps])))

/-- The functions of BtcdWorkRV64 are loaded. -/
theorem work_linked (small : bytes.size ≤ 0x100000) :
    Linked access BtcdWorkRV64.image (first (parts bytes)) := fun k =>
  loaded small (List.mem_append_right _
    (List.mem_append_left _ (List.mem_map_of_mem (by cases k <;> simp [work]))))

/-- The functions of BtcdHeaderRV64 are loaded. -/
theorem header_linked (small : bytes.size ≤ 0x100000) :
    Linked access BtcdHeaderRV64.image (first (parts bytes)) := fun k =>
  loaded small (List.mem_append_right _
    (List.mem_append_right _
      (List.mem_append_left _ (List.mem_map_of_mem (by cases k <;> simp [header])))))

/-- The functions of BtcdSizesRV64 are loaded. -/
theorem sizes_linked (small : bytes.size ≤ 0x100000) :
    Linked access BtcdSizesRV64.image (first (parts bytes)) := fun k =>
  loaded small (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_right _
      (List.mem_append_left _ (List.mem_map_of_mem (by cases k <;> simp [sizes]))))))

/-- The functions of BtcdTimeRV64 are loaded. -/
theorem time_linked (small : bytes.size ≤ 0x100000) :
    Linked access BtcdTimeRV64.image (first (parts bytes)) := fun k =>
  loaded small (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_right _
      (List.mem_append_right _ (List.mem_append_left _
        (List.mem_map_of_mem (by cases k <;> simp [time])))))))

/-- The functions of BtcdSanityRV64 are loaded. -/
theorem sanity_linked (small : bytes.size ≤ 0x100000) :
    Linked access BtcdSanityRV64.image (first (parts bytes)) := fun k =>
  loaded small (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_right _
      (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
        (List.mem_map_of_mem (by cases k <;> simp [sanity]))))))))

/-- The functions of BtcdMerkleRV64 are loaded. -/
theorem merkle_linked (small : bytes.size ≤ 0x100000) :
    Linked access BtcdMerkleRV64.image (first (parts bytes)) := fun k =>
  loaded small (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_right _
      (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_left _ (List.mem_map_of_mem (by cases k <;> simp [merkle])))))))))

/-- The functions of BtcdContextRV64 are loaded. -/
theorem context_linked (small : bytes.size ≤ 0x100000) :
    Linked access BtcdContextRV64.image (first (parts bytes)) := fun k =>
  loaded small (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_right _
      (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_right _
          (List.mem_append_left _ (List.mem_map_of_mem (by cases k <;> simp [context]))))))))))

/-- The functions of BtcdSigOpsRV64 are loaded. -/
theorem sigOps_linked (small : bytes.size ≤ 0x100000) :
    Linked access BtcdSigOpsRV64.image (first (parts bytes)) := fun k =>
  loaded small (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_right _
      (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_right _
          (List.mem_append_right _
            (List.mem_append_left _
              (List.mem_map_of_mem (by cases k <;> simp [sigOps])))))))))))

/-- The functions of BtcdCheckpointRV64 are loaded. -/
theorem checkpoint_linked (small : bytes.size ≤ 0x100000) :
    Linked access BtcdCheckpointRV64.image (first (parts bytes)) := fun k =>
  loaded small (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_right _
      (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_right _
          (List.mem_append_right _
            (List.mem_append_right _
              (List.mem_append_left _
                (List.mem_map_of_mem (by cases k <;> simp [checkpoint]))))))))))))

/-- The functions of BtcdWitnessRV64 are loaded. -/
theorem witness_linked (small : bytes.size ≤ 0x100000) :
    Linked access BtcdWitnessRV64.image (first (parts bytes)) := fun k =>
  loaded small (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_right _
      (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_right _
          (List.mem_append_right _
            (List.mem_append_right _
              (List.mem_append_right _
                (List.mem_append_left _
                  (List.mem_map_of_mem (by cases k <;> simp [witness])))))))))))))

private theorem choice_loaded (small : bytes.size ≤ 0x100000) {i : CodeImage} (mem : i ∈ choice) :
    Loaded access i (first (parts bytes)) :=
  loaded small (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_right _
      (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_right _
          (List.mem_append_right _
            (List.mem_append_right _ (List.mem_append_right _
              (List.mem_append_right _ mem)))))))))))

/-- The functions of BtcdAcceptRV64 are loaded. -/
theorem accept_linked (small : bytes.size ≤ 0x100000) :
    Linked access BtcdAcceptRV64.image (first (parts bytes))
  | .acceptHeader => choice_loaded small (List.mem_append_left _ (List.mem_map_of_mem (.head _)))
  | .convTFlatJump => sanity_linked small .convTnoptrJump

/-- The functions of BtcdIndexRV64 are loaded. -/
theorem index_linked (small : bytes.size ≤ 0x100000) :
    Linked access BtcdIndexRV64.image (first (parts bytes)) := fun k =>
  choice_loaded small (List.mem_append_right _ (List.mem_append_left _
    (List.mem_map_of_mem (by cases k <;> simp [index]))))

/-- The functions of BtcdViewRV64 are loaded. -/
theorem view_linked (small : bytes.size ≤ 0x100000) :
    Linked access BtcdViewRV64.image (first (parts bytes)) := fun k =>
  choice_loaded small (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
    (List.mem_map_of_mem (by cases k <;> simp [view])))))

/-- The functions of BtcdLockRV64 are loaded. -/
theorem lock_linked (small : bytes.size ≤ 0x100000) :
    Linked access BtcdLockRV64.image (first (parts bytes)) := fun k =>
  choice_loaded small (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_left _ (List.mem_map_of_mem (by cases k <;> simp [lock]))))))

/-- The functions of BtcdBlockContextRV64 are loaded. -/
theorem block_linked (small : bytes.size ≤ 0x100000) :
    Linked access BtcdBlockContextRV64.image (first (parts bytes)) := fun k =>
  choice_loaded small (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_right _ (List.mem_append_left _
      (List.mem_map_of_mem (by cases k <;> simp [block])))))))

/-- The functions of BtcdBestRV64 are loaded. -/
theorem best_linked (small : bytes.size ≤ 0x100000) :
    Linked access BtcdBestRV64.image (first (parts bytes)) := fun k =>
  choice_loaded small (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
      (List.mem_map_of_mem (by cases k <;> simp [best]))))))))

/-- The functions of BtcdDeploymentRV64 are loaded. -/
theorem votes_linked (small : bytes.size ≤ 0x100000) :
    Linked access BtcdDeploymentRV64.image (first (parts bytes)) := fun k =>
  choice_loaded small (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_left _ (List.mem_map_of_mem (by cases k <;> simp [voteCode])))))))))

private theorem code_within (small : bytes.size ≤ 0x100000) {i : CodeImage} (mem : i ∈ codes) :
    Within (given (parts bytes)).I (i.base, i.bytes.size) :=
  (start_constant (t := (i.base, i.bytes)) (images_fit small) (List.mem_append_left _
    (List.mem_map_of_mem (f := fun i : CodeImage => (i.base, i.bytes)) mem))).own

private theorem choice_mem {i : CodeImage} (mem : i ∈ choice) : i ∈ codes :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_right _ (List.mem_append_right _ mem))))))))))

/-- The functions that count the votes are loaded and are inputs. -/
theorem voteInput_loaded (small : bytes.size ≤ 0x100000) :
    VoteInput (program serve) (given (parts bytes)) where
  start := ⟨jumps_linked small, votes_linked small, header_linked small, index_linked small,
    work_linked small, time_linked small⟩
  jumps k := code_within small (List.mem_append_left _
    (List.mem_map_of_mem (f := BtcdJumpsRV64.image) (a := k)
      (by cases k <;> simp [jumps])))
  votes k := code_within small (choice_mem (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_append_left _
      (List.mem_map_of_mem (f := BtcdDeploymentRV64.image) (a := k)
      (by cases k <;> simp [voteCode]))))))))))
  header k := code_within small (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_left _ (List.mem_map_of_mem (f := BtcdHeaderRV64.image) (a := k)
      (by cases k <;> simp [header])))))
  index k := code_within small (choice_mem (List.mem_append_right _ (List.mem_append_left _
    (List.mem_map_of_mem (f := BtcdIndexRV64.image) (a := k)
      (by cases k <;> simp [index])))))
  work k := code_within small (List.mem_append_right _
    (List.mem_append_left _ (List.mem_map_of_mem (f := BtcdWorkRV64.image) (a := k)
      (by cases k <;> simp [work]))))
  time k := code_within small (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_left _ (List.mem_map_of_mem (f := BtcdTimeRV64.image) (a := k)
      (by cases k <;> simp [time])))))))

/-- The functions of BtcdBlockRV64 are loaded. -/
theorem process_linked (small : bytes.size ≤ 0x100000) :
    Linked access BtcdBlockRV64.image (first (parts bytes)) := fun k =>
  choice_loaded small (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_append_left _
        (List.mem_map_of_mem (by cases k <;> simp [process]))))))))))

/-- So is the hash of a block. -/
theorem hash_linked (small : bytes.size ≤ 0x100000) :
    Linked access BtcdProcessRV64.image (first (parts bytes)) := fun
  | .blockHash => choice_loaded small (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
          (.head _)))))))))

/-- The type of `big.Int` is loaded. -/
theorem bigIntType_constant (small : bytes.size ≤ 0x100000) :
    Constant (given (parts bytes)) btcdRV64BigIntTypeBase btcdRV64BigIntType :=
  start_constant (images_fit small) (List.mem_append_right _ (.head _))

/-- The type of `big.Word` is loaded. -/
theorem wordType_constant (small : bytes.size ≤ 0x100000) :
    Constant (given (parts bytes)) btcdRV64WordTypeBase btcdRV64WordType :=
  start_constant (images_fit small) (List.mem_append_right _ (.tail _ (.head _)))

private theorem constant (small : bytes.size ≤ 0x100000) {t : Word × Array (BitVec 8)}
    (mem : t ∈ parts bytes) : Constant (given (parts bytes)) t.1 t.2 :=
  start_constant (images_fit small) mem

private theorem item {t : Word × Array (BitVec 8)} {i : Nat}
    (at_ : (constants bytes)[i]? = some t) : t ∈ parts bytes :=
  List.mem_append_right _ (List.mem_of_getElem? at_)

/-- The type descriptors are loaded. -/
theorem types_loaded (small : bytes.size ≤ 0x100000) : BtcdTypes (given (parts bytes)) where
  bigInt := constant small (item (i := 0) rfl)
  word := constant small (item (i := 1) rfl)
  limb := constant small (item (i := 22) rfl)
  ruleError := constant small (item (i := 2) rfl)
  hash := constant small (item (i := 3) rfl)
  time := constant small (item (i := 4) rfl)
  int64 := constant small (item (i := 19) rfl)
  blockNode := constant small (item (i := 5) rfl)

/-- The tables are loaded. -/
theorem tables_loaded (small : bytes.size ≤ 0x100000) :
    BtcdTables (program serve) (given (parts bytes)) where
  medianTime := ⟨constant small (item (i := 6) rfl), by decide, by decide, fun _ _ => trivial⟩
  blockNode := ⟨constant small (item (i := 7) rfl), by decide, by decide, fun _ _ => trivial⟩
  chain := ⟨constant small (item (i := 8) rfl), by decide, by decide, fun _ _ => trivial⟩
  billionInverse := ⟨(constant (t := (btcdRV64LimitsBase, btcdRV64Limits)) small
    (item (i := 11) rfl)).part 128 (by decide +kernel) (by decide +kernel), by decide, by decide,
    fun _ _ => trivial⟩

/-- The bytes of a constant. -/
theorem constant_holds {S : Given} {a : Nat} {l : List (BitVec 8)}
    (h : Constant S (BitVec.ofNat 64 a) l.toArray) (fit : a + l.length < 2 ^ 63) :
    Holds S a l := by
  refine ⟨fit, fun j lt => ⟨?_, ?_⟩⟩
  · rw [BitVec.ofNat_add]
    exact h.own _ (hits_offset (by simpa using lt))
  · rw [BitVec.ofNat_add]
    have := h.mapped j (by simpa using lt)
    simpa [lt] using this

private theorem ints (small : bytes.size ≤ 0x100000) :
    Holds (given (parts bytes)) 0x0e000000 bigBoth :=
  constant_holds (constant (t := bigVals) small (item (i := 21) rfl)) (by decide +kernel)

/-- The global variables have their values. -/
theorem globals_loaded (small : bytes.size ≤ 0x100000) :
    BtcdGlobals (program serve) (given (parts bytes)) where
  zone_shown := ⟨by decide, by decide, fun _ _ => trivial⟩
  zone_own := (constant (t := zone) small (item (i := 9) rfl)).own
  zone := Pinned.read_words (l := [localZone])
    (constant (t := zone) small (item (i := 9) rfl)).mapped (i := 0) (by decide)
  one := ⟨_, _, _, _, ⟨by decide, by decide, fun _ _ => trivial⟩,
    ((constant (t := bigVars) small (item (i := 20) rfl)).part (a := 0xa87250#64) 0
      (piece := Pinned.words [0x0e000000#64]) (by decide +kernel) (by decide +kernel)).own,
    Pinned.read_words (l := [0x0e000000#64, 0x0e000028#64])
      (constant (t := bigVars) small (item (i := 20) rfl)).mapped (i := 0) (by decide),
    (ints small).left.big (by decide) (by decide)⟩
  most := ⟨_, _, _, _, ⟨by decide, by decide, fun _ _ => trivial⟩,
    ((constant (t := bigVars) small (item (i := 20) rfl)).part (a := 0xa87250#64) 8
      (piece := Pinned.words [0x0e000028#64]) (by decide +kernel) (by decide +kernel)).own,
    Pinned.read_words (l := [0x0e000000#64, 0x0e000028#64])
      (constant (t := bigVars) small (item (i := 20) rfl)).mapped (i := 1) (by decide),
    (ints small).right.big (by decide +kernel) le_rfl⟩

/-- The type descriptors of the merkle root are loaded. -/
theorem merkleTypes_loaded (small : bytes.size ≤ 0x100000) :
    MerkleTypes (given (parts bytes)) where
  branches := constant small (item (i := 14) rfl)
  byte := constant small (item (i := 15) rfl)
  bool := constant small (item (i := 16) rfl)
  txPointer := constant small (item (i := 17) rfl)
  txBox := constant small (item (i := 18) rfl)

/-- The types of the arguments of a log line are loaded. -/
theorem logTypes_loaded (small : bytes.size ≤ 0x100000) : LogTypes (given (parts bytes)) where
  one := constant small (item (i := 23) rfl)
  two := constant small (item (i := 24) rfl)
  three := constant small (item (i := 25) rfl)

/-- The variable `log` is loaded. -/
theorem logVar_loaded (small : bytes.size ≤ 0x100000) :
    Constant (given (parts bytes)) logVar.1 logVar.2 :=
  constant small (item (i := 26) rfl)

/-- The entry for `Debugf` is loaded. -/
theorem logMethod_loaded (small : bytes.size ≤ 0x100000) :
    Constant (given (parts bytes)) logMethod.1 logMethod.2 :=
  constant small (item (i := 27) rfl)

/-- The entry for `Infof` is loaded. -/
theorem infoMethod_loaded (small : bytes.size ≤ 0x100000) :
    Constant (given (parts bytes)) infoMethod.1 infoMethod.2 :=
  constant small (item (i := 34) rfl)

/-- The entry for `Update` is loaded. -/
theorem updateMethod_loaded (small : bytes.size ≤ 0x100000) :
    Constant (given (parts bytes)) updateMethod.1 updateMethod.2 :=
  constant small (item (i := 35) rfl)

/-- The entry for `Tracef` is loaded. -/
theorem traceMethod_loaded (small : bytes.size ≤ 0x100000) :
    Constant (given (parts bytes)) traceMethod.1 traceMethod.2 :=
  constant small (item (i := 53) rfl)

private theorem suffix_constant {S : Given} {a : Word} {x y : List (BitVec 8)}
    (h : Constant S a (x ++ y).toArray) : Constant S (a + BitVec.ofNat 64 x.length) y.toArray := by
  have moved (j : Nat) : a + BitVec.ofNat 64 x.length + BitVec.ofNat 64 j =
      a + BitVec.ofNat 64 (x.length + j) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add]
  refine ⟨fun b hit => h.own b ?_, fun j lt => ?_⟩
  · have hit : (b - (a + BitVec.ofNat 64 x.length)).toNat < y.length := by
      simpa [Hits] using hit
    change (b - a).toNat < (x ++ y).toArray.size
    rw [List.size_toArray, List.length_append]
    have eq : b - a = b - (a + BitVec.ofNat 64 x.length) + BitVec.ofNat 64 x.length := by
      rw [← BitVec.sub_sub, BitVec.sub_add_cancel]
    rw [eq, BitVec.toNat_add, BitVec.toNat_ofNat]
    exact lt_of_le_of_lt (le_trans (Nat.mod_le _ _)
      (Nat.add_le_add_left (Nat.mod_le _ _) _)) (by omega)
  · have lt : j < y.length := by simpa using lt
    have := h.mapped (x.length + j) (by simp [lt])
    rw [moved, this]
    simp only [List.getElem!_toArray, List.getElem!_eq_getElem?_getD]
    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

private theorem page_constant (small : bytes.size ≤ 0x100000) :
    Constant (given (parts bytes)) scriptPage.1 scriptPage.2 :=
  constant small (item (i := 12) rfl)

/-- The limits of the script of a coinbase transaction are loaded. -/
theorem scriptLimits_constant (small : bytes.size ≤ 0x100000) :
    Constant (given (parts bytes)) btcdRV64ScriptLimitsBase btcdRV64ScriptLimits :=
  suffix_constant (a := btcdRV64EarlyStatesBase) (x := btcdRV64EarlyStates.toList.take 8)
    (page_constant small)

/-- The tables of the votes are loaded. -/
theorem voteTables_loaded (small : bytes.size ≤ 0x100000) :
    VoteTables (program serve) (given (parts bytes)) where
  header := ⟨constant small (item (i := 54) rfl), by decide, by decide, fun _ _ => trivial⟩
  asked := constant small (item (i := 55) rfl)
  checker := ⟨constant small (item (i := 56) rfl), by decide, by decide, fun _ _ => trivial⟩
  starter := ⟨constant small (item (i := 57) rfl), by decide, by decide, fun _ _ => trivial⟩
  ender := ⟨constant small (item (i := 58) rfl), by decide, by decide, fun _ _ => trivial⟩
  clock := ⟨constant small (item (i := 59) rfl), by decide, by decide, fun _ _ => trivial⟩
  numbers := ⟨constant small (item (i := 60) rfl), by decide +kernel, by decide +kernel,
    fun _ _ => trivial⟩
  early := ⟨(page_constant small).part (a := btcdRV64EarlyStatesBase) 0 (by decide +kernel)
    (by decide +kernel), by decide, by decide, fun _ _ => trivial⟩
  active := ⟨(page_constant small).part (a := btcdRV64EarlyStatesBase) 120 (by decide +kernel)
    (by decide +kernel), by decide, by decide, fun _ _ => trivial⟩
  failed := ⟨(page_constant small).part (a := btcdRV64EarlyStatesBase) 520 (by decide +kernel)
    (by decide +kernel), by decide, by decide, fun _ _ => trivial⟩

/-- The type of four arguments of a log line is loaded. -/
theorem fourValuesType_loaded (small : bytes.size ≤ 0x100000) :
    Constant (given (parts bytes)) btcdRV64FourValuesTypeBase btcdRV64FourValuesType :=
  constant small (item (i := 31) rfl)

/-- The type of a pointer to a node is loaded. -/
theorem nodePointerType_loaded (small : bytes.size ≤ 0x100000) :
    Constant (given (parts bytes)) btcdRV64NodePointerTypeBase btcdRV64NodePointerType :=
  constant small (item (i := 32) rfl)

/-- The type of the closure in `flushToDB` is loaded. -/
theorem flushClosureType_loaded (small : bytes.size ≤ 0x100000) :
    Constant (given (parts bytes)) btcdRV64FlushClosureTypeBase btcdRV64FlushClosureType :=
  constant small (item (i := 33) rfl)

/-- The opcode table and the type of its errors are loaded. -/
theorem opcodes_loaded (small : bytes.size ≤ 0x100000) :
    OpcodeRecords (program serve) (given (parts bytes)) where
  slot_shown := ⟨by decide, by decide, fun _ _ => trivial⟩
  slot_own := (constant (t := opcodeVar) small (item (i := 29) rfl)).own
  slot := Pinned.read_words (l := [0xa84c60#64])
    (constant (t := opcodeVar) small (item (i := 29) rfl)).mapped (i := 0) (by decide)
  shown := ⟨by decide, by decide, fun _ _ => trivial⟩
  own := by
    have := (constant (t := opcodeTable) small (item (i := 30) rfl)).own
    rwa [show opcodeTable.2.size = 8192 by simp [opcodeTable]] at this
  mapped := by
    intro i lt j low
    have size : btcdRV64Opcodes.size = 256 := by decide +kernel
    rw [size] at lt
    have := (constant (t := opcodeTable) small (item (i := 30) rfl)).mapped (i * 32 + j)
      (by simp only [opcodeTable, List.size_toArray, List.length_map, List.length_range]; omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    refine this.trans ?_
    simp only [opcodeTable, List.getElem!_toArray]
    rw [getElem!_pos _ _ (by simp only [List.length_map, List.length_range]; omega),
      List.getElem_map, List.getElem_range, show (i * 32 + j) / 32 = i by omega,
      show (i * 32 + j) % 32 = j by omega]
  error := constant small (item (i := 28) rfl)

/-- The type of an array of 32 bytes is loaded. -/
theorem hashBytesType_constant (small : bytes.size ≤ 0x100000) :
    Constant (given (parts bytes)) btcdRV64HashBytesTypeBase btcdRV64HashBytesType :=
  constant small (item (i := 36) rfl)

/-- The first bytes of a script with a commitment are loaded. -/
theorem magic_loaded (small : bytes.size ≤ 0x100000) :
    WitnessMagic (program serve) (given (parts bytes)) where
  shown := ⟨by decide, by decide, fun _ _ => trivial⟩
  own := (constant (t := magicVar) small (item (i := 37) rfl)).own
  data := Pinned.read_words (l := [0xa10e8c#64, 6#64, 6#64])
    (constant (t := magicVar) small (item (i := 37) rfl)).mapped (i := 0) (by decide)
  size := Pinned.read_words (l := [0xa10e8c#64, 6#64, 6#64])
    (constant (t := magicVar) small (item (i := 37) rfl)).mapped (i := 1) (by decide)
  text := by
    have held := constant (t := magicText) small (item (i := 38) rfl)
    refine ⟨⟨by decide, by decide, fun _ _ => trivial⟩, held.own, fun j lt => ?_⟩
    have lt : j < 6 := lt
    have := held.mapped j lt
    interval_cases j <;> exact this

/-- The types for the script builder are loaded. -/
theorem builderTypes_loaded (small : bytes.size ≤ 0x100000) :
    BuilderTypes (given (parts bytes)) where
  config := constant small (item (i := 39) rfl)
  builder := constant small (item (i := 40) rfl)

/-- The largest weight is loaded. -/
theorem weightLimit_constant (small : bytes.size ≤ 0x100000) :
    Constant (given (parts bytes)) btcdRV64WeightLimitBase btcdRV64WeightLimit :=
  constant small (item (i := 41) rfl)

/-- The type of a list is loaded. -/
theorem listType_constant (small : bytes.size ≤ 0x100000) :
    Constant (given (parts bytes)) btcdRV64ListTypeBase btcdRV64ListType :=
  constant small (item (i := 42) rfl)

/-- The type of a list element is loaded. -/
theorem elementType_constant (small : bytes.size ≤ 0x100000) :
    Constant (given (parts bytes)) btcdRV64ElementTypeBase btcdRV64ElementType :=
  constant small (item (i := 43) rfl)

/-- The type of a spent coin is loaded. -/
theorem spentOutputType_loaded (small : bytes.size ≤ 0x100000) :
    Constant (given (parts bytes)) btcdRV64SpentOutputTypeBase btcdRV64SpentOutputType :=
  constant small (item (i := 44) rfl)

/-- The types for a reorganization are loaded. -/
theorem switchTypes_loaded (small : bytes.size ≤ 0x100000) :
    SwitchTypes (given (parts bytes)) where
  block := constant small (item (i := 45) rfl)
  spent := constant small (item (i := 46) rfl)
  error := constant small (item (i := 47) rfl)
  load := constant small (item (i := 48) rfl)
  undo := constant small (item (i := 49) rfl)
  view := constant small (item (i := 50) rfl)

/-- The entry for `View` is loaded. -/
theorem viewMethod_loaded (small : bytes.size ≤ 0x100000) :
    Constant (given (parts bytes)) viewMethod.1 viewMethod.2 :=
  constant small (item (i := 51) rfl)

/-- The type of the closure that saves a block is loaded. -/
theorem storeClosureType_loaded (small : bytes.size ≤ 0x100000) :
    Constant (given (parts bytes)) btcdRV64StoreClosureTypeBase btcdRV64StoreClosureType :=
  constant small (item (i := 52) rfl)

/-- The type of the closure that asks the database is loaded. -/
theorem queryClosureType_loaded (small : bytes.size ≤ 0x100000) :
    Constant (given (parts bytes)) btcdRV64QueryClosureTypeBase btcdRV64QueryClosureType :=
  constant small (item (i := 61) rfl)

/-- The bound of the stack is in memory. -/
theorem guard_mem : guard ∈ parts bytes := item (i := 10) rfl

/-- The constants of the block checks are in memory. -/
theorem globals (small : bytes.size ≤ 0x100000) :
    Globals (program serve) (given (parts bytes)) where
  ruleError := start_constant (t := (btcdRV64RuleErrorTypeBase, btcdRV64RuleErrorType))
    (images_fit small) (List.mem_append_right _ (by simp))
  limits := start_constant (t := (btcdRV64LimitsBase, btcdRV64Limits))
    (images_fit small) (List.mem_append_right _ (by simp))
  limitsShown := ⟨by decide, by decide, fun _ _ => trivial⟩
  scripts := scriptLimits_constant small
  scriptsShown := ⟨by decide, by decide, fun _ _ => trivial⟩
  zeroHash := by
    have zero := start_constant (t := zeroHash) (images_fit small)
      (List.mem_append_right _ (by simp))
    refine ⟨⟨by decide, by decide, fun _ _ => trivial⟩, zero.own, fun j lt => ?_⟩
    have lt : j < 32 := by simpa using lt
    have := zero.mapped j lt
    interval_cases j <;> exact this

/-- So are the inputs. -/
theorem input_constant (small : bytes.size ≤ 0x100000) :
    Constant (given (parts bytes)) input bytes :=
  constant small (item (i := 62) rfl)

end BtcLean.Impl.ISA.RV64.Chain.Model
