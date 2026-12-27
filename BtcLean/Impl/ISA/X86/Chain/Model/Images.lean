import BtcLean.Impl.ISA.BlockImages.BtcdAcceptAMD64
import BtcLean.Impl.ISA.BlockImages.BtcdBlockContextAMD64
import BtcLean.Impl.ISA.BlockImages.BtcdCheckpointAMD64
import BtcLean.Impl.ISA.BlockImages.BtcdContextAMD64
import BtcLean.Impl.ISA.BlockImages.BtcdHeaderAMD64
import BtcLean.Impl.ISA.BlockImages.BtcdIndexAMD64
import BtcLean.Impl.ISA.BlockImages.BtcdLockAMD64
import BtcLean.Impl.ISA.BlockImages.BtcdMerkleAMD64
import BtcLean.Impl.ISA.BlockImages.BtcdSanityAMD64
import BtcLean.Impl.ISA.BlockImages.BtcdSigOpsAMD64
import BtcLean.Impl.ISA.BlockImages.BtcdSizesAMD64
import BtcLean.Impl.ISA.BlockImages.BtcdTimeAMD64
import BtcLean.Impl.ISA.BlockImages.BtcdViewAMD64
import BtcLean.Impl.ISA.BlockImages.BtcdWitnessAMD64
import BtcLean.Impl.ISA.BlockImages.BtcdWorkAMD64
import BtcLean.Impl.ISA.RV64.Chain.Model.Images
import BtcLean.Impl.ISA.X86.Chain.AcceptCode
import BtcLean.Impl.ISA.X86.Chain.BlockContextCode
import BtcLean.Impl.ISA.X86.Chain.BtcdGlobals
import BtcLean.Impl.ISA.X86.Chain.BtcdTables
import BtcLean.Impl.ISA.X86.Chain.BtcdTypes
import BtcLean.Impl.ISA.X86.Chain.BuilderTypes
import BtcLean.Impl.ISA.X86.Chain.Go.Globals
import BtcLean.Impl.ISA.X86.Chain.Go.OpcodeRecords
import BtcLean.Impl.ISA.X86.Chain.Go.WitnessMagic
import BtcLean.Impl.ISA.X86.Chain.LogTypes
import BtcLean.Impl.ISA.X86.Chain.MerkleTypes
import BtcLean.Impl.ISA.X86.Chain.Model.Near
import BtcLean.Impl.ISA.X86.Chain.Model.Start
import BtcLean.Impl.ISA.X86.Chain.SanityCode

/-!
  # The code of btcd's block validation on x86-64 in one memory

  The memory has all functions and constants that the proofs about headers and
  about the structure of blocks use. No proof uses the numbers in the two tables
  `numbers` and `limits`, so they are zero here. The memory also has room for
  the inputs of a function at one lower address. The addresses are those of the
  binary. The big integers of the global variables and the logger are objects
  that the start of the program creates, so they have addresses of their own.

  Checked claims:
  * `images_fit`: these ranges do not overlap.
  * `behind_free`: no range has the bytes behind the inputs.
  * `inputs_low`: all ranges have small addresses.
  * `null_free`: no range has the address zero.
  * `code_linked`, `sanity_linked`, `context_linked`, `merkleTypes_loaded`,
    `builderTypes_loaded`, `hashBytesType_loaded`, `blockGlobals_loaded`,
    `opcodes_loaded`, `magic_loaded`, `types_loaded`, `logTypes_loaded`,
    `tables_loaded`, `globals_loaded`, `fourValuesType_loaded`,
    `nodePointerType_loaded`, `flushClosureType_loaded`, `logVar_loaded`,
    `logMethod_loaded`, `infoMethod_loaded` and `updateMethod_loaded`: the memory
    has the code, the constants and the global variables.
-/

namespace BtcLean.Impl.ISA.X86.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.BlockImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.Chain.Model (Fit Holds access bigBoth bigVals constant_holds first given
  guard input logObject start_constant)
open BtcLean.Impl.ISA.RV64.Go (Constant)
open BtcLean.Impl.ISA.Symbolic
open Go Wide

/-- The functions of BtcdWorkAMD64. -/
def work : List BtcdWorkAMD64 := [.hashToBig, .compactToBig, .bigToCompact, .calcWork]

/-- The functions of BtcdHeaderAMD64. -/
def header : List BtcdHeaderAMD64 := [
  .checkPow, .headerSanity, .headerContext, .noTimeWarp, .nextDifficulty, .testNetDifficulty,
  .medianTime, .initNode, .nodeBits, .nodeHeight, .nodeTimestamp, .nodeParent, .nodeRelative,
  .nodeBuildAncestor, .nodeEquals, .nodeIsAncestor]

/-- The functions of BtcdContextAMD64. -/
def context : List BtcdContextAMD64 := [
  .chainParams, .chainInterval, .chainMinTimespan, .chainMaxTimespan]

/-- The functions of BtcdCheckpointAMD64. -/
def points : List BtcdCheckpointAMD64 := [
  .verifyCheckpoint, .findCheckpoint, .matchCheckpoint, .searchCheckpoint]

/-- The functions of BtcdTimeAMD64. -/
def time : List BtcdTimeAMD64 := [.timeAfter, .timeBefore, .timeEqual, .timeAdd, .timeAddSec]

/-- The functions of BtcdAcceptAMD64. -/
def accept : List BtcdAcceptAMD64 := [.acceptHeader]

/-- The functions of BtcdIndexAMD64. -/
def index : List BtcdIndexAMD64 := [
  .indexHave, .indexLookup, .indexAdd, .indexStatus, .indexSetStatus, .indexFlush]

/-- The functions of BtcdViewAMD64. -/
def view : List BtcdViewAMD64 := [
  .viewTip, .viewSetTip, .viewFill, .viewContains, .viewNode, .viewFork, .viewSearch]

/-- The functions of BtcdLockAMD64. -/
def lock : List BtcdLockAMD64 := [.writeLock, .writeUnlock]

/-- The functions of BtcdSizesAMD64. -/
def sizes : List BtcdSizesAMD64 := [.txBaseSize, .txSize, .blockBaseSize, .blockSize, .blockWeight]

/-- The functions of BtcdSanityAMD64. -/
def sanity : List BtcdSanityAMD64 := [.txSanity, .blockSanity]

/-- The functions of BtcdMerkleAMD64. -/
def merkle : List BtcdMerkleAMD64 := [
  .merkleBranches, .merkleAdd, .merkleStore, .merkleRoot, .txHash, .txWitnessHash,
  .wireWitnessHash, .blockTransactions]

/-- The functions of BtcdSigOpsAMD64. -/
def sigOps : List BtcdSigOpsAMD64 := [.tokenNext, .countScript, .countTx]

/-- The functions of BtcdWitnessAMD64. -/
def witness : List BtcdWitnessAMD64 := [.extractWitness, .checkWitness, .doubleHashSlice]

/-- The functions of BtcdBlockContextAMD64. -/
def block : List BtcdBlockContextAMD64 := [
  .isFinalized, .coinbaseHeight, .serializedHeight, .compareScript, .allocOption, .newBuilder,
  .addInt, .addData, .pushData, .blockContext]

/-- All functions, one list for each image. -/
def families : List (List CodeImage) :=
  [work.map BtcdWorkAMD64.image,
    header.map BtcdHeaderAMD64.image,
    context.map BtcdContextAMD64.image,
    points.map BtcdCheckpointAMD64.image,
    time.map BtcdTimeAMD64.image,
    accept.map BtcdAcceptAMD64.image,
    index.map BtcdIndexAMD64.image,
    view.map BtcdViewAMD64.image,
    lock.map BtcdLockAMD64.image,
    sizes.map BtcdSizesAMD64.image,
    sanity.map BtcdSanityAMD64.image,
    merkle.map BtcdMerkleAMD64.image,
    sigOps.map BtcdSigOpsAMD64.image,
    witness.map BtcdWitnessAMD64.image,
    block.map BtcdBlockContextAMD64.image]

/-- The variable `time.Local`. -/
def zone : Word × Array (BitVec 8) := (0xf97060#64, Pinned.words [localZone])

/-- The variables for the integers 1 and 2 ^ 256 of the package `workmath`. -/
def bigVars : Word × Array (BitVec 8) :=
  (0xfb1118#64, Pinned.words [0x0e000000#64, 0x0e000028#64])

/-- The table of the methods of the logger. -/
abbrev logTable : Word := 0xb09880#64

/-- The variable `log` of the package `blockchain`. -/
def logVar : Word × Array (BitVec 8) := (0xfb1620#64, Pinned.words [logTable, logObject])

/-- The entry for `Debugf` in the table of the methods of a logger. -/
def logMethod : Word × Array (BitVec 8) := (0xb098b0#64, Pinned.words [0x77d420#64])

/-- The entry for `Infof` in this table. -/
def infoMethod : Word × Array (BitVec 8) := (0xb098d0#64, Pinned.words [0x77d560#64])

/-- The entry for `Update` in the table of the methods of a database. -/
def updateMethod : Word × Array (BitVec 8) := (0xb04f50#64, Pinned.words [0x82d380#64])

/-- The table of small numbers for the messages. -/
def numbers : Word × Array (BitVec 8) := (0xaf5e00#64, (List.replicate 2048 0#8).toArray)

/-- The limits for the messages. -/
def limits : Word × Array (BitVec 8) := (0xaf8000#64, (List.replicate 1024 0#8).toArray)

/-- The variable `zeroHash`. -/
def zeroHash : Word × Array (BitVec 8) := (0xfd60e0#64, (List.replicate 32 0#8).toArray)

/-- The variable that points to the opcode table of the package `txscript`. -/
def opcodeVar : Word × Array (BitVec 8) := (0xfb0f08#64, Pinned.words [0xfaeb20#64])

/-- The bytes of this table. -/
def opcodeTable : Word × Array (BitVec 8) :=
  (0xfaeb20#64, ((List.range 8192).map fun k =>
    (btcdAMD64Opcodes[k / 32]! >>> (8 * (k % 32))).truncate 8).toArray)

/-- The variable `WitnessMagicBytes` of the package `blockchain`. -/
def magicVar : Word × Array (BitVec 8) :=
  (0xf9bae0#64, Pinned.words [0xf4ae8c#64, 6#64, 6#64])

/-- The bytes of this variable. -/
def magicText : Word × Array (BitVec 8) :=
  (0xf4ae8c#64, (BlockRules.commitmentHeader.map UInt8.toBitVec).toArray)

/-- The constants, the global variables and the inputs. -/
abbrev constants (bytes : Array (BitVec 8)) : List (Word × Array (BitVec 8)) :=
  [(btcdAMD64BigIntTypeBase, btcdAMD64BigIntType), (btcdAMD64WordTypeBase, btcdAMD64WordType),
    (btcdAMD64LimbTypeBase, btcdAMD64LimbType),
    (btcdAMD64RuleErrorTypeBase, btcdAMD64RuleErrorType),
    (btcdAMD64HashTypeBase, btcdAMD64HashType), (btcdAMD64TimeTypeBase, btcdAMD64TimeType),
    (btcdAMD64Int64TypeBase, btcdAMD64Int64Type),
    (btcdAMD64BlockNodeTypeBase, btcdAMD64BlockNodeType),
    (btcdAMD64MedianTimeTableBase, btcdAMD64MedianTimeTable),
    (btcdAMD64BlockNodeTableBase, btcdAMD64BlockNodeTable),
    (btcdAMD64ChainTableBase, btcdAMD64ChainTable), zone, guard, bigVars, bigVals,
    (btcdAMD64OneValueTypeBase, btcdAMD64OneValueType),
    (btcdAMD64TwoValuesTypeBase, btcdAMD64TwoValuesType),
    (btcdAMD64ThreeValuesTypeBase, btcdAMD64ThreeValuesType),
    (btcdAMD64FourValuesTypeBase, btcdAMD64FourValuesType),
    (btcdAMD64NodePointerTypeBase, btcdAMD64NodePointerType),
    (btcdAMD64FlushClosureTypeBase, btcdAMD64FlushClosureType), logVar, logMethod, infoMethod,
    updateMethod, numbers, limits, zeroHash, (btcdAMD64BranchesTypeBase, btcdAMD64BranchesType),
    (btcdAMD64ByteTypeBase, btcdAMD64ByteType), (btcdAMD64BoolTypeBase, btcdAMD64BoolType),
    (btcdAMD64TxPointerTypeBase, btcdAMD64TxPointerType),
    (btcdAMD64TxBoxTypeBase, btcdAMD64TxBoxType),
    (btcdAMD64ScriptErrorTypeBase, btcdAMD64ScriptErrorType), opcodeVar, opcodeTable,
    (btcdAMD64HashBytesTypeBase, btcdAMD64HashBytesType), magicVar, magicText,
    (btcdAMD64BuilderConfigTypeBase, btcdAMD64BuilderConfigType),
    (btcdAMD64BuilderTypeBase, btcdAMD64BuilderType), (input, bytes)]

/-- All ranges of the memory. -/
def parts (bytes : Array (BitVec 8)) : List (Word × Array (BitVec 8)) :=
  families.flatten.map (fun i => (i.base, i.bytes)) ++ constants bytes

variable {bytes : Array (BitVec 8)} {serve : Word → State → State} {x : Word}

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

/-- The range that has an input. -/
private theorem range_of (own : (given (parts bytes)).I x) :
    ∃ a ∈ Pinned.sizes (parts bytes), a.1 ≤ x.toNat ∧ x.toNat < a.1 + a.2 := by
  obtain ⟨t, mem, at_⟩ := List.any_eq_true.mp own
  exact ⟨_, List.mem_map_of_mem
    (f := fun t : Word × Array (BitVec 8) => (t.1.toNat, t.2.size)) mem, of_decide_eq_true at_⟩

/-- All ranges lie below the heap. -/
theorem inputs_low (small : bytes.size ≤ 0x100000) (own : (given (parts bytes)).I x) :
    x.toNat < 0x10000000 := by
  obtain ⟨a, mem, at_⟩ := range_of own
  have := (images_fit small).2 a mem
  omega

/-- The page behind the inputs belongs to no range. -/
theorem behind_free (small : bytes.size ≤ 0x100000)
    (hit : Hits (BitVec.ofNat 64 (0x0f001000 + bytes.size), 0x1000) x) :
    0x0f001000 ≤ x.toNat ∧ x.toNat < 0x10000000 ∧ ¬(given (parts bytes)).I x := by
  have hit : (x - BitVec.ofNat 64 (0x0f001000 + bytes.size)).toNat < 0x1000 := hit
  have near : 0x0f001000 + bytes.size ≤ x.toNat ∧ x.toNat < 0x0f002000 + bytes.size := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat] at hit
    omega
  refine ⟨by omega, by omega, fun own => ?_⟩
  obtain ⟨a, mem, at_⟩ := range_of own
  rw [sizes_eq] at mem
  rcases List.mem_append.mp mem with mem | one
  · have := (most_fit.2 a mem).1
    change _ ≤ 0x0f001000 at this
    omega
  · obtain rfl := List.mem_singleton.mp one
    change 0x0f001000 ≤ _ ∧ _ < 0x0f001000 + _ at at_
    omega

/-- The address zero belongs to no range. -/
theorem null_free : ¬(given (parts bytes)).I 0#64 := fun own => by
  obtain ⟨a, mem, zero, -⟩ := range_of own
  rw [sizes_eq] at mem
  rcases List.mem_append.mp mem with mem | one
  · exact absurd zero (Nat.not_le.mpr (most_fit.2 _ mem).2)
  · obtain rfl := List.mem_singleton.mp one
    exact absurd zero (show ¬input.toNat ≤ 0 by decide)

private theorem text_fit : ∀ i ∈ families.flatten, i.base.toNat + i.bytes.size ≤ 0xa00000 := by
  decide +kernel

private theorem family (small : bytes.size ≤ 0x100000) {i : Nat} {l : List CodeImage}
    {c : CodeImage} (at_ : families[i]? = some l) (mem : c ∈ l) :
    Loaded access c (first (parts bytes)) := by
  have mem : c ∈ families.flatten :=
    List.mem_flatten.mpr ⟨l, List.mem_of_getElem? at_, mem⟩
  exact start_loaded (images_fit small) (List.mem_append_left _
    (List.mem_map_of_mem (f := fun i : CodeImage => (i.base, i.bytes)) mem)) (text_fit c mem)

/-- The code is loaded. -/
theorem code_linked (small : bytes.size ≤ 0x100000) :
    AcceptCode (program serve) (first (parts bytes)) where
  work k := family small (i := 0) rfl (List.mem_map_of_mem (by cases k <;> simp [work]))
  header k := family small (i := 1) rfl (List.mem_map_of_mem (by cases k <;> simp [header]))
  context k := family small (i := 2) rfl (List.mem_map_of_mem (by cases k <;> simp [context]))
  points k := family small (i := 3) rfl (List.mem_map_of_mem (by cases k <;> simp [points]))
  time k := family small (i := 4) rfl (List.mem_map_of_mem (by cases k <;> simp [time]))
  accept k := family small (i := 5) rfl (List.mem_map_of_mem (by cases k; simp [accept]))
  index k := family small (i := 6) rfl (List.mem_map_of_mem (by cases k <;> simp [index]))
  view k := family small (i := 7) rfl (List.mem_map_of_mem (by cases k <;> simp [view]))
  lock k := family small (i := 8) rfl (List.mem_map_of_mem (by cases k <;> simp [lock]))

private theorem merkle_linked (small : bytes.size ≤ 0x100000) :
    Linked access BtcdMerkleAMD64.image (first (parts bytes)) := fun k =>
  family small (i := 11) rfl (List.mem_map_of_mem (by cases k <;> simp [merkle]))

private theorem sizes_linked (small : bytes.size ≤ 0x100000) :
    Linked access BtcdSizesAMD64.image (first (parts bytes)) := fun k =>
  family small (i := 9) rfl (List.mem_map_of_mem (by cases k <;> simp [sizes]))

/-- The code of checkBlockSanity is loaded. -/
theorem sanity_linked (small : bytes.size ≤ 0x100000) :
    SanityCode (program serve) (first (parts bytes)) where
  sanity k := family small (i := 10) rfl (List.mem_map_of_mem (by cases k <;> simp [sanity]))
  sizes := sizes_linked small
  merkle := merkle_linked small
  sigOps k := family small (i := 12) rfl (List.mem_map_of_mem (by cases k <;> simp [sigOps]))
  header := (code_linked (serve := serve) small).header
  work := (code_linked (serve := serve) small).work
  time := (code_linked (serve := serve) small).time

/-- The code of checkBlockContext is loaded. -/
theorem context_linked (small : bytes.size ≤ 0x100000) :
    BlockContextCode (program serve) (first (parts bytes)) where
  work := (code_linked (serve := serve) small).work
  header := (code_linked (serve := serve) small).header
  context := (code_linked (serve := serve) small).context
  points := (code_linked (serve := serve) small).points
  time := (code_linked (serve := serve) small).time
  block k := family small (i := 14) rfl (List.mem_map_of_mem (by cases k <;> simp [block]))
  witness k := family small (i := 13) rfl (List.mem_map_of_mem (by cases k <;> simp [witness]))
  merkle := merkle_linked small
  sizes := sizes_linked small

private theorem item (small : bytes.size ≤ 0x100000) {t : Word × Array (BitVec 8)} {i : Nat}
    (at_ : (constants bytes)[i]? = some t) : Constant (given (parts bytes)) t.1 t.2 :=
  start_constant (images_fit small) (List.mem_append_right _ (List.mem_of_getElem? at_))

/-- The type descriptors are loaded. -/
theorem types_loaded (small : bytes.size ≤ 0x100000) : BtcdTypes (given (parts bytes)) where
  bigInt := item small (i := 0) rfl
  word := item small (i := 1) rfl
  limb := item small (i := 2) rfl
  ruleError := item small (i := 3) rfl
  hash := item small (i := 4) rfl
  time := item small (i := 5) rfl
  int64 := item small (i := 6) rfl
  blockNode := item small (i := 7) rfl

private theorem near (small : bytes.size ≤ 0x100000) : Near (given (parts bytes)) := fun _ own =>
  (inputs_low small own).trans (by decide)

/-- The tables are loaded. -/
theorem tables_loaded (small : bytes.size ≤ 0x100000) :
    BtcdTables (program serve) (given (parts bytes)) where
  medianTime := ⟨item small (i := 8) rfl, near_shown (near small) (item small (i := 8) rfl).own
    ⟨by decide, by decide, fun _ _ => trivial⟩⟩
  blockNode := ⟨item small (i := 9) rfl, near_shown (near small) (item small (i := 9) rfl).own
    ⟨by decide, by decide, fun _ _ => trivial⟩⟩
  chain := ⟨item small (i := 10) rfl, near_shown (near small) (item small (i := 10) rfl).own
    ⟨by decide, by decide, fun _ _ => trivial⟩⟩

private theorem ints (small : bytes.size ≤ 0x100000) :
    Holds (given (parts bytes)) 0x0e000000 bigBoth :=
  constant_holds (item small (t := bigVals) (i := 14) rfl) (by decide +kernel)

/-- The global variables have their values. -/
theorem globals_loaded (small : bytes.size ≤ 0x100000) :
    BtcdGlobals (program serve) (given (parts bytes)) := by
  have zone_ := item small (t := zone) (i := 11) rfl
  have vars := item small (t := bigVars) (i := 13) rfl
  have one := (vars.part (a := 0xfb1118#64) 0 (piece := Pinned.words [0x0e000000#64])
    (by decide +kernel) (by decide +kernel)).own
  have most := (vars.part (a := 0xfb1118#64) 8 (piece := Pinned.words [0x0e000028#64])
    (by decide +kernel) (by decide +kernel)).own
  exact {
    zone_shown := near_shown (near small) (s := (0xf97060#64, 8)) zone_.own
      ⟨by decide, by decide, fun _ _ => trivial⟩
    zone_own := zone_.own
    zone := Pinned.read_words (l := [localZone]) zone_.mapped (i := 0) (by decide)
    one := ⟨_, _, _, _, near_shown (near small) (s := (0xfb1118#64, 8)) one
        ⟨by decide, by decide, fun _ _ => trivial⟩, one,
      Pinned.read_words (l := [0x0e000000#64, 0x0e000028#64]) vars.mapped (i := 0) (by decide),
      near_big (near small) ((ints small).left.big (serve := fun _ t => t) (by decide)
        (by decide))⟩
    most := ⟨_, _, _, _, near_shown (near small) (s := (0xfb1120#64, 8)) most
        ⟨by decide, by decide, fun _ _ => trivial⟩, most,
      Pinned.read_words (l := [0x0e000000#64, 0x0e000028#64]) vars.mapped (i := 1) (by decide),
      near_big (near small) ((ints small).right.big (serve := fun _ t => t) (by decide +kernel)
        le_rfl)⟩ }

/-- The types of the arguments of a log line are loaded. -/
theorem logTypes_loaded (small : bytes.size ≤ 0x100000) : LogTypes (given (parts bytes)) where
  one := item small (i := 15) rfl
  two := item small (i := 16) rfl
  three := item small (i := 17) rfl

/-- The type of four arguments of a log line is loaded. -/
theorem fourValuesType_loaded (small : bytes.size ≤ 0x100000) :
    Constant (given (parts bytes)) btcdAMD64FourValuesTypeBase btcdAMD64FourValuesType :=
  item small (i := 18) rfl

/-- The type of a pointer to a node is loaded. -/
theorem nodePointerType_loaded (small : bytes.size ≤ 0x100000) :
    Constant (given (parts bytes)) btcdAMD64NodePointerTypeBase btcdAMD64NodePointerType :=
  item small (i := 19) rfl

/-- The type of the closure in `flushToDB` is loaded. -/
theorem flushClosureType_loaded (small : bytes.size ≤ 0x100000) :
    Constant (given (parts bytes)) btcdAMD64FlushClosureTypeBase btcdAMD64FlushClosureType :=
  item small (i := 20) rfl

/-- The variable `log` is loaded. -/
theorem logVar_loaded (small : bytes.size ≤ 0x100000) :
    Constant (given (parts bytes)) logVar.1 logVar.2 := item small (i := 21) rfl

/-- The entry for `Debugf` is loaded. -/
theorem logMethod_loaded (small : bytes.size ≤ 0x100000) :
    Constant (given (parts bytes)) logMethod.1 logMethod.2 := item small (i := 22) rfl

/-- The entry for `Infof` is loaded. -/
theorem infoMethod_loaded (small : bytes.size ≤ 0x100000) :
    Constant (given (parts bytes)) infoMethod.1 infoMethod.2 := item small (i := 23) rfl

/-- The entry for `Update` is loaded. -/
theorem updateMethod_loaded (small : bytes.size ≤ 0x100000) :
    Constant (given (parts bytes)) updateMethod.1 updateMethod.2 := item small (i := 24) rfl

/-- The type descriptors of the merkle root are loaded. -/
theorem merkleTypes_loaded (small : bytes.size ≤ 0x100000) :
    MerkleTypes (given (parts bytes)) where
  branches := item small (i := 28) rfl
  byte := item small (i := 29) rfl
  bool := item small (i := 30) rfl
  txPointer := item small (i := 31) rfl
  txBox := item small (i := 32) rfl

/-- The type of an array of 32 bytes is loaded. -/
theorem hashBytesType_loaded (small : bytes.size ≤ 0x100000) :
    Constant (given (parts bytes)) btcdAMD64HashBytesTypeBase btcdAMD64HashBytesType :=
  item small (i := 36) rfl

/-- The types for the script builder are loaded. -/
theorem builderTypes_loaded (small : bytes.size ≤ 0x100000) :
    BuilderTypes (given (parts bytes)) where
  config := item small (i := 39) rfl
  builder := item small (i := 40) rfl

private theorem numbers_own (small : bytes.size ≤ 0x100000) :
    Within (given (parts bytes)).I (0xaf5e00#64, 2048) := by
  have := (item small (t := numbers) (i := 25) rfl).own
  rwa [show numbers.2.size = 2048 by
    rw [numbers, List.size_toArray, List.length_replicate]] at this

private theorem limits_own (small : bytes.size ≤ 0x100000) :
    Within (given (parts bytes)).I (0xaf8000#64, 1024) := by
  have := (item small (t := limits) (i := 26) rfl).own
  rwa [show limits.2.size = 1024 by
    rw [limits, List.size_toArray, List.length_replicate]] at this

/-- The tables for the messages and the hash of zeros are loaded. -/
theorem blockGlobals_loaded (small : bytes.size ≤ 0x100000) :
    Globals (program serve) (given (parts bytes)) where
  ruleError := item small (i := 3) rfl
  numbers := numbers_own small
  numbersShown := near_shown (near small) (numbers_own small)
    ⟨by decide, by decide, fun _ _ => trivial⟩
  limits := limits_own small
  limitsShown := near_shown (near small) (limits_own small)
    ⟨by decide, by decide, fun _ _ => trivial⟩
  zeroHash := by
    have held := item small (t := zeroHash) (i := 27) rfl
    refine ⟨near_shown (near small) held.own ⟨by decide, by decide, fun _ _ => trivial⟩, held.own,
      fun j lt => (held.mapped j lt).trans ?_⟩
    have lt : j < 32 := lt
    interval_cases j <;> rfl

private theorem table_own (small : bytes.size ≤ 0x100000) :
    Within (given (parts bytes)).I (0xfaeb20#64, 8192) := by
  have := (item small (t := opcodeTable) (i := 35) rfl).own
  rwa [show opcodeTable.2.size = 8192 by simp [opcodeTable]] at this

/-- The opcode table and the type of its errors are loaded. -/
theorem opcodes_loaded (small : bytes.size ≤ 0x100000) :
    OpcodeRecords (program serve) (given (parts bytes)) where
  slot_shown := near_shown (near small) (item small (t := opcodeVar) (i := 34) rfl).own
    ⟨by decide, by decide, fun _ _ => trivial⟩
  slot_own := (item small (t := opcodeVar) (i := 34) rfl).own
  slot := Pinned.read_words (l := [0xfaeb20#64])
    (item small (t := opcodeVar) (i := 34) rfl).mapped (i := 0) (by decide)
  shown := near_shown (near small) (table_own small) ⟨by decide, by decide, fun _ _ => trivial⟩
  own := table_own small
  mapped := by
    intro i lt j low
    have size : btcdAMD64Opcodes.size = 256 := by decide +kernel
    rw [size] at lt
    have := (item small (t := opcodeTable) (i := 35) rfl).mapped (i * 32 + j)
      (by simp only [opcodeTable, List.size_toArray, List.length_map, List.length_range]; omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    refine this.trans ?_
    simp only [opcodeTable, List.getElem!_toArray]
    rw [getElem!_pos _ _ (by simp only [List.length_map, List.length_range]; omega),
      List.getElem_map, List.getElem_range, show (i * 32 + j) / 32 = i by omega,
      show (i * 32 + j) % 32 = j by omega]
  error := item small (i := 33) rfl

/-- The first bytes of a script with a commitment are loaded. -/
theorem magic_loaded (small : bytes.size ≤ 0x100000) :
    WitnessMagic (program serve) (given (parts bytes)) := by
  have var := item small (t := magicVar) (i := 37) rfl
  have held := item small (t := magicText) (i := 38) rfl
  exact {
    shown := near_shown (near small) (s := (0xf9bae0#64, 24)) var.own
      ⟨by decide, by decide, fun _ _ => trivial⟩
    own := var.own
    data := Pinned.read_words (l := [0xf4ae8c#64, 6#64, 6#64]) var.mapped (i := 0) (by decide)
    size := Pinned.read_words (l := [0xf4ae8c#64, 6#64, 6#64]) var.mapped (i := 1) (by decide)
    text := by
      refine ⟨near_shown (near small) held.own ⟨by decide, by decide, fun _ _ => trivial⟩,
        held.own, fun j lt => ?_⟩
      have lt : j < 6 := lt
      have := held.mapped j lt
      interval_cases j <;> exact this }

/-- The bound of the stack is in memory. -/
theorem guard_mem : guard ∈ parts bytes :=
  List.mem_append_right _ (List.mem_of_getElem? (i := 12) rfl)

/-- So are the inputs. -/
theorem input_holds {l : List (BitVec 8)} (small : l.length ≤ 0x100000) :
    Holds (given (parts l.toArray)) 0x0f001000 l :=
  constant_holds (item (by simpa using small) (t := (input, l.toArray)) (i := 41) rfl) (by omega)

end BtcLean.Impl.ISA.X86.Chain.Model
