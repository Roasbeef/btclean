import BtcLean.Impl.ISA.BlockImages.CoreBlockRV64
import BtcLean.Impl.ISA.BlockImages.CoreHeaderRV64
import BtcLean.Impl.ISA.BlockImages.CoreIndexRV64
import BtcLean.Impl.ISA.BlockImages.CoreUintRV64
import BtcLean.Impl.ISA.PinnedMemory
import BtcLean.Impl.ISA.RV64.Chain.Hasher
import BtcLean.Impl.ISA.RV64.Chain.Host
import BtcLean.Impl.ISA.RV64.Chain.ValueOut

/-!
  # The code of Core's block validation in one memory

  The memory has all functions and constants of the binary that the proofs of this
  directory use, and the guard of the stack. The caller adds further ranges, such as the
  arguments of a function.

  Checked claims:
  * `Fits.separate`: these ranges do not overlap if the further ranges do not.
  * `headers_linked`, `uints_linked`, `blocks_linked`, `indexes_linked`, `hashers_linked`:
    the code is loaded.
  * `constant`, `duplicate_constant`: so are the constants.
  * `host`: and the guard.
  * `given_low`, `owned_high`: the rights of the program to the ranges of a caller.
  * `extra_placed`: the further ranges have their bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.CoreModel

open BtcLean.Impl.Btcd.RiscV (Word Memory State Text.Mapped readLE)
open BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The first address of the writable memory. -/
abbrev high : Nat := 2 ^ 31

/-- The rights of the program. The code lies below the constants and the arguments. An address
has at most 47 bits, so x86-64 may use the same rights. -/
def access : Permissions where
  readable x := x.toNat < 2 ^ 47 ∧ x ≠ 0
  writable x := x.toNat < 2 ^ 47 ∧ high ≤ x.toNat
  executable x := x.toNat < 2 ^ 47 ∧ x.toNat < 2 ^ 24
  protectedCode x low := by
    have : (2 : Nat) ^ 24 ≤ high := by decide
    omega

/-- The functions for headers. -/
def headers : List CoreHeaderRV64 := [
  .getBlockSubsidy, .checkProofOfWork, .calculateNextWork, .calculateNextWorkBody, .getNextWork,
  .getMedianTimePast, .getAncestor, .buildSkip, .getBlockProof, .workCompare, .blockHash,
  .checkBlockHeader, .contextualCheckBlockHeader, .sortBlockTimesLoop, .sortBlockTimes]

/-- The functions for numbers of 256 bits. -/
def uints : List CoreUintRV64 := [
  .uintClear, .uintCopy, .uintOfWord, .uintAssign, .uintAssignWord, .uintNot, .uintNeg, .uintShl,
  .uintShr, .uintAdd, .uintSub, .uintAddWord, .uintIncr, .uintMulWord, .uintDiv, .uintCompare,
  .uintEqual, .uintBits, .uintLow, .uintPlus, .uintToArith, .arithToUint, .setCompact,
  .getCompact]

/-- The functions for blocks. -/
def blocks : List CoreBlockRV64 := [
  .getScriptOp, .sigOpCount, .legacySigOpCount, .computeMerkleRoot, .blockMerkleRoot,
  .blockWitnessMerkleRoot, .checkMerkleRoot, .compactSizeLength, .transactionLength, .isCoinBase,
  .checkTransaction, .checkBlock, .checkWitnessMalleation, .contextualCheckBlock, .growHashes,
  .stringOf, .stringAssign, .stringDispose, .stringCopy, .blockInvalid, .txInvalid, .setInsert,
  .setErase, .isFinalTx, .scriptCopy, .scriptInsert, .scriptCapacity]

/-- The functions for the block index. -/
def indexes : List CoreIndexRV64 := [
  .headerBefore, .headerFind, .headerRehash, .headerInsert, .entryPlace, .entryInsert,
  .addToBlockIndex, .treeNext, .treeNextMutable, .ancestorOf, .acceptBlockHeader]

/-- The hash functions. -/
def hashers : List CoreSha.Service := [
  .construct, .write, .finalize, .reset, .count, .output, .copy, .fill]

/-- All functions. -/
def codes : List CodeImage :=
  headers.map CoreHeaderRV64.image ++ (uints.map CoreUintRV64.image ++
    (blocks.map CoreBlockRV64.image ++ (indexes.map CoreIndexRV64.image ++
      hashers.map hasherImage)))

/-- The constants. -/
def constants : List (Word × Array (BitVec 8)) :=
  [(coreRV64PerInputBase, coreRV64PerInput), (coreRV64PerOutputBase, coreRV64PerOutput),
    (coreRV64PerItemBase, coreRV64PerItem), (coreRV64MaxMoneyBase, coreRV64MaxMoney),
    (coreRV64RootTextsBase, coreRV64RootTexts),
    (coreRV64CommitmentTextsBase, coreRV64CommitmentTexts),
    (coreRV64BlockTextsBase, coreRV64BlockTexts),
    (coreRV64FinalityTextsBase, coreRV64FinalityTexts),
    (coreRV64ContextTextsBase, coreRV64ContextTexts),
    (coreRV64TransactionTextsBase, coreRV64TransactionTexts),
    (coreRV64HeaderTextsBase, coreRV64HeaderTexts),
    (coreRV64HeaderContextTextsBase, coreRV64HeaderContextTexts),
    (coreRV64IndexTextsBase, coreRV64IndexTexts),
    (coreRV64EmptyTextBase, coreRV64EmptyText)]

/-- The address of the guard. -/
abbrev guard : Word := 0xe00000#64

/-- The pointer to the guard, and the guard. -/
def guards : List (Word × Array (BitVec 8)) :=
  [(guardSlot, Pinned.words [guard]), (guard, Pinned.words [0])]

/-- The ranges of the binary. -/
def binary : List (Word × Array (BitVec 8)) :=
  codes.map (fun i => (i.base, i.bytes)) ++ (constants ++ guards)

/-- The memory with the binary and further ranges. All other bytes are zero. -/
def first (extra : List (Word × Array (BitVec 8))) : Memory :=
  Pinned.lookup (binary ++ extra) fun _ => 0

/-- The memory has the bytes of all these ranges. -/
def Placed (parts : List (Word × Array (BitVec 8))) (m : Memory) : Prop :=
  ∀ t ∈ parts, Text.Mapped t.1 t.2 m

/-- The further ranges do not overlap, and they lie behind the binary. -/
structure Fits (extra : List (Word × Array (BitVec 8))) : Prop where
  /-- They do not overlap. -/
  apart : Pinned.Separate (Pinned.sizes extra)
  /-- They lie behind the binary. -/
  behind : ∀ t ∈ extra, 2 ^ 24 ≤ t.1.toNat ∧ t.1.toNat + t.2.size ≤ 2 ^ 47

private theorem binary_fits : Pinned.Separate (Pinned.sizes binary) ∧
    ∀ a ∈ Pinned.sizes binary, 0 < a.1 ∧ a.1 + a.2 ≤ 2 ^ 24 := by
  decide +kernel

variable {extra : List (Word × Array (BitVec 8))} {t : Word × Array (BitVec 8)}

/-- No two ranges overlap. -/
theorem Fits.separate (fit : Fits extra) : Pinned.Separate (Pinned.sizes (binary ++ extra)) := by
  rw [Pinned.sizes, List.map_append]
  refine List.pairwise_append.mpr ⟨binary_fits.1, fit.apart, fun a one b two => .inl ?_⟩
  obtain ⟨u, mem, rfl⟩ := List.mem_map.mp two
  exact Nat.le_trans (binary_fits.2 a one).2 (fit.behind u mem).1

private theorem text_fits : ∀ i ∈ codes, i.base.toNat % 2 = 0 := by decide +kernel

private theorem constants_fit : ∀ t ∈ constants ++ guards, t.1.toNat % 8 = 0 := by
  decide +kernel

/-- Memory below the writable part is given. -/
theorem given_low {a : Word} {n al : Nat} (aligned : a.toNat % al = 0) (some : 0 < a.toNat)
    (low : a.toNat + n ≤ high) : Given access al (a, n) := by
  have small : high ≤ 2 ^ 64 := by decide
  have at_ {x : Word} (hit : Hits (a, n) x) : a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + n := by
    have hit : (x - a).toNat < n := hit
    have small : high < 2 ^ 63 := by decide
    bv_omega
  refine ⟨⟨aligned, by dsimp only; omega, fun i lt => ⟨?_, fun zero => ?_⟩⟩, fun x hit own => ?_⟩
  · have := at_ (hits_offset lt)
    exact this.2.trans_le (low.trans (by decide))
  · have := at_ (hits_offset lt)
    rw [zero] at this
    exact absurd this.1 (Nat.not_le.mpr some)
  · have := at_ hit
    have := own.2
    omega

/-- Memory in the writable part belongs to the program. -/
theorem owned_high {a : Word} {n al : Nat} (aligned : a.toNat % al = 0) (above : high ≤ a.toNat)
    (low : a.toNat + n ≤ 2 ^ 47) : Owned access.readable access.writable al (a, n) := by
  have at_ (i : Nat) (lt : i < n) : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  refine ⟨⟨aligned, by dsimp only; omega, fun i lt => ⟨?_, fun zero => ?_⟩⟩, by dsimp only; omega,
    fun i lt => ?_⟩
  · rw [at_ i lt]
    omega
  · have := at_ i lt
    rw [zero] at this
    have some : 0 < high := by decide
    exact absurd this (by change 0 ≠ _; omega)
  · change (a + BitVec.ofNat 64 i).toNat < 2 ^ 47 ∧ high ≤ (a + BitVec.ofNat 64 i).toNat
    rw [at_ i lt]
    omega

private theorem mapped (fit : Fits extra) (mem : t ∈ binary) :
    Text.Mapped t.1 t.2 (first extra) := by
  have := (binary_fits.2 _ (List.mem_map_of_mem mem)).2
  exact Pinned.mapped fit.separate (List.mem_append_left _ mem) (by dsimp only at this; omega)

private theorem loaded (fit : Fits extra) {i : CodeImage} (mem : i ∈ codes) :
    Loaded access i (first extra) := by
  have own : (i.base, i.bytes) ∈ binary := List.mem_append_left _
    (List.mem_map_of_mem (f := fun i : CodeImage => (i.base, i.bytes)) mem)
  have fits := (binary_fits.2 _ (List.mem_map_of_mem own)).2
  dsimp only at fits
  refine ⟨mapped fit own, text_fits i mem, by omega, fun j lt => ?_⟩
  change (i.base + BitVec.ofNat 64 j).toNat < 2 ^ 47 ∧ (i.base + BitVec.ofNat 64 j).toNat < 2 ^ 24
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The functions for headers are loaded. -/
theorem headers_linked (fit : Fits extra) : Linked access CoreHeaderRV64.image (first extra) :=
  fun k => loaded fit (List.mem_append_left _ (List.mem_map_of_mem (by cases k <;> simp [headers])))

/-- The functions for numbers of 256 bits are loaded. -/
theorem uints_linked (fit : Fits extra) : Linked access CoreUintRV64.image (first extra) :=
  fun k => loaded fit (List.mem_append_right _ (List.mem_append_left _
    (List.mem_map_of_mem (by cases k <;> simp [uints]))))

/-- The functions for blocks are loaded. -/
theorem blocks_linked (fit : Fits extra) : Linked access CoreBlockRV64.image (first extra) :=
  fun k => loaded fit (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
    (List.mem_map_of_mem (by cases k <;> simp [blocks])))))

/-- The functions for the block index are loaded. -/
theorem indexes_linked (fit : Fits extra) : Linked access CoreIndexRV64.image (first extra) :=
  fun k => loaded fit (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_left _ (List.mem_map_of_mem (by cases k <;> simp [indexes]))))))

/-- The hash functions are loaded. -/
theorem hashers_linked (fit : Fits extra) : Linked access hasherImage (first extra) :=
  fun k => loaded fit (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_right _ (List.mem_map_of_mem (by cases k <;> simp [hashers]))))))

private theorem pinned (fit : Fits extra) (mem : t ∈ constants ++ guards) :
    Constant access t.1 t.2 (first extra) := by
  have own : t ∈ binary := List.mem_append_right _ mem
  obtain ⟨some, low⟩ := binary_fits.2 _ (List.mem_map_of_mem own)
  exact ⟨given_low (constants_fit t mem) some (Nat.le_trans low (by decide)), mapped fit own⟩

/-- The constants are loaded. -/
theorem constant (fit : Fits extra) (i : Nat) (at_ : constants[i]? = some t) :
    Constant access t.1 t.2 (first extra) :=
  pinned fit (List.mem_append_left _ (List.mem_of_getElem? at_))

private theorem duplicate_same : coreRV64DuplicateText.size = 10 ∧
    coreRV64TransactionTexts.size = 222 ∧
    ∀ i < 10, coreRV64TransactionTexts[168 + i]! = coreRV64DuplicateText[i]! := by
  decide +kernel

/-- The text for a known header is the end of a text for transactions. -/
theorem duplicate_constant (fit : Fits extra) :
    Constant access coreRV64DuplicateTextBase coreRV64DuplicateText (first extra) := by
  have whole := constant fit (t := (coreRV64TransactionTextsBase, coreRV64TransactionTexts)) 9 rfl
  obtain ⟨size, room, same⟩ := duplicate_same
  refine ⟨given_low (by decide) (by decide) (by rw [size]; decide), fun i lt => ?_⟩
  rw [size] at lt
  have at_ : coreRV64DuplicateTextBase + BitVec.ofNat 64 i =
      coreRV64TransactionTextsBase + BitVec.ofNat 64 (168 + i) := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    rfl
  rw [at_, whole.bytes (168 + i) (by dsimp only; omega)]
  exact same i lt

/-- The guard is in memory, and the library respects the rights of the program. -/
theorem host {lib : Library} {extra : List (Word × Array (BitVec 8))} (fit : Fits extra)
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen access s.mem t.mem)
    (bytes : lib.Covers (byteLibrary access)) : Host access lib guard (first extra) := by
  have slot := pinned (t := (guardSlot, Pinned.words [guard])) fit
    (List.mem_append_right _ (.head _))
  have cell := pinned (t := (guard, Pinned.words [0])) fit
    (List.mem_append_right _ (.tail _ (.head _)))
  exact {
    slot := slot.given.shown
    slotFixed := slot.given.fixed
    slotValue := (congrArg (readLE _ · 8) (BitVec.add_zero _)).symm.trans
      (Pinned.read_words (l := [guard]) slot.bytes (i := 0) (by decide))
    guard := cell.given.shown
    guardFixed := cell.given.fixed
    keep := keep
    bytes := bytes
    null := fun some => some.2 rfl }

/-- The further ranges have their bytes. -/
theorem extra_placed (fit : Fits extra) : Placed extra (first extra) := fun t mem => by
  have := (fit.behind t mem).2
  exact Pinned.mapped fit.separate (List.mem_append_right _ mem) (by omega)

end BtcLean.Impl.ISA.RV64.Chain.CoreModel
