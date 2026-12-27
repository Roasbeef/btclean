import BtcLean.Impl.ISA.BlockImages.CoreBlockAMD64
import BtcLean.Impl.ISA.BlockImages.CoreDataAMD64
import BtcLean.Impl.ISA.BlockImages.CoreHeaderAMD64
import BtcLean.Impl.ISA.BlockImages.CoreIndexAMD64
import BtcLean.Impl.ISA.BlockImages.CoreUintAMD64
import BtcLean.Impl.ISA.RV64.Chain.CoreModel.Images
import BtcLean.Impl.ISA.X86.Chain.Constant
import BtcLean.Impl.ISA.X86.Chain.Hasher
import BtcLean.Impl.ISA.X86.Chain.Host
import BtcLean.Impl.ISA.X86.Chain.Literals

/-!
  # The code of Core's block validation on x86-64 in one memory

  The memory has all functions and constants of the binary that the proofs of this
  directory use. The caller adds further ranges, such as the arguments of a function.

  Checked claims:
  * `rights_user`: the model of RV64 has the same rights, so its objects serve both machines.
  * `headers_linked`, `uints_linked`, `blocks_linked`, `indexes_linked`, `hashers_linked`:
    the code is loaded.
  * `literals`, `duplicate_literals`, `constant`: so are the constants.
  * `host`: and the guard of the stack can be read.
  * `first_placed`: the further ranges have their bytes.
  * `first_blank`: a word behind all ranges is zero.
-/

namespace BtcLean.Impl.ISA.X86.Chain.CoreModel

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE Text.Mapped)
open BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain.CoreModel (Fits Placed access given_low high)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The rights of the program. The machine itself allows only addresses of 47 bits. -/
def rights : Permissions where
  readable x := x ≠ 0
  writable x := high ≤ x.toNat
  executable x := x.toNat < 2 ^ 24
  protectedCode x low := by
    have : (2 : Nat) ^ 24 ≤ high := by decide
    omega

/-- With this limit the rights are those of the model for RV64. -/
theorem rights_user : user rights = access := rfl

/-- The functions for headers. -/
def headers : List CoreHeaderAMD64 := [
  .getBlockSubsidy, .checkProofOfWork, .calculateNextWork, .calculateNextWorkBody, .getNextWork,
  .getMedianTimePast, .getAncestor, .buildSkip, .getBlockProof, .workCompare, .blockHash,
  .checkBlockHeader, .contextualCheckBlockHeader, .sortBlockTimesLoop, .sortBlockTimes]

/-- The functions for numbers of 256 bits. -/
def uints : List CoreUintAMD64 := [
  .uintClear, .uintCopy, .uintOfWord, .uintAssign, .uintAssignWord, .uintNot, .uintNeg, .uintShl,
  .uintShr, .uintAdd, .uintSub, .uintAddWord, .uintIncr, .uintMulWord, .uintDiv, .uintCompare,
  .uintEqual, .uintBits, .uintLow, .uintPlus, .uintToArith, .arithToUint, .setCompact,
  .getCompact]

/-- The functions for blocks. -/
def blocks : List CoreBlockAMD64 := [
  .getScriptOp, .sigOpCount, .legacySigOpCount, .computeMerkleRoot, .blockMerkleRoot,
  .blockWitnessMerkleRoot, .checkMerkleRoot, .compactSizeLength, .transactionLength, .isCoinBase,
  .checkTransaction, .checkBlock, .checkWitnessMalleation, .contextualCheckBlock,
  .stringOf, .stringAssign, .stringDispose, .stringCopy, .blockInvalid, .txInvalid, .setInsert,
  .setErase, .isFinalTx, .scriptCopy, .scriptInsert, .scriptCapacity]

/-- The functions for the block index. -/
def indexes : List CoreIndexAMD64 := [
  .headerBefore, .headerFind, .headerRehash, .headerInsert, .entryPlace, .entryInsert,
  .addToBlockIndex, .treeNext, .entryAncestor, .acceptBlockHeader]

/-- The hash functions. -/
def hashers : List CoreSha.Service := [.construct, .write, .finalize, .reset, .count, .output]

/-- All functions. -/
def codes : List CodeImage :=
  headers.map CoreHeaderAMD64.image ++ (uints.map CoreUintAMD64.image ++
    (blocks.map CoreBlockAMD64.image ++ (indexes.map CoreIndexAMD64.image ++
      hashers.map hasherImage)))

/-- The texts. -/
def texts : List (Word × Array (BitVec 8)) :=
  [(coreAMD64BlockTextsBase, coreAMD64BlockTexts), (coreAMD64BodyTextsBase, coreAMD64BodyTexts),
    (coreAMD64CommitmentFormatsBase, coreAMD64CommitmentFormats),
    (coreAMD64CommitmentTextsBase, coreAMD64CommitmentTexts),
    (coreAMD64ContextReasonsBase, coreAMD64ContextReasons),
    (coreAMD64ContextTextsBase, coreAMD64ContextTexts),
    (coreAMD64EmptyTextBase, coreAMD64EmptyText),
    (coreAMD64FinalityTextBase, coreAMD64FinalityText),
    (coreAMD64HeaderTextsBase, coreAMD64HeaderTexts),
    (coreAMD64HeightTextBase, coreAMD64HeightText),
    (coreAMD64IndexReasonsBase, coreAMD64IndexReasons),
    (coreAMD64IndexTextsBase, coreAMD64IndexTexts),
    (coreAMD64RootTextsBase, coreAMD64RootTexts),
    (coreAMD64TransactionFormatBase, coreAMD64TransactionFormat)]

/-- The constants that the program loads into vector registers. -/
def vectors : List (Word × Array (BitVec 8)) :=
  [(coreAMD64OneBase, coreAMD64One), (coreAMD64OnesBase, coreAMD64Ones),
    (coreAMD64RepeatedTextBase, coreAMD64RepeatedText),
    (coreAMD64TransactionTextsBase, coreAMD64TransactionTexts)]

/-- The ranges of the binary. -/
def binary : List (Word × Array (BitVec 8)) :=
  codes.map (fun i => (i.base, i.bytes)) ++ (texts ++ vectors)

/-- The memory with the binary and further ranges. All other bytes are zero. -/
def first (extra : List (Word × Array (BitVec 8))) : Memory :=
  Pinned.lookup (binary ++ extra) fun _ => 0

private theorem binary_fits : Pinned.Separate (Pinned.sizes binary) ∧
    ∀ a ∈ Pinned.sizes binary, 0 < a.1 ∧ a.1 + a.2 ≤ 2 ^ 24 := by
  decide +kernel

variable {extra : List (Word × Array (BitVec 8))} {t : Word × Array (BitVec 8)}

/-- No two ranges overlap. -/
private theorem separate (fit : Fits extra) :
    Pinned.Separate (Pinned.sizes (binary ++ extra)) := by
  rw [Pinned.sizes, List.map_append]
  refine List.pairwise_append.mpr ⟨binary_fits.1, fit.apart, fun a one b two => .inl ?_⟩
  obtain ⟨u, mem, rfl⟩ := List.mem_map.mp two
  exact Nat.le_trans (binary_fits.2 a one).2 (fit.behind u mem).1

private theorem vectors_fit : ∀ t ∈ vectors, t.1.toNat % 16 = 0 := by decide +kernel

private theorem mapped (fit : Fits extra) (mem : t ∈ binary) :
    Text.Mapped t.1 t.2 (first extra) := by
  have := (binary_fits.2 _ (List.mem_map_of_mem mem)).2
  exact Pinned.mapped (separate fit) (List.mem_append_left _ mem) (by dsimp only at this; omega)

private theorem loaded (fit : Fits extra) {i : CodeImage} (mem : i ∈ codes) :
    Loaded rights i (first extra) := by
  have own : (i.base, i.bytes) ∈ binary := List.mem_append_left _
    (List.mem_map_of_mem (f := fun i : CodeImage => (i.base, i.bytes)) mem)
  have fits := (binary_fits.2 _ (List.mem_map_of_mem own)).2
  dsimp only at fits
  refine ⟨mapped fit own, by omega, fun j lt => ?_⟩
  have at_ : (i.base + BitVec.ofNat 64 j).toNat = i.base.toNat + j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  change (i.base + BitVec.ofNat 64 j).toNat < 2 ^ 47 ∧ (i.base + BitVec.ofNat 64 j).toNat < 2 ^ 24
  omega

/-- The functions for headers are loaded. -/
theorem headers_linked (fit : Fits extra) : Linked rights CoreHeaderAMD64.image (first extra) :=
  fun k => loaded fit (List.mem_append_left _ (List.mem_map_of_mem (by cases k <;> simp [headers])))

/-- The functions for numbers of 256 bits are loaded. -/
theorem uints_linked (fit : Fits extra) : Linked rights CoreUintAMD64.image (first extra) :=
  fun k => loaded fit (List.mem_append_right _ (List.mem_append_left _
    (List.mem_map_of_mem (by cases k <;> simp [uints]))))

/-- The functions for blocks are loaded. -/
theorem blocks_linked (fit : Fits extra) : Linked rights CoreBlockAMD64.image (first extra) :=
  fun k => loaded fit (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
    (List.mem_map_of_mem (by cases k <;> simp [blocks])))))

/-- The functions for the block index are loaded. -/
theorem indexes_linked (fit : Fits extra) : Linked rights CoreIndexAMD64.image (first extra) :=
  fun k => loaded fit (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_left _ (List.mem_map_of_mem (by cases k <;> simp [indexes]))))))

/-- The hash functions are loaded. -/
theorem hashers_linked (fit : Fits extra) : Linked rights hasherImage (first extra) :=
  fun k => loaded fit (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_right _ (List.mem_map_of_mem (by cases k <;> simp [hashers]))))))

/-- The texts are loaded. -/
theorem literals (fit : Fits extra) (i : Nat) (at_ : texts[i]? = some t) :
    Literals rights t.1 t.2 (first extra) := by
  have own : t ∈ binary := List.mem_append_right _ (List.mem_append_left _
    (List.mem_of_getElem? at_))
  obtain ⟨some, low⟩ := binary_fits.2 _ (List.mem_map_of_mem own)
  exact ⟨given_low (Nat.mod_one _) some (Nat.le_trans low (by decide)), mapped fit own⟩

private theorem duplicate_same : coreAMD64DuplicateText.size = 10 ∧ coreAMD64RootTexts.size = 81 ∧
    ∀ i < 10, coreAMD64RootTexts[71 + i]! = coreAMD64DuplicateText[i]! := by
  decide +kernel

/-- The text for a known header is the end of a text for the merkle root. -/
theorem duplicate_literals (fit : Fits extra) :
    Literals rights coreAMD64DuplicateTextBase coreAMD64DuplicateText (first extra) := by
  have whole := literals fit (t := (coreAMD64RootTextsBase, coreAMD64RootTexts)) 12 rfl
  obtain ⟨size, room, same⟩ := duplicate_same
  refine ⟨given_low (Nat.mod_one _) (by decide) (by rw [size]; decide), fun i lt => ?_⟩
  rw [size] at lt
  have at_ : coreAMD64DuplicateTextBase + BitVec.ofNat 64 i =
      coreAMD64RootTextsBase + BitVec.ofNat 64 (71 + i) := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    rfl
  rw [at_, whole.mapped (71 + i) (by dsimp only; omega)]
  exact same i lt

/-- The constants for vector registers are loaded. -/
theorem constant (fit : Fits extra) (i : Nat) (at_ : vectors[i]? = some t) :
    Constant rights t.1 t.2 (first extra) := by
  have mem := List.mem_of_getElem? at_
  have own : t ∈ binary := List.mem_append_right _ (List.mem_append_right _ mem)
  obtain ⟨some, low⟩ := binary_fits.2 _ (List.mem_map_of_mem own)
  have given := given_low (vectors_fit t mem) some (Nat.le_trans low (by decide))
  exact ⟨given.shown, given.fixed, mapped fit own⟩

/-- The thread base. The guard of the stack is 40 bytes behind it. -/
abbrev thread : Word := 0xf00000#64

/-- The guard can be read, and the library respects the rights of the program. -/
theorem host {lib : Library}
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen (user rights) s.mem t.mem)
    (bytes : lib.Covers (byteLibrary rights)) : Host rights lib thread :=
  have guard := given_low (a := thread + 40#64) (n := 8) (al := 8) (by decide) (by decide)
    (by decide)
  ⟨guard.shown, guard.fixed, keep, bytes, fun some => some rfl⟩

/-- The further ranges have their bytes. -/
theorem first_placed (fit : Fits extra) : Placed extra (first extra) := fun t mem => by
  have := (fit.behind t mem).2
  exact Pinned.mapped (separate fit) (List.mem_append_right _ mem) (by omega)

/-- A word behind all ranges is zero. -/
theorem first_blank {a : Word} (far : 2 ^ 24 ≤ a.toNat) (low : a.toNat + 8 ≤ 2 ^ 64)
    (below : ∀ t ∈ extra, t.1.toNat + t.2.size ≤ a.toNat) : readLE (first extra) a 8 = 0#64 := by
  have none (i : Nat) (lt : i < 8) : first extra (a + BitVec.ofNat 64 i) = 0 := by
    have at_ : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    refine Pinned.lookup_other (List.any_eq_false.mpr fun t mem hit => ?_)
    have hit := of_decide_eq_true hit
    rcases List.mem_append.mp mem with mem | mem
    · have := (binary_fits.2 _ (List.mem_map_of_mem mem)).2
      dsimp only at this
      omega
    · have := below t mem
      omega
  simp only [readLE, none 0 (by decide), none 1 (by decide), none 2 (by decide),
    none 3 (by decide), none 4 (by decide), none 5 (by decide), none 6 (by decide),
    none 7 (by decide)]
  decide

end BtcLean.Impl.ISA.X86.Chain.CoreModel
