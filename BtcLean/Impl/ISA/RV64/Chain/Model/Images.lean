import BtcLean.Impl.ISA.BlockImages.BtcdHeaderRV64
import BtcLean.Impl.ISA.BlockImages.BtcdJumpsRV64
import BtcLean.Impl.ISA.BlockImages.BtcdSanityRV64
import BtcLean.Impl.ISA.BlockImages.BtcdSizesRV64
import BtcLean.Impl.ISA.BlockImages.BtcdWorkRV64
import BtcLean.Impl.ISA.RV64.Chain.Go.Globals
import BtcLean.Impl.ISA.RV64.Chain.Model.Start

/-!
  # The code of the block validation of btcd in one memory

  The memory has all functions and constants that the proofs of this
  directory use. It also has room for the inputs of a function at one lower
  address.

  Checked claims:
  * `images_fit`: these ranges do not overlap.
  * `jumps_linked`, `work_linked`, `header_linked`, `sizes_linked`,
    `sanity_linked`, `bigIntType_constant`, `wordType_constant` and `globals`: the
    memory has the code and the constants.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word State)
open BtcLean.Impl.ISA.BlockImages
open Go Wide

/-- The address of the inputs. -/
abbrev input : Word := 0x0f001000#64

/-- The functions of BtcdJumpsRV64. -/
def jumps : List BtcdJumpsRV64 := [
  .newObjectJump, .makeSliceJump, .memmoveJump, .convTJump, .convT32Jump, .convT64Jump,
  .convTSliceJump, .barrier1Jump, .barrier2Jump, .barrier4Jump, .barrierMoveJump, .sprintfJump,
  .sortJump, .timeAfterJump, .timeBeforeJump, .timeEqualJump, .timeAddJump, .natSetBytesJump,
  .natLshJump, .bigBytesJump, .bigRshJump, .bigAddJump, .bigDivJump, .bigMulJump, .bigCmpJump,
  .memequalJump, .randJump, .mapFindJump, .mapInsertJump]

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

/-- The functions of BtcdSanityRV64. -/
def sanity : List BtcdSanityRV64 := [.txSanity, .blockSanity]

/-- All functions. -/
def codes : List CodeImage :=
  jumps.map BtcdJumpsRV64.image ++ (work.map BtcdWorkRV64.image ++
    (header.map BtcdHeaderRV64.image ++ (sizes.map BtcdSizesRV64.image ++
      sanity.map BtcdSanityRV64.image)))

/-- The variable `zeroHash`. -/
def zeroHash : Word × Array (BitVec 8) := (0xa9bf00#64, (List.replicate 32 0#8).toArray)

/-- All ranges of the memory. -/
def parts (bytes : Array (BitVec 8)) : List (Word × Array (BitVec 8)) :=
  codes.map (fun i => (i.base, i.bytes)) ++
    [(btcdRV64BigIntTypeBase, btcdRV64BigIntType), (btcdRV64WordTypeBase, btcdRV64WordType),
      guard, (btcdRV64RuleErrorTypeBase, btcdRV64RuleErrorType),
      (btcdRV64LimitsBase, btcdRV64Limits), (btcdRV64ScriptLimitsBase, btcdRV64ScriptLimits),
      zeroHash, (input, bytes)]

variable {serve : Word → State → State} {bytes : Array (BitVec 8)}

private theorem sizes_eq : Pinned.sizes (parts bytes) =
    Pinned.sizes ((parts #[]).dropLast) ++ [(input.toNat, bytes.size)] := by
  simp [parts, Pinned.sizes, List.dropLast_append_of_ne_nil, List.dropLast]

private theorem most_fit : Fit (Pinned.sizes ((parts #[]).dropLast)) ∧
    ∀ a ∈ Pinned.sizes ((parts #[]).dropLast), a.1 + a.2 ≤ input.toNat := by
  decide +kernel

/-- No two ranges overlap. -/
theorem images_fit (small : bytes.size ≤ 0x100000) : Fit (Pinned.sizes (parts bytes)) := by
  obtain ⟨⟨apart, below⟩, lower⟩ := most_fit
  rw [sizes_eq]
  refine ⟨List.pairwise_append.mpr ⟨apart, List.pairwise_singleton _ _, fun a mem b one => ?_⟩,
    fun a mem => ?_⟩
  · obtain rfl := List.mem_singleton.mp one
    exact .inl (lower a mem)
  · rcases List.mem_append.mp mem with mem | one
    · exact below a mem
    · obtain rfl := List.mem_singleton.mp one
      change 0x0f001000 + _ ≤ _
      omega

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
    (List.mem_append_right _ (List.mem_append_left _
      (List.mem_map_of_mem (by cases k <;> simp [sizes]))))))

/-- The functions of BtcdSanityRV64 are loaded. -/
theorem sanity_linked (small : bytes.size ≤ 0x100000) :
    Linked access BtcdSanityRV64.image (first (parts bytes)) := fun k =>
  loaded small (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_right _ (List.mem_append_right _
      (List.mem_map_of_mem (by cases k <;> simp [sanity]))))))

/-- The type of `big.Int` is loaded. -/
theorem bigIntType_constant (small : bytes.size ≤ 0x100000) :
    Constant (given (parts bytes)) btcdRV64BigIntTypeBase btcdRV64BigIntType :=
  start_constant (images_fit small) (List.mem_append_right _ (.head _))

/-- The type of `big.Word` is loaded. -/
theorem wordType_constant (small : bytes.size ≤ 0x100000) :
    Constant (given (parts bytes)) btcdRV64WordTypeBase btcdRV64WordType :=
  start_constant (images_fit small) (List.mem_append_right _ (.tail _ (.head _)))

/-- The bound of the stack is in memory. -/
theorem guard_mem : guard ∈ parts bytes :=
  List.mem_append_right _ (.tail _ (.tail _ (.head _)))

/-- The constants of the block checks are in memory. -/
theorem globals (small : bytes.size ≤ 0x100000) :
    Globals (program serve) (given (parts bytes)) where
  ruleError := start_constant (t := (btcdRV64RuleErrorTypeBase, btcdRV64RuleErrorType))
    (images_fit small) (List.mem_append_right _ (by simp))
  limits := start_constant (t := (btcdRV64LimitsBase, btcdRV64Limits))
    (images_fit small) (List.mem_append_right _ (by simp))
  limitsShown := ⟨by decide, by decide, fun _ _ => trivial⟩
  scripts := start_constant (t := (btcdRV64ScriptLimitsBase, btcdRV64ScriptLimits))
    (images_fit small) (List.mem_append_right _ (by simp))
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
  start_constant (t := (input, bytes)) (images_fit small) (List.mem_append_right _ (by simp))

end BtcLean.Impl.ISA.RV64.Chain.Model
