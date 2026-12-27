import BtcLean.Impl.ISA.BlockImages.CoreParseTextsRV64
import BtcLean.Impl.ISA.RV64.Chain.CoreModel.Images
import BtcLean.Impl.ISA.RV64.Parse.ParseHost

/-!
  # The code of Core's block reader in one memory

  The memory has all functions, constants and texts of the binary that the proofs of this
  directory use. It also has the guard of the stack and the pointers that the loader sets. The
  caller adds further ranges, such as the stream.

  Checked claims:
  * `parsers_linked`, `lengths_linked`, `parse_hashers_linked`: the code is loaded.
  * `parse_constant`: so are the constants.
  * `parse_word`, `parse_flag`: so are the guard, the pointers and the flag.
  * `parse_texts`: so are the texts for failures.
  * `parse_mapped`: the further ranges have their bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Parse.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory Text.Mapped readLE)
open BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Symbolic
open Chain Chain.CoreModel Wide

/-- The readers. -/
def parsers : List CoreParseRV64 := [
  .streamRead, .readCompact, .readScript, .readInputs, .readOutputs, .growBytes, .readTx,
  .readTxs, .readBlock, .takeTx, .hasWitness, .computeTxid, .computeWtxid, .hashTx]

/-- All functions. -/
def parseCodes : List CodeImage :=
  parsers.map CoreParseRV64.image ++
    (CoreTxHashRV64.image .writeCompact :: hashers.map hasherImage)

/-- The constants. -/
def parseConstants : List (Word × Array (BitVec 8)) :=
  [(coreRV64PerInputBase, coreRV64PerInput), (coreRV64PerOutputBase, coreRV64PerOutput),
    (coreRV64PerItemBase, coreRV64PerItem), (coreRV64MostInputsBase, coreRV64MostInputs),
    (coreRV64MostOutputsBase, coreRV64MostOutputs), (coreRV64MostItemsBase, coreRV64MostItems),
    (coreRV64EndTextBase, coreRV64EndText), (coreRV64CompactTextsBase, coreRV64CompactTexts),
    (coreRV64TxTextsBase, coreRV64TxTexts)]

/-- The address of the flag that allows witness data. -/
abbrev flagAt : Word := 0xe00010#64

/-- The pointers, the guard and the flag. The guard is zero. -/
def parseWords : List (Word × Word) :=
  [(guardSlot, guard), (guard, 0), (failTypeSlot, 13603952), (failEndSlot, 8853708), (flagAt, 1)]

/-- The ranges of the binary. -/
def parseBinary : List (Word × Array (BitVec 8)) :=
  parseCodes.map (fun i => (i.base, i.bytes)) ++
    (parseConstants ++ parseWords.map fun x => (x.1, Pinned.words [x.2]))

/-- The memory with the binary and further ranges. All other bytes are zero. -/
def parseFirst (extra : List (Word × Array (BitVec 8))) : Memory :=
  Pinned.lookup (parseBinary ++ extra) fun _ => 0

private theorem binary_fits : Pinned.Separate (Pinned.sizes parseBinary) ∧
    ∀ a ∈ Pinned.sizes parseBinary, 0 < a.1 ∧ a.1 + a.2 ≤ 2 ^ 24 := by
  decide +kernel

variable {extra : List (Word × Array (BitVec 8))} {t : Word × Array (BitVec 8)}

/-- No two ranges overlap. -/
theorem parse_separate (fit : Fits extra) :
    Pinned.Separate (Pinned.sizes (parseBinary ++ extra)) := by
  rw [Pinned.sizes, List.map_append]
  refine List.pairwise_append.mpr ⟨binary_fits.1, fit.apart, fun a one b two => .inl ?_⟩
  obtain ⟨u, mem, rfl⟩ := List.mem_map.mp two
  exact Nat.le_trans (binary_fits.2 a one).2 (fit.behind u mem).1

private theorem text_fits : ∀ i ∈ parseCodes, i.base.toNat % 2 = 0 := by decide +kernel

private theorem constants_fit : ∀ t ∈ parseConstants ++ parseWords.map fun x =>
    (x.1, Pinned.words [x.2]), t.1.toNat % 8 = 0 := by
  decide +kernel

private theorem mapped (fit : Fits extra) (mem : t ∈ parseBinary) :
    Text.Mapped t.1 t.2 (parseFirst extra) := by
  have := (binary_fits.2 _ (List.mem_map_of_mem mem)).2
  exact Pinned.mapped (parse_separate fit) (List.mem_append_left _ mem)
    (by dsimp only at this; omega)

private theorem loaded (fit : Fits extra) {i : CodeImage} (mem : i ∈ parseCodes) :
    Loaded access i (parseFirst extra) := by
  have own : (i.base, i.bytes) ∈ parseBinary := List.mem_append_left _
    (List.mem_map_of_mem (f := fun i : CodeImage => (i.base, i.bytes)) mem)
  have fits := (binary_fits.2 _ (List.mem_map_of_mem own)).2
  dsimp only at fits
  refine ⟨mapped fit own, text_fits i mem, by omega, fun j lt => ?_⟩
  change (i.base + BitVec.ofNat 64 j).toNat < 2 ^ 47 ∧ (i.base + BitVec.ofNat 64 j).toNat < 2 ^ 24
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The readers are loaded. -/
theorem parsers_linked (fit : Fits extra) :
    Linked access CoreParseRV64.image (parseFirst extra) := fun k =>
  loaded fit (List.mem_append_left _ (List.mem_map_of_mem (by cases k <;> simp [parsers])))

/-- The code that hashes a length is loaded. -/
theorem lengths_linked (fit : Fits extra) :
    Linked access CoreTxHashRV64.image (parseFirst extra) := fun k =>
  loaded fit (List.mem_append_right _ (by cases k; exact .head _))

/-- The hash functions are loaded. -/
theorem parse_hashers_linked (fit : Fits extra) :
    Linked access hasherImage (parseFirst extra) := fun k =>
  loaded fit (List.mem_append_right _ (.tail _
    (List.mem_map_of_mem (by cases k <;> simp [hashers]))))

private theorem pinned (fit : Fits extra) (mem : t ∈ parseConstants ++ parseWords.map fun x =>
    (x.1, Pinned.words [x.2])) : Constant access t.1 t.2 (parseFirst extra) := by
  have own : t ∈ parseBinary := List.mem_append_right _ mem
  obtain ⟨some, low⟩ := binary_fits.2 _ (List.mem_map_of_mem own)
  exact ⟨given_low (constants_fit t mem) some (Nat.le_trans low (by decide)), mapped fit own⟩

/-- The constants are loaded. -/
theorem parse_constant (fit : Fits extra) (i : Nat) (at_ : parseConstants[i]? = some t) :
    Constant access t.1 t.2 (parseFirst extra) :=
  pinned fit (List.mem_append_left _ (List.mem_of_getElem? at_))

/-- A word at a fixed address has its value, and the program never writes it. -/
theorem parse_word (fit : Fits extra) {a v : Word} (mem : (a, v) ∈ parseWords) :
    Given access 8 (a, 8) ∧ readLE (parseFirst extra) a 8 = v := by
  have own := pinned (t := (a, Pinned.words [v])) fit
    (List.mem_append_right _ (List.mem_map_of_mem (f := fun x => (x.1, Pinned.words [x.2])) mem))
  refine ⟨own.given, ?_⟩
  exact (congrArg (readLE _ · 8) (BitVec.add_zero _)).symm.trans
    (Pinned.read_words (l := [v]) own.bytes (i := 0) Nat.one_pos)

/-- The flag for witness data is set. -/
theorem parse_flag (fit : Fits extra) : readLE (parseFirst extra) flagAt 1 = 1#64 := by
  have own := pinned (t := (flagAt, Pinned.words [1])) fit
    (List.mem_append_right _ (List.mem_map_of_mem (f := fun x => (x.1, Pinned.words [x.2]))
      (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))) : (flagAt, 1) ∈ parseWords)))
  have byte := own.bytes 0 (by decide)
  rw [BitVec.add_zero] at byte
  simp only [readLE, BitVec.add_zero, byte]
  decide

private theorem text_shape {code : Array (BitVec 8)} {o n : Nat}
    (all : (o + n < code.size ∧ code[o + n]! = 0#8) ∧ ∀ i < n, code[o + i]! ≠ 0#8) {a : Word}
    (h : Constant access a code (parseFirst extra)) (low : a.toNat + code.size < 2 ^ 31)
    (some : 0 < a.toNat) : TextAt access (a + BitVec.ofNat 64 o) n (parseFirst extra) := by
  obtain ⟨⟨size, stop⟩, bytes⟩ := all
  have at_ : (a + BitVec.ofNat 64 o).toNat = a.toNat + o := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  refine ⟨given_low (Nat.mod_one _) (by omega) (by rw [at_]; unfold high; omega), fun zero => ?_,
    by omega, fun i lt => ?_, ?_⟩
  · rw [zero] at at_
    exact absurd at_ (by change 0 ≠ _; omega)
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add, h.bytes (o + i) (by omega)]
    exact bytes i lt
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add, h.bytes (o + n) size]
    exact stop

/-- The texts for failures are loaded. -/
theorem parse_texts (fit : Fits extra) :
    ∀ a ∈ failTexts, ∃ n ≤ 1024, TextAt access a n (parseFirst extra) := by
  have one := parse_constant fit (t := (coreRV64EndTextBase, coreRV64EndText)) 6 rfl
  have two := parse_constant fit (t := (coreRV64CompactTextsBase, coreRV64CompactTexts)) 7 rfl
  have three := parse_constant fit (t := (coreRV64TxTextsBase, coreRV64TxTexts)) 8 rfl
  simp only [failTexts, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true]
  exact ⟨⟨31, by decide, text_shape (o := 0) (by decide +kernel) one (by decide) (by decide)⟩,
    ⟨31, by decide, text_shape (o := 0) (by decide +kernel) two (by decide) (by decide)⟩,
    ⟨33, by decide, text_shape (o := 32) (by decide +kernel) two (by decide) (by decide)⟩,
    ⟨33, by decide, text_shape (o := 0) (by decide +kernel) three (by decide) (by decide)⟩,
    ⟨26, by decide, text_shape (o := 40) (by decide +kernel) three (by decide) (by decide)⟩⟩

/-- A further range has its bytes. -/
theorem parse_mapped (fit : Fits extra) (mem : t ∈ extra) :
    Text.Mapped t.1 t.2 (parseFirst extra) := by
  have := (fit.behind t mem).2
  exact Pinned.mapped (parse_separate fit) (List.mem_append_right _ mem) (by omega)

end BtcLean.Impl.ISA.RV64.Parse.Model
