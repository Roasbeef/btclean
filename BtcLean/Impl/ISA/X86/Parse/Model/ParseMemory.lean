import BtcLean.Impl.ISA.BlockImages.CoreParseTextsAMD64
import BtcLean.Impl.ISA.X86.Chain.CoreModel.Images
import BtcLean.Impl.ISA.X86.Parse.ParseHost

/-!
  # The code of Core's block reader on x86-64 in one memory

  The memory has all functions, constants and texts of the binary that the proofs of this
  directory use. It also has the guard of the stack and the flag that allows witness data. The
  caller adds further ranges, such as the stream.

  Checked claims:
  * `parsers_linked`, `lengths_linked`, `parse_hashers_linked`: the code is loaded.
  * `parse_constant`: so are the constants.
  * `parse_word`, `parse_flag`: so are the guard and the flag.
  * `parse_texts`: so are the texts for failures.
  * `parse_mapped`: the further ranges have their bytes.
-/

namespace BtcLean.Impl.ISA.X86.Parse.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory Text.Mapped readLE)
open BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Given TextAt)
open BtcLean.Impl.ISA.RV64.Chain.CoreModel (Fits access given_low high)
open BtcLean.Impl.ISA.Symbolic
open Chain Chain.CoreModel Wide

/-- The readers. -/
def parsers : List CoreParseAMD64 := [
  .streamRead, .readCompact, .readScript, .readInputs, .readOutputs, .growBytes, .readTx,
  .readTxs, .readBlock, .readBlockThrow, .takeTx, .hasWitness, .computeTxid, .computeWtxid,
  .computeWtxidRest, .hashTx]

/-- All functions. -/
def parseCodes : List CodeImage :=
  parsers.map CoreParseAMD64.image ++
    (CoreTxHashAMD64.image .writeCompact :: hashers.map hasherImage)

/-- The constants. -/
def parseConstants : List (Word × Array (BitVec 8)) :=
  [(coreAMD64OutPointTailBase, coreAMD64OutPointTail),
    (coreAMD64OwnerCountsBase, coreAMD64OwnerCounts),
    (coreAMD64EndTextBase, coreAMD64EndText), (coreAMD64CompactTextsBase, coreAMD64CompactTexts),
    (coreAMD64TxTextsBase, coreAMD64TxTexts)]

/-- The address of the flag that allows witness data. -/
abbrev flagAt : Word := 0xe00010#64

/-- The guard, which is zero, and the flag. -/
def parseWords : List (Word × Word) := [(thread + 40#64, 0), (flagAt, 1)]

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

private theorem constants_fit : ∀ t ∈ parseConstants ++ parseWords.map fun x =>
    (x.1, Pinned.words [x.2]), t.1.toNat % 8 = 0 := by
  decide +kernel

private theorem mapped (fit : Fits extra) (mem : t ∈ parseBinary) :
    Text.Mapped t.1 t.2 (parseFirst extra) := by
  have := (binary_fits.2 _ (List.mem_map_of_mem mem)).2
  exact Pinned.mapped (parse_separate fit) (List.mem_append_left _ mem)
    (by dsimp only at this; omega)

private theorem loaded (fit : Fits extra) {i : CodeImage} (mem : i ∈ parseCodes) :
    Loaded rights i (parseFirst extra) := by
  have own : (i.base, i.bytes) ∈ parseBinary := List.mem_append_left _
    (List.mem_map_of_mem (f := fun i : CodeImage => (i.base, i.bytes)) mem)
  have fits := (binary_fits.2 _ (List.mem_map_of_mem own)).2
  dsimp only at fits
  refine ⟨mapped fit own, by omega, fun j lt => ?_⟩
  have at_ : (i.base + BitVec.ofNat 64 j).toNat = i.base.toNat + j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  change (i.base + BitVec.ofNat 64 j).toNat < 2 ^ 47 ∧ (i.base + BitVec.ofNat 64 j).toNat < 2 ^ 24
  omega

/-- The readers are loaded. -/
theorem parsers_linked (fit : Fits extra) :
    Linked rights CoreParseAMD64.image (parseFirst extra) := fun k =>
  loaded fit (List.mem_append_left _ (List.mem_map_of_mem (by cases k <;> simp [parsers])))

/-- The code that hashes a length is loaded. -/
theorem lengths_linked (fit : Fits extra) :
    Linked rights CoreTxHashAMD64.image (parseFirst extra) := fun k =>
  loaded fit (List.mem_append_right _ (by cases k; exact .head _))

/-- The hash functions are loaded. -/
theorem parse_hashers_linked (fit : Fits extra) :
    Linked rights hasherImage (parseFirst extra) := fun k =>
  loaded fit (List.mem_append_right _ (.tail _
    (List.mem_map_of_mem (by cases k <;> simp [hashers]))))

private theorem pinned (fit : Fits extra) (mem : t ∈ parseConstants ++ parseWords.map fun x =>
    (x.1, Pinned.words [x.2])) :
    Given access 8 (t.1, t.2.size) ∧ Text.Mapped t.1 t.2 (parseFirst extra) := by
  have own : t ∈ parseBinary := List.mem_append_right _ mem
  obtain ⟨some, low⟩ := binary_fits.2 _ (List.mem_map_of_mem own)
  exact ⟨given_low (constants_fit t mem) some (Nat.le_trans low (by decide)), mapped fit own⟩

/-- The constants are loaded. -/
theorem parse_constant (fit : Fits extra) (i : Nat) (at_ : parseConstants[i]? = some t) :
    Given access 8 (t.1, t.2.size) ∧ Text.Mapped t.1 t.2 (parseFirst extra) :=
  pinned fit (List.mem_append_left _ (List.mem_of_getElem? at_))

/-- A word at a fixed address has its value, and the program never writes it. -/
theorem parse_word (fit : Fits extra) {a v : Word} (mem : (a, v) ∈ parseWords) :
    Given access 8 (a, 8) ∧ readLE (parseFirst extra) a 8 = v := by
  have own := pinned (t := (a, Pinned.words [v])) fit
    (List.mem_append_right _ (List.mem_map_of_mem (f := fun x => (x.1, Pinned.words [x.2])) mem))
  refine ⟨own.1, ?_⟩
  exact (congrArg (readLE _ · 8) (BitVec.add_zero _)).symm.trans
    (Pinned.read_words (l := [v]) own.2 (i := 0) Nat.one_pos)

/-- The flag for witness data is set. -/
theorem parse_flag (fit : Fits extra) : readLE (parseFirst extra) flagAt 1 = 1#64 := by
  have own := pinned (t := (flagAt, Pinned.words [1])) fit
    (List.mem_append_right _ (List.mem_map_of_mem (f := fun x => (x.1, Pinned.words [x.2]))
      (.tail _ (.head _) : (flagAt, 1) ∈ parseWords)))
  have byte := own.2 0 (by decide)
  rw [BitVec.add_zero] at byte
  simp only [readLE, BitVec.add_zero, byte]
  decide

private theorem text_shape {code : Array (BitVec 8)} {o n : Nat}
    (all : (o + n < code.size ∧ code[o + n]! = 0#8) ∧ ∀ i < n, code[o + i]! ≠ 0#8) {a : Word}
    (h : Given access 8 (a, code.size) ∧ Text.Mapped a code (parseFirst extra))
    (low : a.toNat + code.size < 2 ^ 31)
    (some : 0 < a.toNat) : TextAt (user rights) (a + BitVec.ofNat 64 o) n (parseFirst extra) := by
  obtain ⟨⟨size, stop⟩, bytes⟩ := all
  have at_ : (a + BitVec.ofNat 64 o).toNat = a.toNat + o := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  refine ⟨given_low (Nat.mod_one _) (by omega) (by rw [at_]; unfold high; omega), fun zero => ?_,
    by omega, fun i lt => ?_, ?_⟩
  · rw [zero] at at_
    exact absurd at_ (by change 0 ≠ _; omega)
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add, h.2 (o + i) (by omega)]
    exact bytes i lt
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add, h.2 (o + n) size]
    exact stop

/-- The texts for failures are loaded. -/
theorem parse_texts (fit : Fits extra) :
    ∀ a ∈ failTexts, ∃ n ≤ 1024, TextAt (user rights) a n (parseFirst extra) := by
  have one := parse_constant fit (t := (coreAMD64EndTextBase, coreAMD64EndText)) 2 rfl
  have two := parse_constant fit (t := (coreAMD64CompactTextsBase, coreAMD64CompactTexts)) 3 rfl
  have three := parse_constant fit (t := (coreAMD64TxTextsBase, coreAMD64TxTexts)) 4 rfl
  simp only [failTexts, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true]
  exact ⟨⟨31, by decide, text_shape (o := 0) (by decide +kernel) one (by decide) (by decide)⟩,
    ⟨31, by decide, text_shape (o := 0) (by decide +kernel) two (by decide) (by decide)⟩,
    ⟨33, by decide, text_shape (o := 32) (by decide +kernel) two (by decide) (by decide)⟩,
    ⟨33, by decide, text_shape (o := 0) (by decide +kernel) three (by decide) (by decide)⟩,
    ⟨26, by decide, text_shape (o := 34) (by decide +kernel) three (by decide) (by decide)⟩⟩

/-- A further range has its bytes. -/
theorem parse_mapped (fit : Fits extra) (mem : t ∈ extra) :
    Text.Mapped t.1 t.2 (parseFirst extra) := by
  have := (fit.behind t mem).2
  exact Pinned.mapped (parse_separate fit) (List.mem_append_right _ mem) (by omega)

end BtcLean.Impl.ISA.X86.Parse.Model
