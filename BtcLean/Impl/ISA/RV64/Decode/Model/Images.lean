import BtcLean.Impl.ISA.RV64.Chain.Model.Images
import BtcLean.Impl.ISA.RV64.Decode.BlockLibrary
import BtcLean.Impl.ISA.RV64.Decode.Model.Library

/-!
  # The block reader of btcd in one memory

  The memory has all functions and constants that the proofs about the block reader need. The
  variables have the values that the start of the program gives them, and the channels have no
  objects.

  Checked claims:

  * `images_fit`: these ranges do not overlap.
  * `jumps_linked` and `decode_linked`: the functions are loaded.
  * `library`: the program meets the assumptions about the libraries, constants and variables.
-/

namespace BtcLean.Impl.ISA.RV64.Decode.Model

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.BlockImages BtcLean.Impl.ISA.Symbolic
open Go Wide Chain.Model

/-- The functions of the block reader. -/
def decode : List BtcdDecodeRV64 := [
  .blockDecode, .blockDecodeReturn, .blockDecodeRelease, .txDecode, .readHeader, .readOutPoint,
  .readScript, .readTxIn, .readTxOut, .readVarInt, .canPreallocate, .arenaAlloc, .arenaGrow,
  .arenaRewind, .arenaRelease, .putChunk, .readAtLeast, .bufferRead, .interfaceEqual,
  .readAtLeastJump, .readAtLeastJump1, .poolGetJump, .poolPutJump, .tryReceiveJump, .trySendJump,
  .convTStringJump, .sprintfJump0, .barrierZeroJump]

/-- All functions. -/
def codes : List CodeImage := jumps.map BtcdJumpsRV64.image ++ decode.map BtcdDecodeRV64.image

/-- A range of zeros. -/
def blank (a : Word) (n : Nat) : Word × Array (BitVec 8) := (a, (List.replicate n 0#8).toArray)

/-- The constants. -/
def constants : List (Word × Array (BitVec 8)) := [
  (btcdRV64BufferReaderTableBase, btcdRV64BufferReaderTable),
  (btcdRV64ErrorStringTableBase, btcdRV64ErrorStringTable),
  (btcdRV64ErrorStringTypeBase, btcdRV64ErrorStringType),
  (btcdRV64MessageErrorTypeBase, btcdRV64MessageErrorType),
  (btcdRV64TxInTypeBase, btcdRV64TxInType), (btcdRV64TxOutTypeBase, btcdRV64TxOutType),
  (btcdRV64MsgTxTypeBase, btcdRV64MsgTxType),
  (btcdRV64TxInPointerTypeBase, btcdRV64TxInPointerType),
  (btcdRV64TxOutPointerTypeBase, btcdRV64TxOutPointerType),
  (btcdRV64MsgTxPointerTypeBase, btcdRV64MsgTxPointerType),
  (btcdRV64BytesTypeBase, btcdRV64BytesType),
  (btcdRV64BytesPointerTypeBase, btcdRV64BytesPointerType),
  (btcdRV64FlagTypeBase, btcdRV64FlagType), (btcdRV64ByteTypeBase, btcdRV64ByteType),
  (btcdRV64ReleaseClosureTypeBase, btcdRV64ReleaseClosureType),
  (btcdRV64DecodeLimitsBase, btcdRV64DecodeLimits),
  (btcdRV64VarIntLimitBase, btcdRV64VarIntLimit), (btcdRV64SmallWordsBase, btcdRV64SmallWords)]

/-- The errors `ErrShortBuffer`, `EOF` and `ErrUnexpectedEOF`. -/
def errorVars : Word × Array (BitVec 8) :=
  (0xa6e960#64, Pinned.words [errorStringTable, 0, errorStringTable, 0, errorStringTable, 0])

/-- The variables. The errors have no text here. -/
def globals : List (Word × Array (BitVec 8)) := [
  zone, guard, errorVars, (0xa6ec30#64, Pinned.words [errorStringTable, 0]),
  (0xa6ec40#64, Pinned.words [0x5c03a4#64, 77#64]),
  (0xa877c0#64, Pinned.words [messageErrorTable, 0]),
  (0xa22de0#64, Pinned.words ((List.range 4).map fun i => BitVec.ofNat 64 (chunkSize i))),
  (0xa88420#64, Pinned.words ((List.range 4).map poolAt)), blank (poolAt 0) 256,
  blank bufferChannel 8, blank 0x5b6276#64 34, blank 0x5b8821#64 36, blank 0x5a4c8b#64 19]

/-- All ranges of the memory. The input lies behind them. -/
def parts (bytes : Array (BitVec 8)) : List (Word × Array (BitVec 8)) :=
  codes.map (fun i => (i.base, i.bytes)) ++ (constants ++ (globals ++ [(input, bytes)]))

variable {bytes : Array (BitVec 8)}

private theorem most_fit :
    Fit (Pinned.sizes (codes.map (fun i => (i.base, i.bytes)) ++ (constants ++ globals))) ∧
      ∀ a ∈ Pinned.sizes (codes.map (fun i => (i.base, i.bytes)) ++ (constants ++ globals)),
        a.1 + a.2 ≤ input.toNat := by
  decide +kernel

private theorem sizes_eq : Pinned.sizes (parts bytes) =
    Pinned.sizes (codes.map (fun i => (i.base, i.bytes)) ++ (constants ++ globals)) ++
      [(input.toNat, bytes.size)] := by
  simp only [parts, Pinned.sizes, List.map_append, List.append_assoc, List.map_cons, List.map_nil]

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

/-- No range has the bytes behind the input. -/
theorem behind_free {x : Word} (low : 0x0f001000 + bytes.size ≤ x.toNat) :
    ¬(given (parts bytes)).I x := fun own => by
  obtain ⟨t, mem, at_⟩ := List.any_eq_true.mp own
  have at_ := of_decide_eq_true at_
  have mem : (t.1.toNat, t.2.size) ∈ Pinned.sizes (parts bytes) := List.mem_map_of_mem mem
  rw [sizes_eq] at mem
  rcases List.mem_append.mp mem with mem | one
  · have := most_fit.2 _ mem
    change _ ≤ 0x0f001000 at this
    dsimp only at this
    omega
  · obtain ⟨first, second⟩ := Prod.mk.inj (List.mem_singleton.mp one)
    change _ = 0x0f001000 at first
    omega

private theorem text_fit : ∀ i ∈ codes,
    i.base.toNat % 2 = 0 ∧ i.base.toNat + i.bytes.size ≤ 0xa00000 := by
  decide +kernel

private theorem loaded (small : bytes.size ≤ 0x100000) {i : CodeImage} (mem : i ∈ codes) :
    Loaded access i (first (parts bytes)) :=
  start_loaded (images_fit small)
    (List.mem_append_left _ (List.mem_map_of_mem (f := fun i : CodeImage => (i.base, i.bytes)) mem))
    (text_fit i mem)

/-- The jumps to the library are loaded. -/
theorem jumps_linked (small : bytes.size ≤ 0x100000) :
    Linked access BtcdJumpsRV64.image (first (parts bytes)) := fun k =>
  loaded small (List.mem_append_left _ (List.mem_map_of_mem (by cases k <;> simp [jumps])))

/-- The functions of the block reader are loaded. -/
theorem decode_linked (small : bytes.size ≤ 0x100000) :
    Linked access BtcdDecodeRV64.image (first (parts bytes)) := fun k =>
  loaded small (List.mem_append_right _ (List.mem_map_of_mem (by cases k <;> simp [decode])))

private theorem item {t : Word × Array (BitVec 8)} {i : Nat}
    (at_ : (constants ++ (globals ++ [(input, bytes)]))[i]? = some t) : t ∈ parts bytes :=
  List.mem_append_right _ (List.mem_of_getElem? at_)

private theorem constant (small : bytes.size ≤ 0x100000) {t : Word × Array (BitVec 8)}
    (mem : t ∈ parts bytes) : Constant (given (parts bytes)) t.1 t.2 :=
  start_constant (images_fit small) mem

/-- The bound of the stack is in memory. -/
theorem guard_mem : guard ∈ parts bytes := item (i := 19) rfl

/-- So is the input. -/
theorem input_constant (small : bytes.size ≤ 0x100000) :
    Constant (given (parts bytes)) input bytes := constant small (item (i := 31) rfl)

/-- The constants are loaded. -/
theorem tables_loaded (small : bytes.size ≤ 0x100000) :
    DecodeTables reading (given (parts bytes)) where
  reader := ⟨constant small (item (i := 0) rfl), by decide, by decide, fun _ _ => trivial⟩
  errors := ⟨constant small (item (i := 1) rfl), by decide, by decide, fun _ _ => trivial⟩
  errorType := ⟨constant small (item (i := 2) rfl), by decide, by decide, fun _ _ => trivial⟩
  messageError := constant small (item (i := 3) rfl)
  input := constant small (item (i := 4) rfl)
  output := constant small (item (i := 5) rfl)
  transaction := constant small (item (i := 6) rfl)
  inputPointer := constant small (item (i := 7) rfl)
  outputPointer := constant small (item (i := 8) rfl)
  transactionPointer := constant small (item (i := 9) rfl)
  bytes := constant small (item (i := 10) rfl)
  bytesPointer := constant small (item (i := 11) rfl)
  flag := constant small (item (i := 12) rfl)
  byte := constant small (item (i := 13) rfl)
  closure := constant small (item (i := 14) rfl)
  limits := ⟨constant small (item (i := 15) rfl), by decide, by decide +kernel, fun _ _ => trivial⟩
  limit := ⟨constant small (item (i := 16) rfl), by decide, by decide, fun _ _ => trivial⟩
  small := ⟨constant small (item (i := 17) rfl), by decide, by decide +kernel, fun _ _ => trivial⟩

private theorem blank_own (small : bytes.size ≤ 0x100000) {a : Word} {n : Nat}
    (mem : blank a n ∈ parts bytes) : Within (given (parts bytes)).I (a, n) := by
  have own := (constant small mem).own
  rwa [blank, List.size_toArray, List.length_replicate] at own

/-- The names of the fields are loaded. -/
theorem names_loaded (small : bytes.size ≤ 0x100000) :
    FieldNames reading (given (parts bytes)) where
  input := blank_own small (a := 0x5b6276#64) (n := 34) (item (i := 28) rfl)
  input_shown := ⟨by decide, by decide, fun _ _ => trivial⟩
  output := blank_own small (a := 0x5b8821#64) (n := 36) (item (i := 29) rfl)
  output_shown := ⟨by decide, by decide, fun _ _ => trivial⟩
  item := blank_own small (a := 0x5a4c8b#64) (n := 19) (item (i := 30) rfl)
  item_shown := ⟨by decide, by decide, fun _ _ => trivial⟩

private theorem word (small : bytes.size ≤ 0x100000) {a : Word} {l : List Word}
    (mem : (a, Pinned.words l) ∈ parts bytes) {i : Nat} (lt : i < l.length) :
    readLE (first (parts bytes)) (a + BitVec.ofNat 64 (8 * i)) 8 = l[i] :=
  Pinned.read_words (constant small mem).mapped (i := i) lt

/-- The variables have their first values. -/
theorem globals_loaded (small : bytes.size ≤ 0x100000) :
    ReadGlobals reading (given (parts bytes)) where
  errors_shown := ⟨by decide, by decide, fun _ _ => trivial⟩
  errors_own := (constant (t := errorVars) small (item (i := 20) rfl)).own
  eof := word small (a := 0xa6e960#64) (item (i := 20) rfl) (i := 2) (by decide)
  unexpected := word small (a := 0xa6e960#64) (item (i := 20) rfl) (i := 4) (by decide)
  format_shown := ⟨by decide, by decide, fun _ _ => trivial⟩
  format_own := (constant (t := (0xa6ec40#64, Pinned.words [0x5c03a4#64, 77#64])) small
    (item (i := 22) rfl)).own
  format := word small (a := 0xa6ec40#64) (item (i := 22) rfl) (i := 0) (by decide)
  format_len := word small (a := 0xa6ec40#64) (item (i := 22) rfl) (i := 1) (by decide)
  full_shown := ⟨by decide, by decide, fun _ _ => trivial⟩
  full_own := (constant (t := (0xa6ec30#64, Pinned.words [errorStringTable, 0])) small
    (item (i := 21) rfl)).own
  full := word small (a := 0xa6ec30#64) (item (i := 21) rfl) (i := 0) (by decide)
  zone_shown := ⟨by decide, by decide, fun _ _ => trivial⟩
  zone_own := (constant (t := zone) small (item (i := 18) rfl)).own
  zone := word small (a := 0xa6d018#64) (item (i := 18) rfl) (i := 0) (by decide)
  superfluous_shown := ⟨by decide, by decide, fun _ _ => trivial⟩
  superfluous_own := (constant (t := (0xa877c0#64, Pinned.words [messageErrorTable, 0])) small
    (item (i := 23) rfl)).own
  superfluous := word small (a := 0xa877c0#64) (item (i := 23) rfl) (i := 0) (by decide)

/-- So do the tables of the pools. -/
theorem pools_loaded (small : bytes.size ≤ 0x100000) :
    PoolGlobals reading (given (parts bytes)) poolAt where
  sizes_shown := ⟨by decide, by decide, fun _ _ => trivial⟩
  sizes_own := (constant (t := (0xa22de0#64,
    Pinned.words ((List.range 4).map fun i => BitVec.ofNat 64 (chunkSize i)))) small
    (item (i := 24) rfl)).own
  sizes i lt := by
    refine (word small (a := 0xa22de0#64) (item (i := 24) rfl) (i := i)
      (by simpa using lt)).trans ?_
    simp
  pools_shown := ⟨by decide, by decide, fun _ _ => trivial⟩
  pools_own := (constant (t := (0xa88420#64, Pinned.words ((List.range 4).map poolAt))) small
    (item (i := 25) rfl)).own
  pools i lt := by
    refine (word small (a := 0xa88420#64) (item (i := 25) rfl) (i := i)
      (by simpa using lt)).trans ?_
    simp
  channel_shown i lt := by
    interval_cases i <;> exact ⟨by decide, by decide, fun _ _ => trivial⟩
  channel_own i lt x hit := by
    refine blank_own small (a := poolAt 0) (n := 256) (item (i := 26) rfl) x ?_
    have hit : (x - poolAt i).toNat < 8 := hit
    change (x - 0x0e001000#64).toNat < 256
    unfold poolAt at hit
    interval_cases i <;> bv_omega

/-- The program meets the assumptions about the libraries, constants and variables. -/
theorem library (small : bytes.size ≤ 0x100000) :
    BlockLibrary reading (given (parts bytes)) poolAt where
  rt := reading_runtime
  msg := reading_messages
  lib := reading_decode
  gl := globals_loaded small
  tables := tables_loaded small
  names := names_loaded small
  pools := reading_pools
  pg := pools_loaded small
  channel_shown := ⟨by decide, by decide, fun _ _ => trivial⟩
  channel_own := blank_own small (a := bufferChannel) (n := 8) (item (i := 27) rfl)

end BtcLean.Impl.ISA.RV64.Decode.Model
