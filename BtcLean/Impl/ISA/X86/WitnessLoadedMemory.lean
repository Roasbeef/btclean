import BtcLean.Impl.ISA.Core.LegacyLoadedObject
import BtcLean.Impl.ISA.X86.ScriptHashLoadedHelpers
import BtcLean.Impl.ISA.X86.WitnessCode

/-!
  # One concrete memory with a witness on x86-64

  The loader of the P2SH proofs has a checker without prepared hashes and a
  witness of which only the emptiness is known. This module puts a second
  checker, the prepared hashes and all witness items at free addresses. It
  also adds the functions for witness programs.

  Checked claims:
  * The loader and its helper parts leave these addresses free.
  * Each of these parts is there, for every transaction and every witness
    within the size limits.
  * The transaction stays as it is.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash.Loaded

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core.Legacy (Installed array buffers dataAt entry field32 reserve
  reserve_spec transaction)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment separate)
open BtcLean.Impl.ISA.Spend.TxFixture (pool)
open BtcLean.Impl.ISA.Tokenizer (Keeps word)
open BtcLean.Script.Sighash (inputCommitments)
open BtcLean.Serialize (encodeElems)
open Verify.SequencePool (permissions parts)
open Verify.SequencePool.KeyHash (flagMemory)

set_option maxRecDepth 65536

variable {m : Memory} {empty : Bool} {sig pk : List UInt8} {body : TxBody} {i j : Nat}
  {coin : Coin} {items : List (List UInt8)} {x : Word}

/-- The checker with prepared hashes. -/
def checkerAt : Word := 0x3600000

/-- The vector of the witness items. -/
def vectorAt : Word := 0x3600100

/-- The object with the prepared hashes. -/
def cacheAt : Word := 0x3600200

/-- The headers of the witness items. -/
def rowsAt : Word := 0x3610000

/-- The bytes of the witness items. -/
def itemsAt : Word := 0x3700000

/-- The witness has at most 2048 items, one MiB and 32736 bytes in one
item. -/
structure WitnessLimits (items : List (List UInt8)) : Prop where
  /-- The number of items. -/
  count : items.length ≤ 2048
  /-- The size of all items. -/
  total : items.flatten.length ≤ 2 ^ 20
  /-- The size of one item. -/
  each : ∀ item ∈ items, item.length ≤ 32736

/-- The header of item `i` at its three offsets. -/
def rowByte (items : List (List UInt8)) (i : Nat) (item : List UInt8) (k : Nat) : BitVec 8 :=
  if k < 8 then (dataAt itemsAt items i >>> (8 * k)).truncate 8
  else if k < 16 then ((dataAt itemsAt items i + word item.length) >>> (8 * (k - 8))).truncate 8
  else ((dataAt itemsAt items i + word (reserve item.length)) >>> (8 * (k - 16))).truncate 8

/-- The five functions in the order of their addresses. -/
def codeParts : List Segment :=
  [.image Witness.Code.release.base Witness.Code.release.image,
    .image Witness.Code.insert.base Witness.Code.insert.image,
    .image Witness.Code.script.base Witness.Code.script.image,
    .image Witness.Code.program.base Witness.Code.program.image,
    .image Witness.Code.resize.base Witness.Code.resize.image]

/-- The bytes of a list. -/
def bytesAt (a : Word) (bytes : List UInt8) : Segment :=
  .image a (bytes.map UInt8.toBitVec).toArray

/-- The checker, the witness and the prepared hashes. -/
def dataParts (body : TxBody) (i : Nat) (coin : Coin) (items : List (List UInt8)) :
    List Segment :=
  [.field checkerAt coreAMD64TransactionCheckerSlot, .field (checkerAt + 8) transaction,
    field32 (checkerAt + 20) (word i), .field (checkerAt + 24) coin.output.value.toBitVec,
    .field (checkerAt + 32) cacheAt, .field vectorAt rowsAt,
    .field (vectorAt + 8) (rowsAt + word (24 * items.length)),
    .field (vectorAt + 16) (rowsAt + word (24 * items.length)),
    bytesAt (cacheAt + 161) (Sha256.sha256d (encodeElems ((inputCommitments body).map Prod.fst))),
    bytesAt (cacheAt + 193) (Sha256.sha256d (encodeElems ((inputCommitments body).map Prod.snd))),
    bytesAt (cacheAt + 225) (Sha256.sha256d (encodeElems body.outputs.val)),
    bytesAt (cacheAt + 257) [1], array rowsAt 24 items (rowByte items),
    pool itemsAt (buffers items)]

/-- The caller's memory with the transaction, the witness and the five
functions. -/
def witnessed (body : TxBody) (i : Nat) (coin : Coin) (items : List (List UInt8)) : Memory :=
  Segment.loadWith (Segment.loadWith (Core.Legacy.image body i coin) codeParts)
    (dataParts body i coin items)

/-- The functions do not overlap. -/
private theorem codeOrdered : Segment.ordered 0 codeParts = true := by decide +kernel

/-- Nor do the data. -/
private theorem dataOrdered (limits : WitnessLimits items) :
    Segment.ordered 0 (dataParts body i coin items) = true := by
  have count := limits.count
  have total := limits.total
  have size := Core.Legacy.buffers_length items
  have literal (v : Nat) : (OfNat.ofNat v : Word).toNat = v % 2 ^ 64 := rfl
  simp only [dataParts, bytesAt, checkerAt, vectorAt, cacheAt, rowsAt, itemsAt, Segment.ordered,
    Bool.and_eq_true, decide_eq_true_eq, Segment.field, field32, array, pool, Segment.image,
    List.size_toArray, List.length_map, Sha256.sha256d_length, List.length_singleton,
    BitVec.toNat_add, literal, Nat.reducePow, Nat.reduceMod, Nat.reduceAdd]
  split_ands <;> first | trivial | omega

/-- All data lie in this range. -/
private theorem dataPlace (limits : WitnessLimits items) :
    ∀ s ∈ dataParts body i coin items,
      0x3600000 ≤ s.start.toNat ∧ s.start.toNat + s.size ≤ 0x4000000 := by
  have count := limits.count
  have total := limits.total
  have size := Core.Legacy.buffers_length items
  have literal (v : Nat) : (OfNat.ofNat v : Word).toNat = v % 2 ^ 64 := rfl
  simp only [dataParts, bytesAt, checkerAt, vectorAt, cacheAt, rowsAt, itemsAt,
    List.forall_mem_cons, Segment.field, field32, array, pool, Segment.image,
    List.size_toArray, List.length_map, Sha256.sha256d_length, List.length_singleton,
    BitVec.toNat_add, literal, Nat.reducePow, Nat.reduceMod, Nat.reduceAdd]
  split_ands <;> first | (intro s mem; cases mem) | omega

/-- The addresses of the five functions and of the data. -/
def freeRanges : List (Nat × Nat) :=
  (0x3600000, 0x4000000) :: codeParts.map fun s => (s.start.toNat, s.start.toNat + s.size)

/-- The segment touches none of these ranges. -/
private def misses (s : Segment) : Bool :=
  freeRanges.all fun r => decide (s.start.toNat + s.size ≤ r.1 ∨
    (r.2 ≤ s.start.toNat ∧ s.start.toNat + s.size ≤ 2 ^ 64))

/-- No segment of the loader touches a free range. -/
private theorem partsMiss (small : pk.length ≤ 10000) : (parts pk).all misses = true := by
  have within : 7 < (parts pk).length := by
    rw [show (parts pk).length = (parts []).length from rfl]
    decide
  have before : ((parts pk).take 7).all misses = true := by
    change ((parts []).take 7).all misses = true
    decide +kernel
  have after : ((parts pk).drop 8).all misses = true := by
    change ((parts []).drop 8).all misses = true
    decide +kernel
  rw [← List.take_append_drop 7 (parts pk), List.drop_eq_getElem_cons within,
    show (parts pk)[7] = .image 0x10000 (pk.map UInt8.toBitVec).toArray from rfl,
    List.all_append, List.all_cons, before, after]
  simp only [Bool.true_and, Bool.and_true, misses, List.all_eq_true, decide_eq_true_eq,
    Segment.image, List.size_toArray, List.length_map]
  have high : ∀ r ∈ freeRanges, 0x20000 ≤ r.1 := by decide +kernel
  intro r mem
  have := high r mem
  rw [show (0x10000 : Word).toNat = 0x10000 from rfl]
  omega

/-- No helper part does. -/
private theorem helpersMiss : helperParts.all misses = true := by decide +kernel

/-- All free ranges lie above the script objects and the witness header. -/
private theorem freePlace : ∀ r ∈ freeRanges, 0x20000 ≤ r.1 ∧ r.2 ≤ 2 ^ 63 := by decide +kernel

/-- A segment that misses the ranges does not hold their bytes. -/
private theorem missed {s : Segment} {r : Nat × Nat} (miss : misses s = true)
    (mem : r ∈ freeRanges) (low : r.1 ≤ x.toNat) (high : x.toNat < r.2) :
    s.size ≤ (x - s.start).toNat := by
  have away := of_decide_eq_true (List.all_eq_true.mp miss r mem)
  have place := freePlace r mem
  rw [BitVec.toNat_sub]
  omega

/-- The loader keeps the caller's bytes in the free ranges. -/
theorem free (small : pk.length ≤ 10000) {r : Nat × Nat} (mem : r ∈ freeRanges)
    (low : r.1 ≤ x.toNat) (high : x.toNat < r.2) :
    flagMemory (carried m) empty sig pk x = m x := by
  have place := freePlace r mem
  have page : ¬(x - 0x2000).toNat < 4096 := by
    rw [BitVec.toNat_sub, show (0x2000 : Word).toNat = 0x2000 from rfl]
    omega
  have header := (Core.SequenceWitness.frame (carried m) empty).byte (a := x) (n := 1) (i := 0)
    (separate (by decide) (by omega) (.inl (le_trans (by decide) (place.1.trans low))))
    Nat.one_pos
  rw [show x + BitVec.ofNat 64 0 = x from BitVec.add_zero x] at header
  exact (((ite_eq_right page).trans (Segment.outsideWith fun s listed =>
    missed (List.all_eq_true.mp (partsMiss small) s listed) mem low high)).trans header).trans
      (Segment.outsideWith fun s listed =>
        missed (List.all_eq_true.mp helpersMiss s listed) mem low high)

/-- The address of a byte in a segment. -/
private theorem byteAt {s : Segment} (fit : s.start.toNat + s.size ≤ 2 ^ 63) (lt : j < s.size) :
    (s.start + word j).toNat = s.start.toNat + j := by
  rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- All data are there after the loader has run. -/
theorem dataInstalled (small : pk.length ≤ 10000) (limits : WitnessLimits items) :
    Installed (flagMemory (carried (witnessed body i coin items)) empty sig pk)
      (dataParts body i coin items) := by
  intro s mem j lt
  have place := dataPlace limits s mem
  have at_ := byteAt (by omega) lt
  exact (free small (r := (0x3600000, 0x4000000)) List.mem_cons_self (by omega)
    (by omega)).trans (Segment.installedWith (dataOrdered limits) mem j lt)

/-- So are the functions for witness programs. -/
theorem witnessCode (small : pk.length ≤ 10000) (limits : WitnessLimits items) :
    Witness.Linked permissions
      (flagMemory (carried (witnessed body i coin items)) empty sig pk) := fun k => by
  have listed : Segment.image k.base k.image ∈ codeParts := by
    cases k <;> simp [codeParts]
  refine ⟨fun j lt => ?_, ?_⟩
  · have low : ∀ s ∈ codeParts, s.start.toNat + s.size ≤ 0x3600000 := by decide +kernel
    have high := low _ listed
    have at_ := byteAt (by omega) (s := Segment.image k.base k.image) lt
    refine (free small (List.mem_cons_of_mem _ (List.mem_map_of_mem listed)) ?_ ?_).trans
      ((Segment.outsideWith fun s mem => ?_).trans
        (Segment.installedWith codeOrdered listed j lt))
    · exact (Nat.le_add_right _ _).trans at_.ge
    · exact at_.trans_lt (Nat.add_lt_add_left lt _)
    · have place := dataPlace limits s mem
      change _ ≤ (k.base + word j - s.start).toNat
      change (k.base + word j).toNat = k.base.toNat + j at at_
      change k.base.toNat + k.image.size ≤ _ at high
      rw [BitVec.toNat_sub, at_]
      omega
  · cases k <;> exact Verify.SequencePool.executable (by decide +kernel) (by decide +kernel)

/-- The parts lie outside the transaction. -/
theorem witnessedKeeps (limits : WitnessLimits items) :
    Keeps Core.Legacy.region (Core.Legacy.image body i coin)
      (carried (witnessed body i coin items)) := by
  intro a inside
  refine (carriedKeeps a inside).trans ((Segment.outsideWith fun s mem => ?_).trans
    (Segment.outsideWith fun s mem => ?_))
  all_goals
    unfold Core.Legacy.region at inside
    rw [BitVec.toNat_sub]
  · have := dataPlace limits s mem
    omega
  · have place : ∀ s ∈ codeParts, 0x5000 ≤ s.start.toNat ∧ s.start.toNat + s.size ≤ 0x2400000 := by
      decide +kernel
    have := place s mem
    omega

end BtcLean.Impl.ISA.X86.ScriptHash.Loaded
