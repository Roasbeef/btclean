import BtcLean.Impl.ISA.Core.LegacyLoadedObject
import BtcLean.Impl.ISA.Core.StackRows
import BtcLean.Impl.ISA.Core.WitnessLimits

/-!
  # Bitcoin Core's checker and witness in one concrete memory

  The loader puts a checker, the prepared hashes and all witness items at
  fixed addresses. Both instruction sets use the same objects. Only the
  address of the method table differs.

  Checked claims:
  * The parts do not overlap, for every witness within the size limits. They
    lie between 0x3600000 and 0x50000000, and the witness lies above 0x30000000.
  * A memory that holds the parts has the checker of the input, the prepared
    hashes of the transaction and every item of the witness.
-/

namespace BtcLean.Impl.ISA.Core.WitnessLoader

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core.Legacy (Installed array buffers dataAt field32 reserve reserve_spec
  transaction)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)
open BtcLean.Impl.ISA.Spend.TxFixture (pool)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash (inputCommitments)
open BtcLean.Serialize (encodeElems)

set_option maxRecDepth 65536

variable {m : Memory} {slot : Word} {body : TxBody} {i n : Nat} {coin : Coin}
  {items : List (List UInt8)}

/-- The checker with prepared hashes. -/
def checkerAt : Word := 0x3600000

/-- The vector of the witness items. -/
def vectorAt : Word := 0x3600100

/-- The object with the prepared hashes. -/
def cacheAt : Word := 0x3600200

/-- The headers of the witness items. -/
def rowsAt : Word := 0x30000000

/-- The bytes of the witness items. -/
def itemsAt : Word := 0x40000000

/-- The header of item `i` at its three offsets. -/
def rowByte (items : List (List UInt8)) (i : Nat) (item : List UInt8) (k : Nat) : BitVec 8 :=
  if k < 8 then (dataAt itemsAt items i >>> (8 * k)).truncate 8
  else if k < 16 then ((dataAt itemsAt items i + word item.length) >>> (8 * (k - 8))).truncate 8
  else ((dataAt itemsAt items i + word (reserve item.length)) >>> (8 * (k - 16))).truncate 8

/-- The bytes of a list. -/
def bytesAt (a : Word) (bytes : List UInt8) : Segment :=
  .image a (bytes.map UInt8.toBitVec).toArray

/-- The checker with its method table at `slot`, the witness and the
prepared hashes. -/
def dataParts (slot : Word) (body : TxBody) (i : Nat) (coin : Coin) (items : List (List UInt8)) :
    List Segment :=
  [.field checkerAt slot, .field (checkerAt + 8) transaction,
    field32 (checkerAt + 20) (word i), .field (checkerAt + 24) coin.output.value.toBitVec,
    .field (checkerAt + 32) cacheAt, .field vectorAt rowsAt,
    .field (vectorAt + 8) (rowsAt + word (24 * items.length)),
    .field (vectorAt + 16) (rowsAt + word (24 * items.length)),
    bytesAt (cacheAt + 161) (Sha256.sha256d (encodeElems ((inputCommitments body).map Prod.fst))),
    bytesAt (cacheAt + 193) (Sha256.sha256d (encodeElems ((inputCommitments body).map Prod.snd))),
    bytesAt (cacheAt + 225) (Sha256.sha256d (encodeElems body.outputs.val)),
    bytesAt (cacheAt + 257) [1], array rowsAt 24 items (rowByte items),
    pool itemsAt (buffers items)]

/-- The data do not overlap. -/
theorem dataOrdered (limits : WitnessLimits items) :
    Segment.ordered 0 (dataParts slot body i coin items) = true := by
  have total := limits.total
  have size := Core.Legacy.buffers_length items
  have literal (v : Nat) : (OfNat.ofNat v : Word).toNat = v % 2 ^ 64 := rfl
  simp only [dataParts, bytesAt, checkerAt, vectorAt, cacheAt, rowsAt, itemsAt, Segment.ordered,
    Bool.and_eq_true, decide_eq_true_eq, Segment.field, field32, array, pool, Segment.image,
    List.size_toArray, List.length_map, Sha256.sha256d_length, List.length_singleton,
    BitVec.toNat_add, literal, Nat.reducePow, Nat.reduceMod, Nat.reduceAdd]
  split_ands <;> first | trivial | omega

/-- All data lie in this range. -/
theorem dataPlace (limits : WitnessLimits items) :
    ∀ s ∈ dataParts slot body i coin items,
      0x3600000 ≤ s.start.toNat ∧ s.start.toNat + s.size ≤ 0x50000000 := by
  have total := limits.total
  have size := Core.Legacy.buffers_length items
  have literal (v : Nat) : (OfNat.ofNat v : Word).toNat = v % 2 ^ 64 := rfl
  simp only [dataParts, bytesAt, checkerAt, vectorAt, cacheAt, rowsAt, itemsAt,
    List.forall_mem_cons, Segment.field, field32, array, pool, Segment.image,
    List.size_toArray, List.length_map, Sha256.sha256d_length, List.length_singleton,
    BitVec.toNat_add, literal, Nat.reducePow, Nat.reduceMod, Nat.reduceAdd]
  split_ands <;> first | (intro s mem; cases mem) | omega

/-- The items in the vector. -/
def rowsOf (items : List (List UInt8)) : List StackRow :=
  items.mapIdx fun i item => ⟨dataAt itemsAt items i, reserve item.length, item⟩

/-- The items are those of the witness. -/
theorem rowsOf_bytes : (rowsOf items).map StackRow.bytes = items := by
  refine List.ext_getElem (by simp [rowsOf]) fun i _ _ => ?_
  simp [rowsOf]

/-- There is one header for each item. -/
theorem rowsOf_length : (rowsOf items).length = items.length := by simp [rowsOf]

/-- The buffer of an item lies in the area of the items. -/
private theorem bufferPlace (limits : WitnessLimits items) {i : Nat} (lt : i < items.length) :
    (dataAt itemsAt items i).toNat + reserve items[i].length ≤ 0x50000000 ∧
      0x40000000 ≤ (dataAt itemsAt items i).toNat := by
  have total := limits.total
  have size := Core.Legacy.buffers_length items
  have base : itemsAt.toNat = 0x40000000 := rfl
  have fits := (Core.Legacy.dataRange (m := fun x => (pool itemsAt (buffers items)).byte
    (x - itemsAt).toNat) (ls := [pool itemsAt (buffers items)]) (base := itemsAt)
    (fun seg mem j lt => by
      obtain rfl := List.mem_singleton.mp mem
      dsimp only
      have small : (pool itemsAt (buffers items)).size = (buffers items).flatten.length := by
        rw [pool, Segment.image, List.size_toArray, List.length_map]
      rw [show (pool itemsAt (buffers items)).start = itemsAt from rfl, BitVec.add_comm,
        BitVec.add_sub_cancel, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
    (List.mem_singleton_self _) (by omega) (by omega) lt).1
  have most : ((buffers items).take i).flatten.length ≤ (buffers items).flatten.length :=
    (List.take_sublist _ _).flatten.length_le
  refine ⟨by omega, ?_⟩
  rw [dataAt, Spend.TxFixture.scriptPtr, word, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The bytes of an item lie there too. -/
theorem rowPlace (limits : WitnessLimits items) : ∀ row ∈ rowsOf items,
    row.ptr.toNat + row.bytes.length ≤ 0x50000000 ∧ 0x40000000 ≤ row.ptr.toNat := by
  intro row mem
  obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem mem
  have lt' : i < items.length := by rwa [rowsOf_length] at lt
  have := bufferPlace limits lt'
  have := (reserve_spec items[i].length).1
  simp only [rowsOf, List.getElem_mapIdx]
  omega

/-- The vector holds the items. -/
private theorem headers (h : Installed m (dataParts slot body n coin items))
    (limits : WitnessLimits items) : RowsAt m rowsAt (rowsOf items) := by
  intro i lt
  have lt' : i < items.length := by rwa [rowsOf_length] at lt
  have total := limits.total
  have size := Core.Legacy.buffers_length items
  have base : itemsAt.toNat = 0x40000000 := rfl
  have place := bufferPlace limits lt'
  have spec := reserve_spec items[i].length
  have each := limits.each items[i] (List.getElem_mem lt')
  have listed : array rowsAt 24 items (rowByte items) ∈ dataParts slot body n coin items := by
    simp [dataParts]
  have at_ := h.entryAt listed lt'
  have range := (Core.Legacy.dataRange h (base := itemsAt) (by simp [dataParts]) (by omega)
    (by omega) lt').2
  have row : (rowsOf items)[i] = ⟨dataAt itemsAt items i, reserve items[i].length, items[i]⟩ := by
    simp [rowsOf]
  rw [row]
  have read (o : Nat) (v : Word) (bytes : ∀ j < 8, rowByte items i items[i] (o + j) =
      (v >>> (8 * j)).truncate 8) (fit : o + 8 ≤ 24) :
      readLE m (rowsAt + word (24 * i) + word o) 8 = v :=
    Core.Legacy.Field.read8 fun j lt => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact (at_ (o + j) (by omega)).trans (bytes j lt)
  refine {
    first := by simpa using read 0 (dataAt itemsAt items i) (fun j lt => by
      simp [rowByte, lt]) (by decide)
    last := read 8 (dataAt itemsAt items i + word items[i].length) (fun j lt => by
      rw [rowByte, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left])
      (by decide)
    stop := read 16 (dataAt itemsAt items i + word (reserve items[i].length)) (fun j lt => by
      rw [rowByte, ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left])
      (by decide)
    fits := spec.1
    small := by dsimp only [reserve]; omega
    null := ⟨fun zero => by dsimp only at zero; omega, fun zero => by
      dsimp only at zero
      rw [zero] at place
      exact absurd place.2 (by decide)⟩
    data := ShaReply.reads rfl (by dsimp only; omega) range.contents }

/-- What the caller's objects hold for input `i`. -/
structure Prepared (m : Memory) (slot : Word) (body : TxBody) (i : Nat) (coin : Coin)
    (items : List (List UInt8)) : Prop where
  /-- The method table. -/
  method : readLE m checkerAt 8 = slot
  /-- The transaction. -/
  tx : readLE m (checkerAt + 8#64) 8 = transaction
  /-- The input. -/
  index : readLE m (checkerAt + 20#64) 4 = word i
  /-- The amount of the coin. -/
  value : readLE m (checkerAt + 24#64) 8 = coin.output.value.toBitVec
  /-- The object with the prepared hashes. -/
  cache : readLE m (checkerAt + 32#64) 8 = cacheAt
  /-- The hashes are ready. -/
  ready : readLE m (cacheAt + 257#64) 1 = 1
  /-- The hash of the outpoints. -/
  prevouts : ShaReply.argument m (cacheAt + 161#64) 32#64 =
    Sha256.sha256d (encodeElems ((inputCommitments body).map Prod.fst))
  /-- The hash of the sequence numbers. -/
  sequences : ShaReply.argument m (cacheAt + 193#64) 32#64 =
    Sha256.sha256d (encodeElems ((inputCommitments body).map Prod.snd))
  /-- The hash of the outputs. -/
  outputs : ShaReply.argument m (cacheAt + 225#64) 32#64 =
    Sha256.sha256d (encodeElems body.outputs.val)
  /-- The start of the headers. -/
  first : readLE m vectorAt 8 = rowsAt
  /-- Their end. -/
  last : readLE m (vectorAt + 8#64) 8 = rowsAt + word (24 * (rowsOf items).length)
  /-- The headers and the items. -/
  rows : RowsAt m rowsAt (rowsOf items)

/-- A memory with the parts has the objects. -/
theorem prepared (h : Installed m (dataParts slot body i coin items))
    (limits : WitnessLimits items) (small : i < 2 ^ 32) : Prepared m slot body i coin items := by
  have hash (a : Word) (bytes : List UInt8) (size : bytes.length = 32)
      (listed : bytesAt a bytes ∈ dataParts slot body i coin items) :
      ShaReply.argument m a 32#64 = bytes :=
    ShaReply.reads (by rw [size]) (by omega) fun j lt => by
      refine (h _ listed j (by simpa [bytesAt, Segment.image] using lt)).trans ?_
      simp [bytesAt, Segment.image, lt]
  exact {
    method := h.wordAt (p := checkerAt) (by simp [dataParts])
    tx := h.wordAt (p := checkerAt + 8) (by simp [dataParts])
    index := Core.Legacy.Field.readNat (h (field32 (checkerAt + 20) (word i))
      (by simp [dataParts])) small
    value := h.wordAt (p := checkerAt + 24) (by simp [dataParts])
    cache := h.wordAt (p := checkerAt + 32) (by simp [dataParts])
    ready := by
      have byte := h (bytesAt (cacheAt + 257) [1]) (by simp [dataParts]) 0 (by decide)
      have same : m (cacheAt + 257#64) = 1#8 :=
        (congrArg _ (BitVec.add_zero _).symm).trans byte
      simp only [readLE, BitVec.add_zero, same]
      decide
    prevouts := hash (cacheAt + 161) _ (Sha256.sha256d_length _) (by simp [dataParts])
    sequences := hash (cacheAt + 193) _ (Sha256.sha256d_length _) (by simp [dataParts])
    outputs := hash (cacheAt + 225) _ (Sha256.sha256d_length _) (by simp [dataParts])
    first := h.wordAt (by simp [dataParts])
    last := by
      rw [rowsOf_length]
      exact h.wordAt (p := vectorAt + 8) (by simp [dataParts])
    rows := headers h limits }

/-- The vector is empty exactly if the witness is. -/
theorem Prepared.empty (h : Prepared m slot body i coin items) (limits : WitnessLimits items) :
    readLE m (vectorAt + 8#64) 8 = readLE m vectorAt 8 ↔ items = [] := by
  have count := limits.count
  rw [h.last, h.first, rowsOf_length]
  constructor
  · intro same
    have start : rowsAt.toNat = 0x30000000 := rfl
    have next := congrArg BitVec.toNat same
    rw [word, BitVec.toNat_add, BitVec.toNat_ofNat, start,
      Nat.mod_eq_of_lt (a := 24 * _) (by omega), Nat.mod_eq_of_lt (by omega)] at next
    exact List.length_eq_zero_iff.mp (by omega)
  · rintro rfl
    rfl

end BtcLean.Impl.ISA.Core.WitnessLoader
