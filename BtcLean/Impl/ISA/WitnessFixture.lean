import BtcLean.Impl.ISA.CachedHashes
import BtcLean.Impl.ISA.LoopWitnessItems
import BtcLean.Impl.ISA.Spend.TxBodyAt

/-!
  # The witness of an input and the cached hashes in an example memory

  An example memory gets a witness by a few more segments. The slice in the record of the
  selected input refers to a table of items. The table, the cached hashes and the bytes of the
  items start at one address, which each architecture chooses. This module does not depend on
  the architecture.

  Checked claims:
  * The segments do not overlap, and they change only the slice below that address.
  * The rows of the table hold the items of the witness.
  * The three cached hashes belong to the transaction.
-/

namespace BtcLean.Impl.ISA.WitnessFixture

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop (Loose Row Witnessed)
open BtcLean.Impl.ISA.Multisig (Item Seen)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)
open BtcLean.Impl.ISA.Spend.TxFixture (slots pool scriptPtr)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash (inputCommitments)
open BtcLean.Serialize (encodeElems)

/-- The three cached hashes of a transaction. -/
def sums (body : TxBody) : List UInt8 :=
  Sha256.sha256d (encodeElems ((inputCommitments body).map Prod.fst)) ++
    (Sha256.sha256d (encodeElems ((inputCommitments body).map Prod.snd)) ++
      Sha256.sha256d (encodeElems body.outputs.val))

/-- A slice header with a length that is also the capacity. -/
def header (ptr : Word) (size k : Nat) : Word := if k = 0 then ptr else word size

/-- The address of the cached hashes. The table of the items starts at `base`. -/
def cache (base : Word) : Word := base + word 0x8000000

/-- The address of the first item. -/
def store (base : Word) : Word := base + word 0x8010000

/-- The witness: the slice in the record of the input, the table of the items, the cached
hashes and the items. -/
def parts (base : Word) (body : TxBody) (items : List (List UInt8)) : List Segment :=
  [slots 0x4040 3 (header base items.length),
    slots base (3 * items.length) (fun k =>
      header (scriptPtr (store base) items (k / 3)) (items.getD (k / 3) []).length (k % 3)),
    .image (cache base) ((sums body).map UInt8.toBitVec).toArray, pool (store base) items]

/-- The base address leaves space for the witness. The items have at most 1 TiB together. -/
def Room (base : Word) (items : List (List UInt8)) : Prop :=
  base.toNat % 8 = 0 ∧ 0x4058 ≤ base.toNat ∧ items.length ≤ 4000000 ∧
    items.flatten.length ≤ 2 ^ 40 ∧ base.toNat + 0x8010000 + items.flatten.length ≤ 2 ^ 63

/-- The bytes of the witness are in the memory. -/
def Installed (base : Word) (body : TxBody) (items : List (List UInt8)) (m : Memory) : Prop :=
  ∀ seg ∈ parts base body items, ∀ j < seg.size, m (seg.start + word j) = seg.byte j

/-- What holds from the base address to the end of the witness. -/
def Above (base : Word) (items : List (List UInt8)) (P : Word → Prop) : Prop :=
  ∀ x : Word, base.toNat ≤ x.toNat →
    x.toNat < base.toNat + 0x8010000 + items.flatten.length → P x

variable {base x : Word} {body : TxBody} {items : List (List UInt8)} {m : Memory} {k n : Nat}
  {p : Permissions} {I : Word → Prop}

/-- The three hashes together have 96 bytes. -/
theorem sums_length : (sums body).length = 96 := by simp [sums, Sha256.sha256d_length]

private theorem cache_nat (r : Room base items) : (cache base).toNat = base.toNat + 0x8000000 := by
  have := r.2.2.2
  rw [cache, word, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem store_nat (r : Room base items) : (store base).toNat = base.toNat + 0x8010000 := by
  have := r.2.2.2
  rw [store, word, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The segments follow each other. -/
private theorem ordered (r : Room base items) :
    Segment.ordered 0x4040 (parts base body items) = true := by
  have one := cache_nat r
  have two := store_nat r
  obtain ⟨-, low, few, high⟩ := r
  simp only [parts, Segment.ordered, slots, pool, Segment.image, List.size_toArray,
    List.length_map, sums_length, one, two, Bool.and_eq_true, decide_eq_true_eq,
    BitVec.reduceToNat]
  exact ⟨by omega, by omega, by omega, by omega, trivial⟩

/-- A memory with the segments holds the bytes. -/
theorem installed (r : Room base items) :
    Installed base body items (Segment.loadWith m (parts base body items)) :=
  fun _ mem j lt => Segment.installedWith (ordered r) mem j lt

/-- Below the base address, the segments change only the slice of the selected input. -/
theorem outside (r : Room base items) (low : x.toNat < base.toNat)
    (away : x.toNat < 0x4040 ∨ 0x4058 ≤ x.toNat) :
    Segment.loadWith m (parts base body items) x = m x := by
  refine Segment.outsideWith fun part mem => ?_
  have one := cache_nat r
  have two := store_nat r
  obtain ⟨-, -, few, high⟩ := r
  have := x.isLt
  simp only [parts, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · change 24 ≤ (x - 0x4040).toNat
    rw [BitVec.toNat_sub, show (0x4040 : Word).toNat = 0x4040 from rfl]
    omega
  · change 8 * (3 * items.length) ≤ (x - base).toNat
    rw [BitVec.toNat_sub]
    omega
  · change ((sums body).map UInt8.toBitVec).toArray.size ≤ (x - cache base).toNat
    rw [List.size_toArray, List.length_map, sums_length, BitVec.toNat_sub, one]
    omega
  change (items.flatten.map UInt8.toBitVec).toArray.size ≤ (x - store base).toNat
  rw [List.size_toArray, List.length_map, BitVec.toNat_sub, two]
  omega

/-- The item `k` of the witness in memory. -/
def item (base : Word) (items : List (List UInt8)) (k : Nat) : Item :=
  ⟨scriptPtr (store base) items k, (items.getD k []).length, items.getD k []⟩

/-- The first `n` items, with the last one first. -/
def things (base : Word) (items : List (List UInt8)) : Nat → List Item
  | 0 => []
  | n + 1 => item base items n :: things base items n

/-- The list has `n` items. -/
theorem things_length : (things base items n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [things, List.length_cons, ih]

/-- All items are the witness. -/
theorem things_bytes : ((things base items items.length).map Item.bytes).reverse = items := by
  have all : ∀ n ≤ items.length,
      ((things base items n).map Item.bytes).reverse = items.take n := by
    intro n le
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [things, List.map_cons, List.reverse_cons, ih (by omega), List.take_add_one,
        List.getElem?_eq_getElem (by omega)]
      simp [item, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show n <
        items.length by omega)]
  exact (all _ le_rfl).trans List.take_length

/-- No item is at address zero. -/
theorem things_present (r : Room base items) (few : n ≤ items.length) :
    ∀ x ∈ things base items n, x.ptr ≠ 0 := by
  induction n with
  | zero => exact fun _ mem => absurd mem List.not_mem_nil
  | succ n ih =>
    intro x mem
    rcases List.mem_cons.mp mem with rfl | mem
    · intro zero
      have part : (items.take n).flatten.length ≤ items.flatten.length :=
        ((List.take_sublist n items).flatten).length_le
      have high := r.2.2.2
      have at_ := congrArg BitVec.toNat zero
      change (scriptPtr (store base) items n).toNat = 0 at at_
      rw [scriptPtr, BitVec.toNat_add, word, BitVec.toNat_ofNat, store_nat r] at at_
      omega
    exact ih (by omega) x mem

/-- A range of the witness. -/
private theorem range {P : Word → Prop} (r : Room base items) (above : Above base items P)
    {a : Word} (low : base.toNat ≤ a.toNat)
    (high : a.toNat + n ≤ base.toNat + 0x8010000 + items.flatten.length) : Span P a n := by
  have := r.2.2.2
  refine ⟨by omega, fun i lt => above _ ?_ ?_⟩ <;>
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega

/-- The bytes of an item. -/
private theorem item_at (r : Room base items) (there : Installed base body items m)
    (above : Above base items (Seen p I)) (lt : k < items.length) :
    Loose (item base items k) p I m := by
  have get : items.getD k [] = items[k] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt, Option.getD_some]
  have part : (items.take k).flatten.length + items[k].length ≤ items.flatten.length := by
    conv => rhs; rw [← List.take_append_drop k items]
    rw [List.flatten_append, List.drop_eq_getElem_cons lt, List.flatten_cons]
    simp only [List.length_append]
    omega
  have high := r.2.2.2
  have place : (scriptPtr (store base) items k).toNat =
      base.toNat + 0x8010000 + (items.take k).flatten.length := by
    rw [scriptPtr, BitVec.toNat_add, word, BitVec.toNat_ofNat, store_nat r]
    omega
  unfold item
  rw [get]
  exact ⟨range r above (by dsimp only; omega) (by dsimp only; omega), fun j hj =>
    Spend.TxFixture.poolAt (there _ (by simp [parts])) k lt j hj, le_rfl, by dsimp only; omega⟩

/-- A row of the table of items. -/
private theorem row_at (there : Installed base body items m) (lt : k < items.length) :
    Row m (StackPush.slot base k) (item base items k) := by
  have cell (o : Nat) (few : o < 3) : readLE m (base + word (8 * (3 * k + o))) 8 =
      header (scriptPtr (store base) items k) (items.getD k []).length o := by
    refine (Spend.TxFixture.slotAt (3 * k + o) (by omega) fun j hj _ =>
      there _ (.tail _ (.head _)) j hj).trans ?_
    rw [show (3 * k + o) / 3 = k by omega, show (3 * k + o) % 3 = o by omega]
  have at_ (o : Nat) : StackPush.slot base k + BitVec.ofNat 64 (8 * o) =
      base + word (8 * (3 * k + o)) := by
    rw [StackPush.slot, BitVec.add_assoc, word, word, ← BitVec.ofNat_add]
    congr 2
    omega
  exact ⟨(congrArg (readLE _ · 8) (at_ 0)).trans (cell 0 (by decide)),
    (congrArg (readLE _ · 8) (at_ 1)).trans (cell 1 (by decide)),
    (congrArg (readLE _ · 8) (at_ 2)).trans (cell 2 (by decide))⟩

/-- The memory holds the witness. -/
theorem witnessed (r : Room base items) (there : Installed base body items m)
    (above : Above base items (Seen p I)) :
    Witnessed p I m base (things base items items.length) where
  rows := by
    have all : ∀ n ≤ items.length, BtcLean.Impl.ISA.Loop.Rows m base (things base items n) := by
      intro n le
      induction n with
      | zero => trivial
      | succ n ih =>
        refine ⟨?_, ih (by omega)⟩
        rw [things_length]
        exact row_at there (by omega)
    exact all _ le_rfl
  table := by
    have := r.2.2.1
    rw [things_length]
    exact range r above le_rfl (by omega)
  lined := r.1
  bytes := by
    have all : ∀ n ≤ items.length, ∀ x ∈ things base items n, Loose x p I m := by
      intro n le
      induction n with
      | zero => exact fun x mem => absurd mem List.not_mem_nil
      | succ n ih =>
        intro x mem
        rcases List.mem_cons.mp mem with rfl | mem
        · exact item_at r there above (by omega)
        exact ih (by omega) x mem
    exact all _ le_rfl

/-- The record of the input refers to the table of items. -/
theorem slice_at (there : Installed base body items m) :
    RV64.NewEngine.SliceAt m 0x4040 base (word items.length) (word items.length) := by
  have cell (o : Nat) (few : o < 3) : readLE m (0x4040 + word (8 * o)) 8 =
      header base items.length o :=
    Spend.TxFixture.slotAt o few fun j hj _ => there _ (.head _) j hj
  exact ⟨cell 0 (by decide), cell 1 (by decide), cell 2 (by decide)⟩

/-- A part of the cached hashes. -/
private theorem sum_at (there : Installed base body items m) (off : Nat) (fits : off + 32 ≤ 96) :
    ShaReply.argument m (cache base + word off) 32 = ((sums body).drop off).take 32 := by
  have size : (((sums body).drop off).take 32).length = 32 := by
    rw [List.length_take, List.length_drop, sums_length]
    omega
  refine ShaReply.reads (by rw [size]; rfl) (by omega) fun j hj => ?_
  rw [size] at hj
  rw [BitVec.add_assoc, word, word, ← BitVec.ofNat_add]
  refine (there (.image (cache base) ((sums body).map UInt8.toBitVec).toArray)
    (by simp [parts]) (off + j) (by
      change off + j < ((sums body).map UInt8.toBitVec).toArray.size
      rw [List.size_toArray, List.length_map, sums_length]
      omega)).trans ?_
  change ((sums body).map UInt8.toBitVec).toArray[off + j]! = _
  rw [getElem!_pos _ _ (by rw [List.size_toArray, List.length_map, sums_length]; omega)]
  simp

/-- The cached hashes belong to the transaction. -/
theorem cached_hashes (r : Room base items) (there : Installed base body items m)
    (above : Above base items (Seen p I)) :
    CachedHashes (Seen p I) m (cache base) body := by
  have len := Sha256.sha256d_length
  have at_ := cache_nat r
  refine ⟨range r above (by omega) (by omega), ?_, ?_, ?_⟩
  · refine (show _ = _ from by simpa [word] using sum_at there 0 (by decide)).trans ?_
    simp [sums, len]
  · refine (show _ = _ from sum_at there 32 (by decide)).trans ?_
    simp [sums, len]
  · refine (show _ = _ from sum_at there 64 (by decide)).trans ?_
    rw [sums, ← List.append_assoc, List.drop_left' (by simp [len]),
      List.take_of_length_le (len _).le]

end BtcLean.Impl.ISA.WitnessFixture
