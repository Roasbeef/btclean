import BtcLean.Impl.ISA.Core.CacheSeat
import BtcLean.Impl.ISA.Core.LoadedCache
import BtcLean.Impl.ISA.Core.TagContext
import BtcLean.Impl.ISA.Core.TaprootLoader

/-!
  # The signature cache of a checker in one concrete memory

  A caching checker has two more fields than the generic one. The first tells
  whether it stores new entries. The second refers to the signature cache. The
  loader puts both fields behind the checker of the witness loader, and the two
  salted contexts of the cache at a free address.

  The rest of the cache object starts at 0x90000000. No caller of the cache
  reads there. The loader leaves these bytes and the entries to the proofs that
  need them.

  Checked claims:
  * The parts do not overlap each other, the checker, the witness, the spent
    outputs or the transaction.
  * A memory that holds the parts has a checker with this flag that refers to
    the salted contexts.
-/

namespace BtcLean.Impl.ISA.Core.CacheLoader

open BtcLean.Impl.Btcd.RiscV (Word Memory readByte readLE)
open BtcLean.Impl.ISA.Core.Legacy (Installed)
open BtcLean.Impl.ISA.Core.TaprootLoader (SpentLimits contextSegment contextSegment_buffered
  spentParts spentPlace)
open BtcLean.Impl.ISA.Core.WitnessLoader (WitnessLimits bytesAt cacheAt checkerAt dataParts itemsAt
  rowsAt vectorAt)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)
open BtcLean.Impl.ISA.Spend.TxFixture (pool)
open BtcLean.Impl.ISA.Tokenizer (Keeps word)

set_option maxRecDepth 65536

variable {m : Memory} {slot : Word} {body : TxBody} {i : Nat} {coin : Coin} {outs : List TxOut}
  {items : List (List UInt8)} {seen : Option LoadedCache} {one : LoadedCache}

/-- The object of the signature cache. -/
def seat : CacheSeat where
  place := 0x8FFFFF30

/-- The two fields of a caching checker and the salted contexts. A checker
without a cache has none of them. -/
def cacheParts : Option LoadedCache → List Segment
  | none => []
  | some seen =>
    [bytesAt (checkerAt + 40) [if seen.store then 1 else 0], .field (checkerAt + 48) seat.place,
      contextSegment seat.place (cacheSalt seen.cache 0x45),
      contextSegment (seat.place + 104) (cacheSalt seen.cache 0x53)]

/-- The parts do not overlap. -/
theorem cacheOrdered : Segment.ordered 0 (cacheParts seen) = true := by
  cases seen with
  | none => rfl
  | some one =>
    simp only [cacheParts, contextSegment, Segment.ordered, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨(by decide : 0 ≤ (checkerAt + 40).toNat ∧ (checkerAt + 40).toNat + 1 ≤ 2 ^ 64),
      (by decide : (checkerAt + 40).toNat + 1 ≤ (checkerAt + 48).toNat ∧
        (checkerAt + 48).toNat + 8 ≤ 2 ^ 64), by decide, by decide, trivial⟩

/-- All parts lie in these two ranges. -/
theorem cachePlace : ∀ s ∈ cacheParts seen,
    0x3600028 ≤ s.start.toNat ∧ s.start.toNat + s.size ≤ 0x3600038 ∨
      0x8FFFFF30 ≤ s.start.toNat ∧ s.start.toNat + s.size ≤ 0x90000000 := by
  cases seen with
  | none => exact fun _ mem => absurd mem List.not_mem_nil
  | some one =>
    simp only [cacheParts, contextSegment, List.forall_mem_cons]
    exact ⟨.inl (by decide : 0x3600028 ≤ (checkerAt + 40).toNat ∧
      (checkerAt + 40).toNat + 1 ≤ 0x3600038), by decide, by decide, by decide,
      fun _ mem => absurd mem List.not_mem_nil⟩

/-- The checker and the witness lie outside them. -/
theorem dataOutside (limits : WitnessLimits items) :
    ∀ s ∈ dataParts slot body i coin items,
      0x3600000 ≤ s.start.toNat ∧ s.start.toNat + s.size ≤ 0x3600028 ∨
      0x3600100 ≤ s.start.toNat ∧ s.start.toNat + s.size ≤ 0x3600400 ∨
      0x3610000 ≤ s.start.toNat ∧ s.start.toNat + s.size ≤ 0x4000000 := by
  have count := limits.count
  have total := limits.total
  have size := Legacy.buffers_length items
  have literal (v : Nat) : (OfNat.ofNat v : Word).toNat = v % 2 ^ 64 := rfl
  simp only [dataParts, bytesAt, checkerAt, vectorAt, cacheAt, rowsAt, itemsAt,
    List.forall_mem_cons, Segment.field, Legacy.field32, Legacy.array, pool, Segment.image,
    List.size_toArray, List.length_map, Sha256.sha256d_length, List.length_singleton,
    BitVec.toNat_add, literal, Nat.reducePow, Nat.reduceMod, Nat.reduceAdd]
  split_ands <;> first | (intro s mem; cases mem) | omega

/-- The caller's memory with the parts over another memory. -/
def cacheMemory (m : Memory) (seen : Option LoadedCache) : Memory :=
  Segment.loadWith m (cacheParts seen)

/-- The parts are there. -/
theorem cacheInstalled : Installed (cacheMemory m seen) (cacheParts seen) :=
  fun _ mem => Segment.installedWith cacheOrdered mem

/-- An address outside the two ranges keeps its byte. -/
theorem cache_kept {x : Word} (away : x.toNat < 0x3600028 ∨
    0x3600038 ≤ x.toNat ∧ x.toNat < 0x8FFFFF30 ∨ 0x90000000 ≤ x.toNat) :
    cacheMemory m seen x = m x :=
  Segment.outsideWith fun s mem => by
    have := cachePlace s mem
    rw [BitVec.toNat_sub]
    omega

/-- The checker and the witness stay. -/
theorem dataInstalled (held : Installed m (dataParts slot body i coin items))
    (witness : WitnessLimits items) :
    Installed (cacheMemory m seen) (dataParts slot body i coin items) := by
  intro s mem j lt
  have := dataOutside witness s mem
  refine (cache_kept ?_).trans (held s mem j lt)
  rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- So do the spent outputs. -/
theorem spentInstalled (held : Installed m (spentParts body outs)) (limits : SpentLimits outs) :
    Installed (cacheMemory m seen) (spentParts body outs) := by
  intro s mem j lt
  have := spentPlace limits s mem
  refine (cache_kept ?_).trans (held s mem j lt)
  rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- So does the transaction. -/
theorem txKept {image : Memory} (keep : Keeps Legacy.region image m) :
    Keeps Legacy.region image (cacheMemory m seen) := fun a inside =>
  (cache_kept (by unfold Legacy.region at inside; omega)).trans (keep a inside)

/-- What the parts give to the caching checker. -/
structure Ready (m : Memory) (seen : LoadedCache) : Prop where
  /-- The flag has its value. -/
  store : readLE m (checkerAt + 40#64) 1 = if seen.store then 1 else 0
  /-- It refers to the cache. -/
  place : readLE m (checkerAt + 48#64) 8 = seat.place
  /-- The two contexts have absorbed their salts. -/
  salted : CacheSalted m seat.place seen.cache

/-- A memory that holds the parts has such a checker. -/
theorem ready (h : Installed m (cacheParts (some one))) : Ready m one where
  store := by
    have := h (bytesAt (checkerAt + 40) [if one.store then 1 else 0]) (by simp [cacheParts]) 0
      (by simp [bytesAt, Segment.image])
    rw [word, BitVec.add_zero] at this
    refine (readByte m _).trans ?_
    rw [show m (checkerAt + 40#64) = (if one.store then 1 else 0 : UInt8).toBitVec from this]
    cases one.store <;> rfl
  place := h.wordAt (by simp [cacheParts])
  salted := ⟨contextSegment_buffered (by rw [cacheSalt_length]; decide)
      (h (contextSegment seat.place (cacheSalt one.cache 0x45)) (by simp [cacheParts])),
    contextSegment_buffered (by rw [cacheSalt_length]; decide)
      (h (contextSegment (seat.place + 104) (cacheSalt one.cache 0x53)) (by simp [cacheParts]))⟩

end BtcLean.Impl.ISA.Core.CacheLoader
