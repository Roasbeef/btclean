import BtcLean.Impl.ISA.Core.CacheLoader
import BtcLean.Impl.ISA.Core.CacheTableFields
import BtcLean.Impl.ISA.Hiding

/-!
  # The table of a signature cache in one concrete memory

  The table has 524,288 entries, which take 16 MiB. It lies above everything
  that the callers of the cache read, and below the storage of the program. The
  object of the cache starts with the two salted contexts, which a caller reads.
  The rest of the object belongs to the table.

  Checked claims:
  * `layout`, `place`: the four ranges fit together and lie between 0x90000000
    and 0x20000000000.
  * `fieldsPut`, `soundPut`: a table that is put into another memory keeps its
    fields and its entries.
  * `exists_cells`: there is a table whose entries are all zero. A cache with
    this table is honest before it has seen a signature.
-/

namespace BtcLean.Impl.ISA.Core.CacheTableLoader

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core.CacheLoader (seat)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SignatureCache)
open ShaReply (argument)

variable {cells m : Memory} {x : Word} {P : List UInt8 → Prop}

/-- The place and the size of the table. -/
def table : CacheTable where
  place := seat.place
  slots := 0x100000000
  marks := 0x102000000
  epochs := 0x103000000
  size := 524288
  depth := 19

/-- Every byte of the table lies above the caller's data and below the storage
of the program. -/
theorem place (own : ¬Outside table.regions x) :
    0x90000000 ≤ x.toNat ∧ x.toNat < 0x20000000000 := by
  by_contra far
  refine own fun r mem => ?_
  simp only [CacheTable.regions, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl <;> simp only [table, seat] <;> bv_omega

/-- An address elsewhere. -/
theorem elsewhere (far : x.toNat < 0x90000000 ∨ 0x20000000000 ≤ x.toNat) :
    Outside table.regions x := by
  by_contra own
  have := place own
  omega

/-- The four ranges fit together. -/
theorem layout : table.Layout := by
  have apart {r s : Word × Nat} (gap : r.1.toNat + r.2 ≤ s.1.toNat ∧ s.1.toNat + s.2 ≤ 2 ^ 64 ∨
      s.1.toNat + s.2 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 2 ^ 64) : Apart r s := by
    intro x one two
    unfold Hits at one two
    rw [BitVec.toNat_sub] at one two
    omega
  exact {
    pos := by decide
    small := by decide
    even := by decide
    round := by decide
    slotsObject := apart (by decide)
    marksObject := apart (by decide)
    epochsObject := apart (by decide)
    slotsMarks := apart (by decide)
    slotsEpochs := apart (by decide) }

/-- A read inside the table. -/
private theorem read_table {a : Word} {n : Nat} {r : Word × Nat} (mem : r ∈ table.regions)
    (part : Part (a, n) r) :
    readLE (hide table.regions cells m) a n = readLE cells a n :=
  read_congr fun i lt => hide_inside fun out =>
    absurd (part _ (hits_offset (by omega))) (not_lt.mpr (out r mem))

/-- The fields of a table that is put into another memory. -/
theorem fieldsPut (h : table.Fields cells) : table.Fields (hide table.regions cells m) where
  slotsAt := (read_table (r := table.object) (by simp) (.offsets (by decide))).trans h.slotsAt
  sizeAt := (read_table (r := table.object) (by simp) (.offsets (by decide))).trans h.sizeAt
  marksAt := (read_table (r := table.object) (by simp) (.offsets (by decide))).trans h.marksAt
  epochsAt := (read_table (r := table.object) (by simp) (.offsets (by decide))).trans h.epochsAt
  depthAt := (read_table (r := table.object) (by simp) (.offsets (by decide))).trans h.depthAt

/-- Its entries. -/
theorem soundPut (h : table.Sound P cells) : table.Sound P (hide table.regions cells m) := by
  intro i lt
  have same : argument (hide table.regions cells m) (table.slot i) 32#64 =
      argument cells (table.slot i) 32#64 := by
    unfold argument
    congr 1
    funext j
    refine congrArg _ (hide_inside fun out => ?_)
    exact absurd (CacheTable.slot_part layout lt _ (hits_offset (n := 32) j.isLt))
      (not_lt.mpr (out table.slotRange (by simp)))
  rw [same]
  exact h i lt

/-- The fields of the object. -/
private def fieldParts : List Segment :=
  [.field (table.place + 208) table.slots, Legacy.field32 (table.place + 232) (word table.size),
    .field (table.place + 240) table.marks, .field (table.place + 248) table.epochs,
    .image (table.place + 296) #[19]]

/-- A table whose entries are all zero. -/
theorem exists_cells (cache : SignatureCache) (log : List UInt8 → Prop) :
    ∃ cells, table.Fields cells ∧ table.Sound (cache.Stores log) cells := by
  have order : Segment.ordered 0 fieldParts = true := by decide
  have held : Legacy.Installed (Segment.loadWith (fun _ => 0) fieldParts) fieldParts :=
    fun _ mem => Segment.installedWith order mem
  refine ⟨Segment.loadWith (fun _ => 0) fieldParts, ⟨held.wordAt (by simp [fieldParts]),
    (held.fourAt (v := word table.size) (by simp [fieldParts])).trans (by decide),
    held.wordAt (by simp [fieldParts]), held.wordAt (by simp [fieldParts]), ?_⟩, fun i lt => ?_⟩
  · have := held (.image (table.place + 296) #[19]) (by simp [fieldParts]) 0 (by decide)
    rw [word, BitVec.add_zero] at this
    exact (Btcd.RiscV.readByte _ _).trans (by
      rw [show Segment.loadWith (fun _ => 0) fieldParts (table.place + 296#64) = _ from this]
      decide)
  · refine .inl ?_
    have zero (j : Nat) (small : j < 32) :
        Segment.loadWith (fun _ => 0) fieldParts (table.slot i + word j) = 0 := by
      refine Segment.outsideWith fun s mem => ?_
      have few : i < 524288 := lt
      have place : (table.slot i + word j).toNat = 0x100000000 + 32 * i + j := by
        change ((0x100000000#64 : Word) + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 j).toNat = _
        rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          BitVec.toNat_ofNat]
        omega
      have low : ∀ s ∈ fieldParts, s.start.toNat + s.size ≤ 0x100000000 := by decide
      have := low s mem
      rw [BitVec.toNat_sub, place]
      omega
    unfold argument SignatureCache.zeroEntry
    refine List.ext_getElem (by simp) fun j one two => ?_
    rw [List.getElem_ofFn, List.getElem_replicate]
    exact congrArg UInt8.ofBitVec (zero j (by simpa using one))

end BtcLean.Impl.ISA.Core.CacheTableLoader
