import BtcLean.Impl.ISA.BlockImages.CoreInitRV64
import BtcLean.Impl.ISA.RV64.Chain.Constant
import BtcLean.Impl.ISA.RV64.Chain.Hasher
import BtcLean.Impl.ISA.RV64.Chain.Scripts.Init.SpentScripts
import BtcLean.Impl.ISA.RV64.Chain.Scripts.PreparesData

/-!
  # The memory of `Init` while it computes the hashes

  After the check of the sizes, `Init` has moved the vector of the spent outputs
  into the data object. From then on it changes its stack and the first 264
  bytes of the object only, so these facts stay true.

  Checked claims:
  * `InitFrame.across`: the facts survive changes of the stack and of the hashes.
  * `OutputsAt.across`: the spent outputs survive changes elsewhere.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.BlockImages hiding coreRV64InitDataBase
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell b : Word}
  {m heap : Memory} {r : Nat → Word} {tx : Tx} {coins : List Coin}
  {outs : List (List UInt8 × Word)} {rs : List (Word × Nat)}

/-- The spent outputs survive changes of bytes in use that are apart from them. -/
theorem OutputsAt.across (h : OutputsAt p H b outs m) (changes : Changes rs m heap)
    (own : ∀ g ∈ rs, H.Owned m g.1 g.2)
    (off : ∀ g ∈ rs, ∀ q ∈ outputRanges b outs, Apart g q) : OutputsAt p H b outs heap := by
  have same := Heap.same changes own
  have block : ∀ g ∈ rs, Apart g (b, 40 * outs.length) := fun g mem => off g mem _ (.head _)
  refine ⟨h.some, same.2.1 ▸ h.live, h.nonzero, h.own, h.small, fun j lt => ?_, h.valid, h.gaps⟩
  have row := h.rows j lt
  have count : 40 * outs.length ≤ largeLimit := h.small
  have field : ∀ o k : Nat, o + k ≤ 32 →
      readLE heap (b + BitVec.ofNat 64 (40 * j + 8) + BitVec.ofNat 64 o) k =
        readLE m (b + BitVec.ofNat 64 (40 * j + 8) + BitVec.ofNat 64 o) k := by
    intro o k fit
    refine changes.read fun g mem => ?_
    have object : Part (b + BitVec.ofNat 64 (40 * j + 8), 32) (b, 40 * outs.length) :=
      part_slice (by omega)
    exact (((block g mem).mono_right object).mono_right (part_slice fit)).reads
  have size : readLE heap (b + BitVec.ofNat 64 (40 * j + 8) + 28#64) 4 =
      readLE m (b + BitVec.ofNat 64 (40 * j + 8) + 28#64) 4 := field 28 4 (by omega)
  have pointer : readLE heap (b + BitVec.ofNat 64 (40 * j + 8)) 8 =
      readLE m (b + BitVec.ofNat 64 (40 * j + 8)) 8 := by
    have := field 0 8 (by omega)
    rwa [BitVec.add_zero] at this
  have text : Apart (b + BitVec.ofNat 64 (40 * j + 8), 32) (b + BitVec.ofNat 64 (40 * j + 8), 32) →
      True := fun _ => trivial
  refine ⟨size.trans row.size, ?_, row.wrap, ?_⟩
  · rcases row.place with inline | ⟨long, ptr, owned, live⟩
    · exact .inl inline
    · exact .inr ⟨long, pointer.trans ptr, owned, same.2.1 ▸ live⟩
  · refine spells_across row.same changes rfl fun g mem => ?_
    rcases row.place with ⟨inline, at_⟩ | ⟨long, -, -⟩
    · have part : Part (outs[j].2, outs[j].1.length) (b, 40 * outs.length) := by
        rw [at_]
        exact part_slice (by omega)
      exact ((block g mem).mono_right part).reads
    · have member : (outs[j].2, outs[j].1.length) ∈ outputRanges b outs := by
        refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_, List.getElem_mem lt, ?_⟩)
        rw [scriptBlock, ite_eq_right (by omega)]
        exact List.mem_singleton_self _
      exact (off g mem _ member).reads

/-- The parts of the memory that the computation of the hashes changes. -/
abbrev initWork (r : Nat → Word) : List (Word × Nat) := [(r 2 - 4416#64, 4320), (r 10, 264)]

/-- What `Init` has when it computes the hashes. The arguments are the registers
at its entry. -/
structure InitFrame (p : Permissions) (lib : Library) (H : Heap (Data p)) (r : Nat → Word)
    (cell b : Word) (tx : Tx) (coins : List Coin) (outs : List (List UInt8 × Word))
    (m : Memory) : Prop where
  /-- The guard for the stack and the byte functions. -/
  host : Host p lib cell m
  /-- The code of `Init`. -/
  codes : Linked p CoreInitRV64.image m
  /-- The code of the hasher. -/
  hasher : Linked p hasherImage m
  /-- The library has the hasher. -/
  cover : lib.Covers (CoreSha.library p)
  /-- The constants of the divisions. -/
  inverses : Inverses p m
  /-- The stack. -/
  stack : Owned p.readable p.writable 16 (r 2 - 65536#64, 65536)
  /-- It is in use. -/
  stackTaken : H.Owned m (r 2 - 65536#64) 65536
  /-- The program may use the data object. -/
  data : Owned p.readable p.writable 8 (r 10, 296)
  /-- It is in use. -/
  dataTaken : H.Owned m (r 10) 296
  /-- The transaction. -/
  object : TxAt p (r 11) tx m
  /-- Its sizes. -/
  fit : TxFit tx
  /-- The outputs are ready. -/
  ready : readLE m (r 10 + 288#64) 1 = 1#64
  /-- The vector in the object starts at `b`. -/
  first : readLE m (r 10 + 264#64) 8 = b
  /-- It has one record of 40 bytes for each input. -/
  last : readLE m (r 10 + 272#64) 8 = b + BitVec.ofNat 64 (40 * coins.length)
  /-- There is one coin for each input. -/
  count : coins.length = tx.body.inputs.val.length
  /-- The records have the scripts in blocks of their own. -/
  outputs : OutputsAt p H b outs m
  /-- The scripts are the ones of the coins. -/
  scripts : outs.map Prod.fst = coins.map (·.output.scriptPubKey.code.val)
  /-- A record starts with the amount. -/
  amounts : ∀ j, ∀ lt : j < coins.length,
    readLE m (b + BitVec.ofNat 64 (40 * j)) 8 = coins[j].output.value.toBitVec
  /-- The stack, the object and the outputs are apart from each other. -/
  gaps : ((r 2 - 65536#64, 65536) :: (r 10, 296) :: outputRanges b outs).Pairwise Apart

variable (h : InitFrame p lib H r cell b tx coins outs m)

/-- There are as many records as coins. -/
theorem InitFrame.records (h : InitFrame p lib H r cell b tx coins outs m) :
    outs.length = coins.length := by
  have := congrArg List.length h.scripts
  rwa [List.length_map, List.length_map] at this

/-- The changes of the computation change writable bytes only. -/
theorem InitFrame.fixed (h : InitFrame p lib H r cell b tx coins outs m)
    (changes : Changes (initWork r) m heap) : Frozen p m heap := by
  refine Frozen.changes changes fun g own => ?_
  have stack := h.stack
  have data := h.data
  simp only [List.mem_cons, List.not_mem_nil, or_false] at own
  rcases own with rfl | rfl
  · exact Owned.write (by region : Owned p.readable p.writable 16 (r 2 - 4416#64, 4320))
  · exact Owned.write (by region : Owned p.readable p.writable 8 (r 10, 264))

/-- The stack, the object and the spent outputs are apart from each other. -/
theorem InitFrame.apart (h : InitFrame p lib H r cell b tx coins outs m) :
    Apart (r 2 - 65536#64, 65536) (r 10, 296) ∧
      (∀ q ∈ outputRanges b outs, Apart (r 2 - 65536#64, 65536) q) ∧
        ∀ q ∈ outputRanges b outs, Apart (r 10, 296) q := by
  obtain ⟨stack, rest⟩ := List.pairwise_cons.mp h.gaps
  obtain ⟨data, -⟩ := List.pairwise_cons.mp rest
  exact ⟨stack _ (.head _), fun q mem => stack q (.tail _ mem), data⟩

/-- The facts survive the changes of the computation. -/
theorem InitFrame.across (h : InitFrame p lib H r cell b tx coins outs m)
    (changes : Changes (initWork r) m heap) :
    InitFrame p lib H r cell b tx coins outs heap := by
  have frozen := h.fixed changes
  obtain ⟨sd, so, do_⟩ := h.apart
  have own : ∀ g ∈ initWork r, H.Owned m g.1 g.2 := by
    intro g mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · have := h.stackTaken.field 61120 4320 (by omega)
      rwa [show r 2 - 65536#64 + BitVec.ofNat 64 61120 = r 2 - 4416#64 by
        rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.sub_eq_add_neg]
        rfl] at this
    · exact h.dataTaken.head 264 (by omega)
  have off : ∀ g ∈ initWork r, ∀ q ∈ outputRanges b outs, Apart g q := by
    intro g mem q inside
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact (so q inside).mono
        (show Part (r 2 - 4416#64, 4320) (r 2 - 65536#64, 65536) by region)
    · exact (do_ q inside).mono (show Part (r 10, 264) (r 10, 296) by region)
  have outputs := h.outputs.across changes own off
  have data := h.data
  have header : ∀ o : Nat, o + 8 ≤ 32 →
      readLE heap (r 10 + BitVec.ofNat 64 (264 + o)) 8 =
        readLE m (r 10 + BitVec.ofNat 64 (264 + o)) 8 := by
    intro o fit
    refine changes.read fun g mem => ?_
    have word : Part (r 10 + BitVec.ofNat 64 (264 + o), 8) (r 10, 296) := part_slice (by omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact ((sd.mono
        (show Part (r 2 - 4416#64, 4320) (r 2 - 65536#64, 65536) by region)).mono_right word).reads
    · refine Apart.reads (r := (r 10 + BitVec.ofNat 64 (264 + o), 8)) (Apart.symm ?_)
      exact Apart.behind _ (by rw [toNat_small (by omega)]; omega)
        (by rw [toNat_small (by omega)]; omega)
  have ready : readLE heap (r 10 + 288#64) 1 = readLE m (r 10 + 288#64) 1 := by
    refine changes.read fun g mem => ?_
    have byte : Part (r 10 + BitVec.ofNat 64 288, 1) (r 10, 296) := part_slice (by omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact ((sd.mono
        (show Part (r 2 - 4416#64, 4320) (r 2 - 65536#64, 65536) by region)).mono_right byte).reads
    · refine Apart.reads (r := (r 10 + BitVec.ofNat 64 288, 1)) (Apart.symm ?_)
      exact Apart.behind _ (by rw [toNat_small (by omega)]; omega)
        (by rw [toNat_small (by omega)]; omega)
  refine ⟨h.host.frozen frozen, h.codes.frozen frozen, h.hasher.frozen frozen, h.cover,
    h.inverses.frozen frozen, h.stack,
    fun i lt => (Heap.same changes own).1.symm ▸ h.stackTaken i lt, h.data,
    fun i lt => (Heap.same changes own).1.symm ▸ h.dataTaken i lt, h.object.frozen frozen, h.fit,
    ready.trans h.ready, (header 0 (by omega)).trans h.first, (header 8 (by omega)).trans h.last,
    h.count, outputs, h.scripts, fun j lt => ?_, h.gaps⟩
  refine (changes.read fun g mem => ?_).trans (h.amounts j lt)
  have count : 40 * outs.length ≤ largeLimit := h.outputs.small
  have records := h.records
  have word : Part (b + BitVec.ofNat 64 (40 * j), 8) (b, 40 * outs.length) :=
    part_slice (by omega)
  exact ((off g mem _ (.head _)).mono_right word).reads

end BtcLean.Impl.ISA.RV64.Chain
