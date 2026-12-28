import BtcLean.Impl.ISA.BlockImages.CoreInitAMD64
import BtcLean.Impl.ISA.RV64.Chain.Scripts.Init.Frame
import BtcLean.Impl.ISA.X86.Chain.Hasher
import BtcLean.Impl.ISA.X86.Chain.Host
import BtcLean.Impl.ISA.X86.Chain.Scripts.InitSite

/-!
  # What `Init` has while it computes the hashes on x86-64

  Between the calls, `Init` keeps the transaction, the data object with the
  vector of spent outputs, and the outputs themselves. The calls write below
  the frame of `Init` and into the data object, so these facts survive them.

  Checked claims:
  * `InitFrame.across`: the facts survive the changes of a call.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.RV64.Chain (OutputsAt OutputsAt.across outputRanges TxAt TxFit part_slice)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs b : Word}
  {m heap : Memory} {r : Nat → Word} {tx : Tx} {coins : List Coin}
  {outs : List (List UInt8 × Word)}

/-- The parts of the memory that the computation of the hashes changes. -/
abbrev initWork (r : Nat → Word) : List (Word × Nat) := [(r 4 - 4416#64, 4344), (r 7, 264)]

/-- What `Init` has when it computes the hashes. The arguments are the registers
at its entry. -/
structure InitFrame (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs : Word)
    (r : Nat → Word) (b : Word) (tx : Tx) (coins : List Coin)
    (outs : List (List UInt8 × Word)) (m : Memory) : Prop where
  /-- The guard for the stack and the byte functions. -/
  host : Host p lib fs
  /-- The code of `Init`. -/
  codes : Linked p CoreInitAMD64.image m
  /-- The code of the hasher. -/
  hasher : Linked p hasherImage m
  /-- The library has the hasher. -/
  cover : lib.Covers (CoreSha.library p)
  /-- The stack. -/
  stack : Owned (reads p) (writes p) 16 (r 4 - 65544#64, 65544)
  /-- It is in use. -/
  stackTaken : H.Owned m (r 4 - 65544#64) 65552
  /-- The program may use the data object. -/
  data : Owned (reads p) (writes p) 8 (r 7, 296)
  /-- It is in use. -/
  dataTaken : H.Owned m (r 7) 296
  /-- The transaction. -/
  object : TxAt (user p) (r 6) tx m
  /-- Its sizes. -/
  fit : TxFit tx
  /-- The outputs are ready. -/
  ready : readLE m (r 7 + 288#64) 1 = 1#64
  /-- The vector in the object starts at `b`. -/
  first : readLE m (r 7 + 264#64) 8 = b
  /-- It has one record of 40 bytes for each input. -/
  last : readLE m (r 7 + 272#64) 8 = b + BitVec.ofNat 64 (40 * coins.length)
  /-- There is one coin for each input. -/
  count : coins.length = tx.body.inputs.val.length
  /-- The records have the scripts in blocks of their own. -/
  outputs : OutputsAt (user p) H b outs m
  /-- The scripts are the ones of the coins. -/
  scripts : outs.map Prod.fst = coins.map (·.output.scriptPubKey.code.val)
  /-- A record starts with the amount. -/
  amounts : ∀ j, ∀ lt : j < coins.length,
    readLE m (b + BitVec.ofNat 64 (40 * j)) 8 = coins[j].output.value.toBitVec
  /-- The stack, the object and the outputs are apart from each other. -/
  gaps : ((r 4 - 65544#64, 65552) :: (r 7, 296) :: outputRanges b outs).Pairwise Apart

/-- There are as many records as coins. -/
theorem InitFrame.records (h : InitFrame p lib H fs r b tx coins outs m) :
    outs.length = coins.length := by
  have := congrArg List.length h.scripts
  rwa [List.length_map, List.length_map] at this

/-- The changes of the computation change writable bytes only. -/
theorem InitFrame.fixed (h : InitFrame p lib H fs r b tx coins outs m)
    (changes : Changes (initWork r) m heap) : Frozen (user p) m heap := by
  refine RV64.Chain.changes_frozen (p := user p) changes fun g own => ?_
  have stack := h.stack
  have data := h.data
  simp only [List.mem_cons, List.not_mem_nil, or_false] at own
  rcases own with rfl | rfl
  · exact Owned.write (by region : Owned (reads p) (writes p) 8 (r 4 - 4416#64, 4344))
  · exact Owned.write (by region : Owned (reads p) (writes p) 8 (r 7, 264))

/-- The stack, the object and the spent outputs are apart from each other. -/
theorem InitFrame.apart (h : InitFrame p lib H fs r b tx coins outs m) :
    Apart (r 4 - 65544#64, 65552) (r 7, 296) ∧
      (∀ q ∈ outputRanges b outs, Apart (r 4 - 65544#64, 65552) q) ∧
        ∀ q ∈ outputRanges b outs, Apart (r 7, 296) q := by
  obtain ⟨stack, rest⟩ := List.pairwise_cons.mp h.gaps
  obtain ⟨data, -⟩ := List.pairwise_cons.mp rest
  exact ⟨stack _ (.head _), fun q mem => stack q (.tail _ mem), data⟩

/-- The facts survive the changes of the computation. -/
theorem InitFrame.across (h : InitFrame p lib H fs r b tx coins outs m)
    (changes : Changes (initWork r) m heap) :
    InitFrame p lib H fs r b tx coins outs heap := by
  have frozen := h.fixed changes
  obtain ⟨sd, so, do_⟩ := h.apart
  have own : ∀ g ∈ initWork r, H.Owned m g.1 g.2 := by
    intro g mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · have := h.stackTaken.field 61128 4344 (by omega)
      rwa [show r 4 - 65544#64 + BitVec.ofNat 64 61128 = r 4 - 4416#64 by
        rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.sub_eq_add_neg]
        rfl] at this
    · exact h.dataTaken.head 264 (by omega)
  have off : ∀ g ∈ initWork r, ∀ q ∈ outputRanges b outs, Apart g q := by
    intro g mem q inside
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact (so q inside).mono
        (show Part (r 4 - 4416#64, 4344) (r 4 - 65544#64, 65552) by region)
    · exact (do_ q inside).mono (show Part (r 7, 264) (r 7, 296) by region)
  have outputs := h.outputs.across changes own off
  have header : ∀ o : Nat, o + 8 ≤ 32 →
      readLE heap (r 7 + BitVec.ofNat 64 (264 + o)) 8 =
        readLE m (r 7 + BitVec.ofNat 64 (264 + o)) 8 := by
    intro o fit
    refine changes.read fun g mem => ?_
    have word : Part (r 7 + BitVec.ofNat 64 (264 + o), 8) (r 7, 296) := part_slice (by omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact ((sd.mono
        (show Part (r 4 - 4416#64, 4344) (r 4 - 65544#64, 65552) by region)).mono_right word).reads
    · refine Apart.reads (r := (r 7 + BitVec.ofNat 64 (264 + o), 8)) (Apart.symm ?_)
      exact Apart.behind _ (by rw [toNat_small (by omega)]; omega)
        (by rw [toNat_small (by omega)]; omega)
  have ready : readLE heap (r 7 + 288#64) 1 = readLE m (r 7 + 288#64) 1 := by
    refine changes.read fun g mem => ?_
    have byte : Part (r 7 + BitVec.ofNat 64 288, 1) (r 7, 296) := part_slice (by omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact ((sd.mono
        (show Part (r 4 - 4416#64, 4344) (r 4 - 65544#64, 65552) by region)).mono_right byte).reads
    · refine Apart.reads (r := (r 7 + BitVec.ofNat 64 288, 1)) (Apart.symm ?_)
      exact Apart.behind _ (by rw [toNat_small (by omega)]; omega)
        (by rw [toNat_small (by omega)]; omega)
  refine ⟨h.host, h.codes.frozen frozen, h.hasher.frozen frozen, h.cover, h.stack,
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

end BtcLean.Impl.ISA.X86.Chain
