import BtcLean.Impl.ISA.RV64.Chain.Coins.Moving
import BtcLean.Impl.ISA.RV64.Chain.Connect.HeightVector
import BtcLean.Impl.ISA.RV64.Chain.Connect.Places
import BtcLean.Impl.ISA.RV64.Chain.Connect.RunOwn
import BtcLean.Impl.ISA.RV64.Chain.HashWords

/-!
# The memory of `ConnectBlock` in the loop over the transactions

The function works with the coin view of its caller, with its stack, with ranges of the caller such
as the caches for scripts, and with its own blocks. The memory was `m` when the function was called.

Checked claims:

* `RunMemory.step`, `RunMemory.beside`: the memory after a step that may change the view, and after
  one that leaves it alone.
* `RunMemory.frame`: the parts of the frame that the loop needs keep their bytes during a call.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)} {V : CoinView p H} {r : Nat → Word}
  {K F F' F'' T : List (Word × Nat)} {coins coins' : UtxoSet} {o : RunOwn} {spent k len : Nat}
  {m heap out : Memory}

/-- The view stands for `coins`. The function has the blocks `o`, and the vector of heights has the
length `len`. The caller lets the function change the ranges `K`. -/
structure RunMemory (V : CoinView p H) (r : Nat → Word) (K F : List (Word × Nat)) (m : Memory)
    (coins : UtxoSet) (spent : Nat) (F' : List (Word × Nat)) (o : RunOwn) (len : Nat)
    (heap : Memory) : Prop where
  /-- The view and the ranges of the function. -/
  over : HandingOver V (connectStack r :: K) (r 14) coins F m spent F' o.ranges heap
  /-- The blocks are in use. -/
  mine : ∀ g ∈ o.ranges, H.Owned heap g.1 g.2
  /-- They are apart from each other. -/
  gaps : o.ranges.Pairwise Apart
  /-- There is a transaction. -/
  some : 0 < o.count
  /-- The program may write the undo data. -/
  undoOwn : Owned p.readable p.writable 8 o.undoBlock
  /-- The undo data has a block, unless there is only a coinbase. -/
  undoLive : 1 < o.count → o.undo ≠ 0#64 ∧ H.block heap o.undo (24 * (o.count - 1))
  /-- The start of the undo data. -/
  undoFirst : readLE heap (r 2 - 2224#64) 8 = o.undo
  /-- The end of its entries. -/
  undoLast : readLE heap (r 2 - 2216#64) 8 = o.undo + BitVec.ofNat 64 (24 * o.rows.length)
  /-- The end of its block. -/
  undoEdge : readLE heap (r 2 - 2208#64) 8 = o.undo + BitVec.ofNat 64 (24 * (o.count - 1))
  /-- The entries fit. -/
  undoFit : o.rows.length ≤ o.count - 1
  /-- The entries. -/
  undo : UndoRows p H o.undo o.rows heap
  /-- The program may write the data for the script checks. -/
  dataOwn : Owned p.readable p.writable 8 o.dataBlock
  /-- The data has a block. -/
  dataLive : o.data ≠ 0#64 ∧ H.block heap o.data (296 * o.count)
  /-- The objects fit. -/
  dataFit : o.spent.length ≤ o.count
  /-- The objects of the transactions so far. -/
  data : SpentRows p H o.data o.spent heap
  /-- The other objects are fresh. -/
  fresh : Zeros heap (o.data + BitVec.ofNat 64 (296 * o.spent.length))
    (296 * (o.count - o.spent.length))
  /-- The vector of heights. -/
  heights : HeightVector p H (r 2 - 2176#64) o.heights o.room len heap

/-- The memory after a step that leaves the headers of the two vectors alone. -/
theorem RunMemory.step (h : RunMemory V r K F m coins spent F' o len heap)
    (step : Through H (V.room (r 14)) F' T k heap out) (same : Frozen p heap out)
    (grown : Spread H heap F' F'') (view : V.holds (r 14) coins' F'' out)
    (parts : ∀ q ∈ T, ∃ s ∈ connectStack r :: K, Part q s)
    (heads : ∀ q ∈ T, Apart q (r 2 - 2224#64, 24) ∧ Apart q (r 2 - 2176#64, 24)) :
    RunMemory V r K F m coins' (spent + k) F'' o len out := by
  have clear : ∀ g ∈ o.ranges, ∀ q ∈ F' ++ T, Apart q g := fun g mem q hit => by
    rcases List.mem_append.mp hit with hit | hit
    · exact h.over.gap g mem q hit
    · obtain ⟨s, from_, part⟩ := parts q hit
      exact (h.over.away s from_ g (List.mem_append_right _ mem)).symm.mono part
  have own : H.Owned heap (connectStack r).1 (connectStack r).2 := h.over.mine _ (.head _)
  have undoPart : Part (r 2 - 2224#64, 24) (connectStack r) :=
    connectKept_part (r 2 - 2224#64, 24) (by simp [connectVaried])
  have heightPart : Part (r 2 - 2176#64, 24) (connectStack r) :=
    connectKept_part (r 2 - 2176#64, 24) (by simp [connectVaried])
  have away (f : Word × Nat) (mem : f ∈ F') : Apart f (connectStack r) :=
    h.over.away _ (.head _) f (List.mem_append_left _ mem)
  have used (g : Word × Nat) (mem : g ∈ o.ranges) : H.Owned out g.1 g.2 :=
    step.owned (h.mine g mem) fun f hit => clear g mem f (List.mem_append_left _ hit)
  have lives {a : Word} {n : Nat} (mem : (a, n) ∈ o.ranges) (some : 0 < n) (nonzero : a ≠ 0#64)
      (live : H.block heap a n) : H.block out a n :=
    step.blocks a n some nonzero live (outside_apart (a := a) (n := n) (fun f hit =>
      clear _ mem f (List.mem_append_left _ hit)) (by rwa [Hits, BitVec.sub_self]))
  have heightMem : o.heightBlock ∈ o.ranges := .head _
  have undoMem : o.undoBlock ∈ o.ranges := .tail _ (.head _)
  have dataMem : o.dataBlock ∈ o.ranges := .tail _ (.tail _ (.head _))
  have head : Copy heap out (r 2 - 2224#64) (r 2 - 2224#64) 24 :=
    step.copy (taken_part own undoPart) (List.forall_mem_append.mpr
      ⟨fun f mem => (away f mem).mono_right undoPart, fun q mem => (heads q mem).1⟩)
  have line : Copy heap out (r 2 - 2176#64) (r 2 - 2176#64) 24 :=
    step.copy (taken_part own heightPart) (List.forall_mem_append.mpr
      ⟨fun f mem => (away f mem).mono_right heightPart, fun q mem => (heads q mem).2⟩)
  have rowPart : Part (o.undo, 24 * o.rows.length) o.undoBlock :=
    .head (Nat.mul_le_mul_left _ h.undoFit)
  have dataPart : Part (o.data, 296 * o.spent.length) o.dataBlock :=
    .head (Nat.mul_le_mul_left _ h.dataFit)
  have freshPart : Part (o.data + BitVec.ofNat 64 (296 * o.spent.length),
      296 * (o.count - o.spent.length)) o.dataBlock := part_slice (by
    have := h.dataFit
    omega)
  have undoFirst := h.undoFirst
  have undoLast := h.undoLast
  have undoEdge := h.undoEdge
  have some := h.some
  refine ⟨?_, used, h.gaps, h.some, h.undoOwn, fun more => ⟨(h.undoLive more).1, lives undoMem
    (by omega) (h.undoLive more).1 (h.undoLive more).2⟩, by rv_fact, by rv_fact, by rv_fact,
    h.undoFit, ?_, h.dataOwn, ⟨h.dataLive.1, lives dataMem (by omega) h.dataLive.1 h.dataLive.2⟩,
    h.dataFit, ?_, ?_, ?_⟩
  · have := h.over.move (B := []) step same (by rwa [List.append_nil]) view (fun q mem => by
      obtain ⟨s, from_, part⟩ := parts q mem
      exact ⟨s, List.mem_append_right _ from_, part⟩) h.mine (by simp)
    rwa [List.append_nil] at this
  · exact h.undo.through step (taken_part (h.mine _ undoMem) rowPart)
      (fun q mem => (clear _ undoMem q mem).mono_right rowPart) fun g mem =>
        clear g (RunOwn.mem_ranges.mpr (.inr (.inr (.inr (.inl mem)))))
  · exact h.data.through step (taken_part (h.mine _ dataMem) dataPart)
      (fun q mem => (clear _ dataMem q mem).mono_right dataPart) fun g mem =>
        clear g (RunOwn.mem_ranges.mpr (.inr (.inr (.inr (.inr mem)))))
  · exact fun i lt => (step.copy (taken_part (h.mine _ dataMem) freshPart) (fun q mem =>
      (clear _ dataMem q mem).mono_right freshPart) i lt).trans (h.fresh i lt)
  · obtain ⟨object, taken, first, last, edge, fit, small, array, live, gap⟩ := h.heights
    exact ⟨object, step.owned taken fun f hit => (away f hit).mono_right heightPart, by rv_fact,
      by rv_fact, by rv_fact, fit, small, array, live.imp id fun ⟨pos, nonzero, live⟩ =>
        ⟨pos, nonzero, lives heightMem (by omega) nonzero live⟩, gap⟩

/-- A step that leaves the view alone. -/
theorem RunMemory.beside (h : RunMemory V r K F m coins spent F' o len heap)
    (step : Since H [] T k heap out) (same : Frozen p heap out)
    (parts : ∀ q ∈ T, ∃ s ∈ connectStack r :: K, Part q s)
    (heads : ∀ q ∈ T, Apart q (r 2 - 2224#64, 24) ∧ Apart q (r 2 - 2176#64, 24)) :
    RunMemory V r K F m coins (spent + k) F' o len out := by
  have clear : ∀ q ∈ [] ++ T, ∀ f ∈ F', Apart q f := fun q mem f inside => by
    obtain ⟨s, from_, part⟩ := parts q (by simpa using mem)
    exact ((h.over.away s from_ f (List.mem_append_left _ inside)).mono_right part).symm
  exact h.step (step.beside (V.room_after h.over.view step same (by simp) clear)) same .refl
    (V.after h.over.view step same (by simp) clear) parts heads

/-- The scratch parts of the stack and the ranges `K` are in the ranges of the function. -/
theorem scratch_inside (parts : ∀ q ∈ T, (∃ z ∈ connectScratch r, Part q z) ∨ ∃ z ∈ K, Part q z) :
    ∀ q ∈ T, ∃ s ∈ connectStack r :: K, Part q s := fun q mem => by
  rcases parts q mem with ⟨z, scratch, part⟩ | ⟨z, scratch, part⟩
  · exact ⟨_, .head _, part.trans (connectScratch_part z scratch)⟩
  · exact ⟨z, .tail _ scratch, part⟩

/-- They are apart from the other parts of the frame. -/
theorem scratch_apart (off : ∀ q ∈ K, Apart q (connectStack r))
    (parts : ∀ q ∈ T, (∃ z ∈ connectScratch r, Part q z) ∨ ∃ z ∈ K, Part q z) :
    ∀ q ∈ T, ∀ f ∈ connectFixed r ++ connectVaried r, Apart q f := fun q mem f inside => by
  rcases parts q mem with ⟨z, scratch, part⟩ | ⟨z, scratch, part⟩
  · exact (connectScratch_apart z scratch f inside).mono part
  · exact ((off z scratch).mono part).mono_right (connectKept_part f inside)

/-- A call uses parts of the stack that the loop does not need, and the ranges `K`. Then the other
parts of the frame keep their bytes. -/
theorem RunMemory.frame (h : RunMemory V r K F m coins spent F' o len heap)
    (step : Through H (V.room (r 14)) F' T k heap out)
    (off : ∀ q ∈ T, ∀ f ∈ connectFixed r ++ connectVaried r, Apart q f) :
    ∀ q ∈ connectFixed r ++ connectVaried r, Copy heap out q.1 q.1 q.2 := fun q mem => by
  have part := connectKept_part q mem
  refine step.copy (taken_part (h.over.mine _ (.head _)) part) fun t hit => ?_
  rcases List.mem_append.mp hit with hit | hit
  · exact (h.over.away _ (.head _) t (List.mem_append_left _ hit)).mono_right part
  · exact off t hit q mem

end BtcLean.Impl.ISA.RV64.Chain
