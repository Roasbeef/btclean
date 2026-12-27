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

* `RunMemory.change`: the memory after a step that may move the vector of heights.
* `HeightVector.through`: the vector of heights after a step that is apart from it.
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
  /-- With only a coinbase the pointers are null. -/
  undoNone : o.count ≤ 1 → o.undo = 0#64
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

/-- The ranges of the view and of the function after a step that may move the first block `g` of the
function to `g'`. -/
private theorem handing_changed {S G gone : List (Word × Nat)} {g g' : Word × Nat} {v : Word}
    (h : HandingOver V S v coins F m spent F' (g :: G) heap)
    (step : Through H (V.room v) (F' ++ gone) T k heap out) (old : ∀ x ∈ gone, x = g)
    (same : Frozen p heap out) (grown : Spread H heap F' F'') (view : V.holds v coins' F'' out)
    (parts : ∀ q ∈ T, ∃ s ∈ S, Part q s) (mine : ∀ x ∈ g :: G, H.Owned heap x.1 x.2)
    (place : g' = g ∨ Unused H heap g' ∧ ∀ f ∈ F'', Apart f g') :
    HandingOver V S v coins' F m (spent + k) F'' (g' :: G) out where
  taken := h.taken
  off := h.off
  step := by
    refine h.step.join (F' := F' ++ g :: G) (T := S) (step.view (fun f mem => ⟨f, ?_, .refl⟩)
      fun q mem => ?_) h.grown fun q mem => .inl ⟨q, List.mem_append_right _ mem, .refl⟩
    · rcases List.mem_append.mp mem with mem | mem
      · exact List.mem_append_left _ mem
      · exact List.mem_append_right _ (old f mem ▸ .head _)
    · obtain ⟨s, inside, part⟩ := parts q mem
      exact ⟨s, List.mem_append_right _ inside, part⟩
  same := h.same.trans same
  grown := by
    intro x own out
    have now := outside_iff.mp (h.grown x own out)
    have own' := h.step.used x own out
    have next := outside_iff.mp (grown x own' (outside_iff.mpr fun f mem =>
      now f (List.mem_append_left _ mem)))
    refine outside_iff.mpr fun f mem => ?_
    rcases List.mem_append.mp mem with mem | mem
    · exact next f mem
    · rcases List.mem_cons.mp mem with rfl | mem
      · rcases place with rfl | ⟨new, _⟩
        · exact now _ (List.mem_append_right _ (.head _))
        · exact fun hit => new x hit own'
      · exact now f (List.mem_append_right _ (.tail _ mem))
  view := view
  gap := fun x mem f inside => by
    have before (x : Word × Nat) (mem : x ∈ g :: G) : Apart f x :=
      grown.apart (a := x.1) (n := x.2) (mine x mem) (h.gap x mem) f inside
    rcases List.mem_cons.mp mem with rfl | mem
    · rcases place with rfl | ⟨_, off⟩
      · exact before _ (.head _)
      · exact off f inside
    · exact before x (.tail _ mem)

/-- The memory after a step that leaves the header of the undo data alone. The step may have
returned the block of the heights, and the vector of heights has the length `n` now. -/
theorem RunMemory.change {gone : List (Word × Nat)} {b : Word} {room n : Nat}
    (h : RunMemory V r K F m coins spent F' o len heap)
    (step : Through H (V.room (r 14)) (F' ++ gone) T k heap out)
    (old : ∀ x ∈ gone, x = o.heightBlock) (same : Frozen p heap out)
    (grown : Spread H heap F' F'') (view : V.holds (r 14) coins' F'' out)
    (parts : ∀ q ∈ T, ∃ s ∈ connectStack r :: K, Part q s)
    (heads : ∀ q ∈ T, Apart q (r 2 - 2224#64, 24))
    (heights : HeightVector p H (r 2 - 2176#64) b room n out)
    (place : (b, 4 * room) = o.heightBlock ∨
      Unused H heap (b, 4 * room) ∧ ∀ f ∈ F'', Apart f (b, 4 * room)) :
    RunMemory V r K F m coins' (spent + k) F'' { o with heights := b, room := room } n out := by
  obtain ⟨apart, gaps⟩ := List.pairwise_cons.mp h.gaps
  have clear : ∀ g ∈ o.others, ∀ q ∈ (F' ++ gone) ++ T, Apart q g := fun g mem q hit => by
    rcases List.mem_append.mp hit with hit | hit
    · rcases List.mem_append.mp hit with hit | hit
      · exact h.over.gap g (.tail _ mem) q hit
      · exact old q hit ▸ apart g mem
    · obtain ⟨s, from_, part⟩ := parts q hit
      exact (h.over.away s from_ g (List.mem_append_right _ (.tail _ mem))).symm.mono part
  have own : H.Owned heap (connectStack r).1 (connectStack r).2 := h.over.mine _ (.head _)
  have undoPart : Part (r 2 - 2224#64, 24) (connectStack r) :=
    connectKept_part (r 2 - 2224#64, 24) (by simp [connectVaried])
  have used (g : Word × Nat) (mem : g ∈ o.others) : H.Owned out g.1 g.2 :=
    step.owned (h.mine g (.tail _ mem)) fun f hit => clear g mem f (List.mem_append_left _ hit)
  have lives {a : Word} {n : Nat} (mem : (a, n) ∈ o.others) (some : 0 < n) (nonzero : a ≠ 0#64)
      (live : H.block heap a n) : H.block out a n :=
    step.blocks a n some nonzero live (outside_apart (a := a) (n := n) (fun f hit =>
      clear _ mem f (List.mem_append_left _ hit)) (by rwa [Hits, BitVec.sub_self]))
  have undoMem : o.undoBlock ∈ o.others := .head _
  have dataMem : o.dataBlock ∈ o.others := .tail _ (.head _)
  have head : Copy heap out (r 2 - 2224#64) (r 2 - 2224#64) 24 :=
    step.copy (taken_part own undoPart) (List.forall_mem_append.mpr ⟨fun f mem => by
      rcases List.mem_append.mp mem with mem | mem
      · exact (h.over.away _ (.head _) f (List.mem_append_left _ mem)).mono_right undoPart
      · exact (h.over.away _ (.head _) f (List.mem_append_right _ (old f mem ▸
          .head _))).mono_right undoPart, heads⟩)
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
  refine ⟨handing_changed h.over step old same grown view parts h.mine place, ?_, ?_, h.some,
    h.undoOwn, fun more => ⟨(h.undoLive more).1, lives undoMem (by omega) (h.undoLive more).1
      (h.undoLive more).2⟩, h.undoNone, by rv_fact, by rv_fact, by rv_fact, h.undoFit, ?_,
        h.dataOwn,
    ⟨h.dataLive.1, lives dataMem (Nat.mul_pos (by decide) h.some) h.dataLive.1 h.dataLive.2⟩,
    h.dataFit, ?_, ?_, heights⟩
  · exact List.forall_mem_cons.mpr ⟨heights.block, used⟩
  · refine List.pairwise_cons.mpr ⟨fun g mem => ?_, gaps⟩
    rcases place with eq | ⟨new, _⟩
    · exact (show RunOwn.heightBlock { o with heights := b, room := room } = _ from eq) ▸
        apart g mem
    · exact new.apart (h.mine g (.tail _ mem))
  · exact h.undo.through step (taken_part (h.mine _ (.tail _ undoMem)) rowPart)
      (fun q mem => (clear _ undoMem q mem).mono_right rowPart) fun g mem =>
        clear g (RunOwn.mem_others.mpr (.inr (.inr (.inl mem))))
  · exact h.data.through step (taken_part (h.mine _ (.tail _ dataMem)) dataPart)
      (fun q mem => (clear _ dataMem q mem).mono_right dataPart) fun g mem =>
        clear g (RunOwn.mem_others.mpr (.inr (.inr (.inr mem))))
  · exact fun i lt => (step.copy (taken_part (h.mine _ (.tail _ dataMem)) freshPart) (fun q mem =>
      (clear _ dataMem q mem).mono_right freshPart) i lt).trans (h.fresh i lt)

/-- The vector of heights survives a step that is apart from it. -/
theorem HeightVector.through {R : Memory → Nat → Prop} {c a : Word} {cap n : Nat}
    (h : HeightVector p H c a cap n heap) (step : Through H R F T k heap out)
    (one : ∀ q ∈ F ++ T, Apart q (c, 24)) (two : ∀ f ∈ F, Apart f (a, 4 * cap)) :
    HeightVector p H c a cap n out := by
  obtain ⟨object, taken, first, last, edge, fit, small, array, live, gap⟩ := h
  have line : Copy heap out c c 24 := step.copy taken one
  exact ⟨object, step.owned taken fun f hit => one f (List.mem_append_left _ hit), by rv_fact,
    by rv_fact, by rv_fact, fit, small, array, live.imp id fun ⟨pos, nonzero, live⟩ =>
      ⟨pos, nonzero, step.blocks _ _ (by omega) nonzero live (outside_apart two (by
        rw [Hits, BitVec.sub_self]; exact Nat.mul_pos (by decide) pos))⟩, gap⟩

/-- The memory after a step that leaves the headers of the two vectors alone. -/
theorem RunMemory.step (h : RunMemory V r K F m coins spent F' o len heap)
    (step : Through H (V.room (r 14)) F' T k heap out) (same : Frozen p heap out)
    (grown : Spread H heap F' F'') (view : V.holds (r 14) coins' F'' out)
    (parts : ∀ q ∈ T, ∃ s ∈ connectStack r :: K, Part q s)
    (heads : ∀ q ∈ T, Apart q (r 2 - 2224#64, 24) ∧ Apart q (r 2 - 2176#64, 24)) :
    RunMemory V r K F m coins' (spent + k) F'' o len out := by
  have heightPart : Part (r 2 - 2176#64, 24) (connectStack r) :=
    connectKept_part (r 2 - 2176#64, 24) (by simp [connectVaried])
  exact h.change (gone := []) (by rwa [List.append_nil]) (by simp) same grown view parts
    (fun q mem => (heads q mem).1) (h.heights.through step (List.forall_mem_append.mpr
      ⟨fun f mem => (h.over.away _ (.head _) f (List.mem_append_left _ mem)).mono_right heightPart,
        fun q mem => (heads q mem).2⟩) fun f mem => h.over.gap _ (.head _) f mem) (.inl rfl)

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
