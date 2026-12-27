import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheKept
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.FrameHeld
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.RehashNodes.Relinking

/-!
# The table of a coin cache after the old array has gone

Checked claims:

* `ArrayHolds.pooled`: the pool after the request for the new array, in one form for a small and
  for a large array.
* `Relinking.released`: the new table survives the step that gives the old array back.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

/-- The cell of a small array. -/
def arrayCell (n : Nat) (b : Word) : List (Word × Nat) := if n ≤ 18 then [(b, 8 * n)] else []

/-- The pool with the cells `cells`, and the block of a large array. -/
def ArrayPool (p : Permissions) (H : Heap (Data p)) (s : CacheShape) (n : Nat) (b : Word)
    (cells : List (Word × Nat)) (m heap : Memory) : Prop :=
  (∃ free' rest' links' chunks', PoolAt p H s.pool cells free' rest' links' chunks' heap ∧
    Spread H m (poolParts s.pool s.links s.chunks) (poolParts s.pool links' chunks') ∧
    (18 < n → ∀ f ∈ poolParts s.pool links' chunks', Apart f (b, 8 * n))) ∧
  (18 < n → H.block heap b (8 * n) ∧ b ≠ 0#64 ∧ Unused H m (b, 8 * n))

/-- The entries `es` are in the new table, and the old array is gone. -/
structure Relinked (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell v : Word)
    (s : CacheShape) (b : Word) (n : Nat) (name : Word → OutPoint) (r : Nat → Word) (m : Memory)
    (es : List Entry) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The frame. -/
  held : FrameHeld p lib H cell 96 88 [(8, 1), (16, 8), (24, 9), (32, 18), (40, 19), (48, 20),
    (56, 21), (64, 22), (72, 23), (80, 24)] [3, 4, 25, 26, 27] r u heap
  /-- What has changed. -/
  since : Since H s.large ((r 2 - 4256#64, 4256) :: (workOf v s ++ s.small)) (arrayCost n) m heap
  /-- Every entry is in the table. -/
  perm : es.Perm s.entries
  /-- The program may use the array. -/
  own : Owned p.readable p.writable 8 (b, 8 * n)
  /-- Its memory is new. -/
  origin : Origin H s m (b, 8 * n)
  /-- The pool. -/
  pooled : ArrayPool p H s n b (arrayCell n b ++ (s.entries.map Entry.range ++ s.extra)) m heap
  /-- The table. -/
  row : RowAt heap b (v + 408#64) n (slotIn s n name) (es.map Entry.node)
  /-- The table object. -/
  u18 : u 18 = v + 368#64
  /-- The array. -/
  u19 : u 19 = b
  /-- The number of buckets. -/
  u20 : u 20 = BitVec.ofNat 64 n
  /-- The guard. -/
  u23 : u 23 = cell

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {v b cell : Word}
  {s : CacheShape} {n : Nat} {name : Word → OutPoint} {r u w : Nat → Word} {m heap out : Memory}
  {es : List Entry} {T : List (Word × Nat)}

/-- The pool after the request for the new array. -/
theorem ArrayHolds.pooled (h : ArrayHolds p H s.pool s.cells s.free s.rest s.links s.chunks n m b
    heap) (old : PoolAt p H s.pool s.cells s.free s.rest s.links s.chunks m) :
    ArrayPool p H s n b (arrayCell n b ++ s.cells) m heap := by
  obtain ⟨-, -, -, place⟩ := h
  unfold arrayCell
  rcases place with ⟨few, free', rest', links', chunks', now, spread⟩ | ⟨many, now, live, some, new⟩
  · rw [ite_eq_left few]
    exact ⟨⟨free', rest', links', chunks', now, spread, fun many => by omega⟩, fun many => by omega⟩
  · rw [ite_eq_right (by omega)]
    refine ⟨⟨_, _, _, _, now, .refl, fun _ f mem => (new.apart ?_).symm⟩, fun _ =>
      ⟨live, some, new⟩⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · exact old.taken
    · exact H.inside _ _ _ (old.blocks f mem).2.1

/-- What the release of the old array may change. -/
def ReleaseRange (s : CacheShape) (r : Nat → Word) (q : Word × Nat) : Prop :=
  q = (r 2 - 4192#64, 4096) ∨ (∃ c ∈ s.small, Part q c) ∨ Part q (s.pool, 200)

/-- These ranges are apart from the frame, from the new table and from its links. -/
theorem Relinking.release_off (site : CacheRehashSite p lib H v s n cell r m)
    (now : Relinking p lib H cell v s b n name r m es [] u heap) {q : Word × Nat}
    (range : ReleaseRange s r q ∨ q ∈ s.large) : Apart q (r 2 - 96#64, 96) ∧ Apart q (b, 8 * n) ∧
      ∀ y ∈ (v + 408#64) :: s.nodes, Apart q (y, 8) := by
  have stack := site.stack
  have object := site.cache.object
  have pooled := site.cache.pooled
  have origin := now.origin
  have low : Part (r 2 - 4192#64, 4096) (r 2 - 4256#64, 4256) := by region
  have frame : Part (r 2 - 96#64, 96) (r 2 - 4256#64, 4256) := by region
  have front : Part (v + 408#64, 8) (v, 456) := by region
  have head (e : Entry) : Part (e.node, 8) e.range := .head (by omega)
  have idle : (s.pool, 200) ∈ poolIdle s.pool s.free s.rest s.links := .head _
  have array : Apart (s.pool, 200) (b, 8 * n) := by
    obtain ⟨⟨_, _, _, _, now, -, far⟩, -⟩ := now.holds.pooled pooled
    by_cases few : n ≤ 18
    · exact now.beside (.tail _ (List.mem_append_right _ (List.mem_append_left _ (by
        simp [arrayCell, few])))) _ (.head _)
    · exact far (by omega) _ (.head _)
  rcases range with (rfl | ⟨c, mem, part⟩ | part) | mem
  · refine ⟨by region, ((origin.apart (q := (r 2 - 4256#64, 4256)) site.stackTaken fun w mem =>
      site.work_off w (.tail _ (List.mem_append_left _ mem))).mono_right low).symm, ?_⟩
    intro y mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ((site.off _ (.head _)).mono low).mono_right front
    · obtain ⟨e, at_, rfl⟩ := List.mem_map.mp mem
      exact ((site.cache.node_off at_ site.off).mono low).mono_right (head e)
  · have cell : c ∈ s.cells := List.mem_append_left _ mem
    have lone : c ∈ s.small ++ s.extra := List.mem_append_left _ mem
    refine ⟨((pooled.off (CacheShape.cell_mem cell) site.pool_off).mono frame).symm.mono part, ?_,
      fun y at_ => ?_⟩
    · exact (origin.apart (pooled.cell (CacheShape.cell_mem cell)).2 fun w at_ =>
        ((pooled.idle at_).2.1 c cell).symm).symm.mono part
    · rcases List.mem_cons.mp at_ with rfl | at_
      · exact ((pooled.off (CacheShape.cell_mem cell) site.cache.pool_off).mono
          front).symm.mono part
      · obtain ⟨e, member, rfl⟩ := List.mem_map.mp at_
        exact ((site.cache.lone_apart lone member).mono part).mono_right (head e)
  · refine ⟨((site.pool_off _ (.head _)).mono frame).symm.mono part, array.mono part,
      fun y at_ => ?_⟩
    rcases List.mem_cons.mp at_ with rfl | at_
    · exact ((site.cache.pool_off _ (.head _)).mono front).symm.mono part
    · obtain ⟨e, member, rfl⟩ := List.mem_map.mp at_
      exact ((pooled.beside (CacheShape.range_mem member) _ (.head _)).mono part).mono_right
        (head e)
  · have inside : q ∈ s.ranges v :=
      .tail _ (List.mem_append_right _ (List.mem_append_left _ mem))
    have outer : ∀ f ∈ poolParts s.pool s.links s.chunks, Apart q f := fun f at_ => by
      have apart := (List.pairwise_append.mp (List.pairwise_cons.mp site.cache.apart).2).2.2
      exact (apart f at_ q (List.mem_append_left _ mem)).symm
    have taken : H.Owned m q.1 q.2 := by
      have := site.cache.array_taken
      unfold CacheShape.large at mem
      split at mem
      · rwa [List.mem_singleton.mp mem]
      · simp at mem
    refine ⟨((site.off q inside).mono frame).symm, (origin.apart taken fun w at_ =>
      ((pooled.idle at_).2.2 q outer).symm).symm, fun y at_ => ?_⟩
    rcases List.mem_cons.mp at_ with rfl | at_
    · exact ((site.cache.object_off q (List.mem_append_right _ (List.mem_append_left _
        mem))).mono front).symm
    · obtain ⟨e, member, rfl⟩ := List.mem_map.mp at_
      exact (pooled.off (CacheShape.range_mem member) outer).mono_right (head e)

/-- The new table survives the step that gives the old array back. -/
theorem Relinking.released (site : CacheRehashSite p lib H v s n cell r m)
    (now : Relinking p lib H cell v s b n name r m es [] u heap) (still : Frozen p heap out)
    (step : Since H s.large T 0 heap out) (range : ∀ q ∈ T, ReleaseRange s r q)
    (pool : ArrayPool p H s n b (arrayCell n b ++ (s.entries.map Entry.range ++ s.extra)) m out)
    (top : w 2 = u 2) (kept : Keeps relinkSaved w u) :
    Relinked p lib H cell v s b n name r m es w out := by
  have stack := site.stack
  have frame : Part (r 2 - 96#64, 96) (r 2 - 4256#64, 4256) := by region
  have low : Part (r 2 - 4192#64, 4096) (r 2 - 4256#64, 4256) := by region
  have since := now.frame.since
  have off (q : Word × Nat) (mem : q ∈ s.large ++ T) := now.release_off site (q := q)
    ((List.mem_append.mp mem).elim .inr fun mem => .inl (range q mem))
  have same (a : Word) (k : Nat) (own : H.Owned heap a k)
      (gap : ∀ q ∈ s.large ++ T, Apart q (a, k)) : Copy heap out a a k :=
    keeps_copy step.keeps own gap
  have links (y : Word) (mem : y ∈ (v + 408#64) :: s.nodes) : Copy heap out y y 8 := by
    refine same y 8 (since.owned ?_) fun q inside => (off q inside).2.2 y mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact site.cache.work_taken _ (.head _)
    · obtain ⟨e, at_, rfl⟩ := List.mem_map.mp mem
      exact site.cache.work_taken _ (.tail _ (List.mem_append_right _
        (List.mem_map.mpr ⟨e, at_, rfl⟩)))
  have order : es.Perm s.entries := by simpa using now.perm
  refine ⟨now.frame.held.after still (same _ 96 (since.owned (taken_part site.stackTaken frame))
    fun q mem => (off q mem).1) top (keeps_fewer kept (by decide)), ?_, order, now.holds.1,
    now.origin, pool, now.row.copied (links _ (.head _)) (fun y mem => links y (.tail _ ?_))
      (same b _ now.holds.2.1 fun q mem => (off q mem).2.1) fun y _ =>
        Nat.mod_lt _ (now.zone site).some, (kept 18 (by decide)).trans now.u18,
    (kept 19 (by decide)).trans now.u19, (kept 20 (by decide)).trans now.u20,
    (kept 23 (by decide)).trans now.u23⟩
  · refine (since.parts (T := (r 2 - 4256#64, 4256) :: (workOf v s ++ s.small)) ?_).before step
      fun q mem => ?_
    · exact List.forall_mem_cons.mpr ⟨⟨_, .head _, .refl⟩, fun q mem =>
        ⟨q, .tail _ (List.mem_append_left _ mem), .refl⟩⟩
    · rcases range q mem with rfl | ⟨c, inside, part⟩ | part
      · exact ⟨_, .head _, low⟩
      · exact ⟨c, .tail _ (List.mem_append_right _ inside), part⟩
      · exact ⟨_, .tail _ (List.mem_append_left _ (.tail _ (List.mem_append_left _ (.head _)))),
          part⟩
  · exact (order.map Entry.node).mem_iff.mp mem

end BtcLean.Impl.ISA.RV64.Chain
