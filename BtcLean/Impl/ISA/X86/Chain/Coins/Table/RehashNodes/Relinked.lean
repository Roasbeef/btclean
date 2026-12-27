import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.RehashNodes.Relinked
import BtcLean.Impl.ISA.RV64.WideFixed
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.RehashNodes.Relinking
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.RehashNodes.Slots

/-!
# The table of a coin cache after the old array has gone on x86-64

Checked claims:

* `Relinking.released`: the new table survives the step that gives the old array back.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (ArrayPool CacheAt CacheShape Entry Origin RowAt Since arrayCell
  arrayCost copy_slice fixed_copy keeps_copy keeps_fewer poolParts slotIn table_slice taken_part
  workOf)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The entries `es` are in the new table, and the old array is gone. -/
structure Relinked (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs v : Word)
    (s : CacheShape) (b : Word) (n : Nat) (name : Word → OutPoint) (r : Nat → Word) (m : Memory)
    (es : List Entry) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The setting of the program. -/
  setting : CoinSetting p lib H fs heap
  /-- The table. -/
  u3 : u 3 = v + 368#64
  /-- The stack pointer. -/
  u4 : u 4 = r 4 - 88#64
  /-- The direction flag. -/
  df : Forward u
  /-- The frame. -/
  slots : RehashSlots fs r m heap
  /-- What has changed. -/
  since : Since H s.large ((r 4 - 4248#64, 4248) :: (workOf v s ++ s.small)) (arrayCost n) m heap
  /-- Every entry is in the table. -/
  perm : es.Perm s.entries
  /-- The program may use the array. -/
  own : Owned (reads p) (writes p) 8 (b, 8 * n)
  /-- Its memory is new. -/
  origin : Origin H s m (b, 8 * n)
  /-- The pool. -/
  pooled : ArrayPool (user p) H s n b
    (arrayCell n b ++ (s.entries.map Entry.range ++ s.extra)) m heap
  /-- The table. -/
  row : RowAt heap b (v + 408#64) n (slotIn s n name) (es.map Entry.node)
  /-- The number of buckets. -/
  u5 : u 5 = BitVec.ofNat 64 n
  /-- The array. -/
  u12 : u 12 = b

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {v b fs : Word}
  {s : CacheShape} {n : Nat} {name : Word → OutPoint} {r u w : Nat → Word} {m heap out : Memory}
  {es : List Entry} {T : List (Word × Nat)}

/-- What the release of the old array may change. -/
def ReleaseRange (s : CacheShape) (r : Nat → Word) (q : Word × Nat) : Prop :=
  Part q (r 4 - 4200#64, 4112) ∨ (∃ c ∈ s.small, Part q c) ∨ Part q (s.pool, 200)

/-- These ranges are apart from the frame, from the new table and from its links. -/
theorem Relinking.release_off (site : CacheRehashSite p lib H v s n fs r m)
    (now : Relinking p lib H fs v s b n name r m es [] u heap) {q : Word × Nat}
    (range : ReleaseRange s r q ∨ q ∈ s.large) : Apart q (r 4 - 88#64, 96) ∧ Apart q (b, 8 * n) ∧
      ∀ y ∈ (v + 408#64) :: s.nodes, Apart q (y, 8) := by
  have stack := site.stack
  have object : Owned (reads p) (writes p) 8 (v, 456) := site.cache.object
  have pooled := site.cache.pooled
  have origin : Origin H s m (b, 8 * n) := now.origin
  have low : Part (r 4 - 4200#64, 4112) (r 4 - 4248#64, 4256) := by region
  have frame : Part (r 4 - 88#64, 96) (r 4 - 4248#64, 4256) := by region
  have front : Part (v + 408#64, 8) (v, 456) := by region
  have head (e : Entry) : Part (e.node, 8) e.range := .head (by omega)
  have array : Apart (s.pool, 200) (b, 8 * n) := by
    obtain ⟨⟨_, _, _, _, now, -, far⟩, -⟩ := now.holds.pooled pooled
    by_cases few : n ≤ 18
    · exact now.beside (.tail _ (List.mem_append_right _ (List.mem_append_left _ (by
        simp [arrayCell, few])))) _ (.head _)
    · exact far (by omega) _ (.head _)
  rcases range with (part | ⟨c, mem, part⟩ | part) | mem
  · have gap : Apart (r 4 - 4200#64, 4112) (r 4 - 88#64, 96) := by region
    refine ⟨gap.mono part, ((origin.apart (q := (r 4 - 4248#64, 4256)) site.stackTaken fun w mem =>
      site.work_off w (.tail _ (List.mem_append_left _ mem))).mono_right low).symm.mono part, ?_⟩
    intro y mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact (((site.off _ (.head _)).mono low).mono_right front).mono part
    · obtain ⟨e, at_, rfl⟩ := List.mem_map.mp mem
      exact (((site.cache.node_off at_ site.off).mono low).mono_right (head e)).mono part
  · have cell : c ∈ s.cells := List.mem_append_left _ mem
    have lone : c ∈ s.small ++ s.extra := List.mem_append_left _ mem
    refine ⟨((pooled.off (CacheShape.cell_mem cell) site.pool_off).mono frame).symm.mono part, ?_,
      fun y at_ => ?_⟩
    · exact (origin.apart (pooled.cell (CacheShape.cell_mem cell)).2 fun w at_ =>
        ((pooled.idle at_).2.1 c cell).symm).symm.mono part
    · rcases List.mem_cons.mp at_ with rfl | at_
      · exact ((site.cache.cell_off (CacheShape.cell_mem cell)).mono front).symm.mono part
      · obtain ⟨e, member, rfl⟩ := List.mem_map.mp at_
        exact ((site.cache.lone_apart lone member).mono part).mono_right (head e)
  · refine ⟨((site.pool_off _ (.head _)).mono frame).symm.mono part, array.mono part,
      fun y at_ => ?_⟩
    rcases List.mem_cons.mp at_ with rfl | at_
    · exact ((site.cache.pool_off _ (.head _)).mono
        (table_slice (o := 408) (by omega))).symm.mono part
    · obtain ⟨e, member, rfl⟩ := List.mem_map.mp at_
      exact ((pooled.beside (CacheShape.range_mem member) _ (.head _)).mono part).mono_right
        (head e)
  · have inside : q ∈ s.ranges v :=
      .tail _ (List.mem_append_right _ (List.mem_append_left _ mem))
    have outer : ∀ f ∈ poolParts s.pool s.links s.chunks, Apart q f := fun f at_ =>
      site.cache.large_off mem f (.tail _ (List.mem_append_left _ at_))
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
theorem Relinking.released (site : CacheRehashSite p lib H v s n fs r m)
    (now : Relinking p lib H fs v s b n name r m es [] u heap) (still : Frozen (user p) heap out)
    (step : Since H s.large T 0 heap out) (range : ∀ q ∈ T, ReleaseRange s r q)
    (pool : ArrayPool (user p) H s n b
      (arrayCell n b ++ (s.entries.map Entry.range ++ s.extra)) m out)
    (kept : Keeps [3, 4, 5, 12] w u) (df : Forward w) :
    Relinked p lib H fs v s b n name r m es w out := by
  have stack := site.stack
  have frame : Part (r 4 - 88#64, 96) (r 4 - 4248#64, 4256) := by region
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
  have words := same _ 96 (since.owned (taken_part site.stackTaken frame))
    fun q mem => (off q mem).1
  have guard := fixed_copy (p := user p) still now.frame.setting.host.guardFixed
  have slot (k : Nat) (a : Word) (eq : r 4 - 88#64 + BitVec.ofNat 64 k = a) (fit : k + 8 ≤ 96) :
      readLE out a 8 = readLE heap a 8 :=
    eq ▸ read_copied (copy_slice words (o := k) (k := 8) fit)
  have slots : RehashSlots fs r m out :=
    ⟨(slot 88 _ (by bv_omega) (by omega)).trans now.frame.back,
      (slot 80 _ (by bv_omega) (by omega)).trans now.frame.s15,
      (slot 72 _ (by bv_omega) (by omega)).trans now.frame.s14,
      (slot 64 _ (by bv_omega) (by omega)).trans now.frame.s13,
      (slot 56 _ (by bv_omega) (by omega)).trans now.frame.s12,
      (slot 48 _ (by bv_omega) (by omega)).trans now.frame.s5,
      (slot 40 _ (by bv_omega) (by omega)).trans now.frame.s3,
      ((slot 24 _ (by bv_omega) (by omega)).trans now.frame.sg).trans (read_copied guard).symm⟩
  have before : Since H s.large ((r 4 - 4248#64, 4248) :: (workOf v s ++ s.small)) (arrayCost n)
      m out := by
    refine (since.parts (T := (r 4 - 4248#64, 4248) :: (workOf v s ++ s.small)) ?_).before step
      fun q mem => ?_
    · exact List.forall_mem_cons.mpr ⟨⟨_, .head _, .refl⟩, fun q mem =>
        ⟨q, .tail _ (List.mem_append_left _ mem), .refl⟩⟩
    · rcases range q mem with part | ⟨c, inside, part⟩ | part
      · exact ⟨_, .head _, part.trans (show Part (r 4 - 4200#64, 4112) (r 4 - 4248#64, 4248) by
          region)⟩
      · exact ⟨c, .tail _ (List.mem_append_right _ inside), part⟩
      · exact ⟨_, .tail _ (List.mem_append_left _ (.tail _ (List.mem_append_left _ (.head _)))),
          part⟩
  exact ⟨now.frame.setting.frozen still, (kept 3 (by decide)).trans now.frame.u3,
    (kept 4 (by decide)).trans now.frame.u4, df, slots, before, order, now.holds.1, now.origin,
    pool, now.row.copied (links _ (.head _)) (fun y mem => links y (.tail _
      ((order.map Entry.node).mem_iff.mp mem)))
      (same b _ now.holds.2.1 fun q mem => (off q mem).2.1) fun y _ =>
        Nat.mod_lt _ (now.zone site).some, (kept 5 (by decide)).trans now.u5,
    (kept 12 (by decide)).trans now.u12⟩

end BtcLean.Impl.ISA.X86.Chain
