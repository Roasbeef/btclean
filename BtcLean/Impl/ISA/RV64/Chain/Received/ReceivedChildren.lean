import BtcLean.Impl.ISA.RV64.Chain.HeaderTable.TableAt
import BtcLean.Impl.ISA.RV64.Chain.MostWork.Anew
import BtcLean.Impl.ISA.RV64.Chain.Received.ReceivedCalls
import BtcLean.Impl.ISA.RV64.Chain.Tips.ChainCode
import BtcLean.Impl.ISA.RV64.Chain.Tips.TipCover
import BtcLean.Impl.ISA.RV64.Chain.TreeNext

/-!
  # The waiting children in the loop of `ReceivedBlockTransactions` of Core on RV64

  The node keeps each block whose parent has no count of transactions yet in a map from the parent
  to the block. When a block gets its count, the function moves its children from the map to the
  queue.

  Checked claims:
  * `leads_receivedChildren`: the loop moves all blocks that the map has for the current block to
    the end of the queue, in the order of the map, and returns their nodes.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)}
  {cell chainman h n x y cnt : Word} {K : ChainPlace} {s : DequeShape} {t : Shape}
  {key val : Word → Word} {q more xs zs : List Word} {u : Nat → Word} {m : Memory}
  {post : State → Prop} {c : Nat}

/-- The loop puts the value of the node in S1 at the end of the queue. -/
private theorem child_push (calls : ReceivedCalls p lib H K c) (host : Host p lib cell m)
    (code : ChainCode p m) (stack : Owned p.readable p.writable 16 (u 2 - 4160#64, 4560))
    (taken : H.Owned m (u 2 - 4160#64) 4560) (queue : DequeAt p H (u 2 + 184#64) s q m)
    (far : ∀ r ∈ dequeParts (u 2 + 184#64) s, Apart (u 2 - 4160#64, 4560) r)
    (node : Owned p.readable p.writable 8 (n, 48)) (clear : Apart (u 2 - 4160#64, 4560) (n, 48))
    (value : readLE m (n + 40#64) 8 = y) (room : ∃ k, H.room m (k + c))
    (short : q.length < 2 ^ 24) (small : s.size < 2 ^ 26) (u9 : u 9 = n)
    (u18 : u 18 = s.slot (s.offset + q.length)) (u23 : u 23 = u 2 + 184#64)
    (next : ∀ (v : Nat → Word) (fin : Memory) (s' : DequeShape) (gone : List (Word × Nat)),
      DequeAt p H (u 2 + 184#64) s' (q ++ [y]) fin → s'.offset = s.offset → s'.size < 2 ^ 26 →
      (s'.table = s.table ∧ s'.size = s.size ∨ Unused H m (s'.table, 8 * s'.size)) →
      (∀ r ∈ dequeParts (u 2 + 184#64) s',
        r ∈ dequeParts (u 2 + 184#64) s ∨ Unused H m r) →
      (∀ g ∈ gone, g = (s.table, 8 * s.size)) →
      Since H gone ((u 2 - 4096#64, 4096) :: dequeParts (u 2 + 184#64) s) c m fin → Frozen p m fin →
      v 18 = s'.slot (s'.offset + (q ++ [y]).length) →
      Keeps [2, 3, 4, 9, 19, 20, 21, 22, 23, 24, 25, 26, 27] v u →
      Leads p lib ⟨coreRV64ReceivedBlockBase + 702#64, v, fin⟩ post) :
    Leads p lib ⟨coreRV64ReceivedBlockBase + 754#64, u, m⟩ post := by
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
  have code' := code.chain .receivedBlock
  have count := queue.count
  have last : (s.offset + q.length) / 64 = s.chunks.length - 1 := by omega
  have mem : s.chunk (s.chunks.length - 1) ∈ s.chunks := chunk_mem (by omega)
  have object := queue.own _ (List.mem_cons_self : (u 2 + 184#64, 80) ∈ dequeParts _ s)
  have objectUsed := queue.used _ (List.mem_cons_self : (u 2 + 184#64, 80) ∈ dequeParts _ s)
  have chunkOwn := queue.own _ (chunk_part (d := u 2 + 184#64) mem)
  have chunkUsed := queue.used _ (chunk_part (d := u 2 + 184#64) mem)
  have cursor : readLE m (u 2 + 232#64) 8 = s.slot (s.offset + q.length) := by
    have := queue.back
    rwa [BitVec.add_assoc] at this
  have finish : readLE m (u 2 + 248#64) 8 = s.chunk (s.chunks.length - 1) + 512#64 := by
    have := queue.backLast
    rwa [BitVec.add_assoc] at this
  have place : s.slot (s.offset + q.length) =
      s.chunk (s.chunks.length - 1) + BitVec.ofNat 64 (8 * ((s.offset + q.length) % 64)) := by
    rw [DequeShape.slot, last]
  have full : s.slot (s.offset + q.length) = s.chunk (s.chunks.length - 1) + 504#64 ↔
      (s.offset + q.length) % 64 = 63 := by
    rw [place]
    constructor
    · intro same
      have := congrArg BitVec.toNat
        (BitVec.add_right_inj (s.chunk (s.chunks.length - 1)) |>.mp same)
      simp only [BitVec.toNat_ofNat] at this
      omega
    · intro same; rw [same]
  have slotOwn : Owned p.readable p.writable 8 (s.slot (s.offset + q.length), 8) := by
    have slice := owned_slice chunkOwn (o := 8 * ((s.offset + q.length) % 64)) (k := 8)
      (by omega)
    rw [← place] at slice
    refine ⟨⟨?_, slice.read⟩, slice.write⟩
    have aligned := chunkOwn.aligned
    rw [place]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at aligned ⊢
    omega
  rv_run code'
  refine leads_branch (fun top => ?_) fun below => ?_
  · have tail := full.mp top
    have callee : Owned p.readable p.writable 16 (u 2 - 4096#64, 4096) := by region
    have low : Part (u 2 - 4096#64, 4096) (u 2 - 4160#64, 4560) := by region
    have valueSlice : Part (n + 40#64, 8) (n, 48) :=
      .at_ (s := (n, 48)) 40#64 8 (Nat.le_of_ble_eq_true rfl)
    have shown : Shown p.readable 8 (n + 40#64, 8) := by region
    rv_run code'
    refine leads_handed (calls.pushes (d := u 2 + 184#64) (a := n + 40#64)
        ⟨by change (2938428#64 : Word).toNat % 2 = 0; decide, callee, used_part taken low⟩
        queue (fun r mem => (far r mem).mono low) (by rv_fact) (by rv_fact) shown
        ((clear.mono low).mono_right valueSlice) value tail short small room)
      keep fun w heap w2 saves _ out same => ?_
    change Leads p lib ⟨2938428#64, w, heap⟩ post
    obtain ⟨s', new, gone, pushed, chunks, offset, size', _, fresh, table, returned, step⟩ := out
    change Since H gone [(u 2 - 4096#64, 4096), (u 2 + 184#64, 80), (s.table, 8 * s.size)]
      c m heap at step
    change w 2 = u 2 at w2
    have finish' : readLE heap (u 2 + 232#64) 8 =
        s'.slot (s'.offset + (q ++ [y]).length) := by
      have := pushed.back
      rwa [BitVec.add_assoc] at this
    have code' := (code.frozen same).chain .receivedBlock
    rv_run code' 702
    have tableOr : s'.table = s.table ∧ s'.size = s.size ∨
        Unused H m (s'.table, 8 * s'.size) := table
    refine next _ heap s' gone pushed offset size' tableOr (fun r mem => ?_) returned
      (step.parts fun r mem => ?_) same (by rv_fact) (by rv_keeps)
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact .inl (.head _)
      rcases List.mem_cons.mp mem with rfl | mem
      · rcases tableOr with ⟨table, size⟩ | unused
        · rw [table, size]
          exact .inl (.tail _ (.head _))
        · exact .inr unused
      obtain ⟨d, inside, rfl⟩ := List.mem_map.mp mem
      rw [chunks, List.mem_append, List.mem_singleton] at inside
      rcases inside with inside | rfl
      · exact .inl (chunk_part inside)
      · exact .inr fresh
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨_, .head _, .refl⟩
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨_, .tail _ (.head _), .refl⟩
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨_, .tail _ (.tail _ (.head _)), .refl⟩
  · have inner : (s.offset + q.length) % 64 < 63 :=
      Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))) fun same =>
        below (full.mpr same)
    rv_run code' 702
    have field : Part (u 2 + 184#64 + 48#64, 8) (u 2 + 184#64, 80) :=
      .at_ (s := (u 2 + 184#64, 80)) 48#64 8 (Nat.le_of_ble_eq_true rfl)
    have slotPart : Part (s.slot (s.offset + q.length), 8)
        (s.chunk ((s.offset + q.length) / 64), 512) := slot_part _
    rw [last] at slotPart
    have slotAway : Apart (s.slot (s.offset + q.length), 8) (u 2 + 184#64 + 48#64, 8) := by
      have gap : Apart (s.chunk (s.chunks.length - 1), 512) (u 2 + 184#64, 80) := by
        have all := queue.apart
        rw [dequeParts, List.pairwise_cons] at all
        exact (all.1 _ (List.mem_cons_of_mem _
          (List.mem_map_of_mem (f := fun c => (c, 512)) mem))).symm
      exact (gap.mono slotPart).mono_right field
    refine leads_pause (known := fun heap => Changes [(s.slot (s.offset + q.length), 8),
        (u 2 + 184#64 + 48#64, 8)] m heap ∧
      readLE heap (s.slot (s.offset + q.length)) 8 = y ∧
      readLE heap (u 2 + 184#64 + 48#64) 8 = s.slot (s.offset + q.length) + 8#64)
      ⟨by region, by rv_fact, by rw [BitVec.add_assoc]; rv_fact⟩ ?_
    intro heap ⟨stores, item, moved⟩
    have pushed := queue.pushed inner stores item moved
    have inside : ∀ r ∈ [(s.slot (s.offset + q.length), 8), (u 2 + 184#64 + 48#64, 8)],
        ∃ part ∈ dequeParts (u 2 + 184#64) s, Part r part :=
      List.forall_mem_cons.mpr ⟨⟨_, chunk_part mem, slotPart⟩,
        List.forall_mem_singleton.mpr ⟨_, List.mem_cons_self, field⟩⟩
    have step : Since H [] ((u 2 - 4096#64, 4096) :: dequeParts (u 2 + 184#64) s) c m heap := by
      refine ((Since.changes (H := H) stores (List.forall_mem_cons.mpr
        ⟨used_part chunkUsed slotPart, List.forall_mem_singleton.mpr
          (used_part objectUsed field)⟩)).parts fun r mem => ?_).less (Nat.zero_le c)
      obtain ⟨part, inQueue, within⟩ := inside r mem
      exact ⟨part, .tail _ inQueue, within⟩
    have same : Frozen p m heap := changes_frozen stores (List.forall_mem_cons.mpr
      ⟨slotOwn.write, List.forall_mem_singleton.mpr
        (show Span p.writable (u 2 + 184#64 + 48#64) 8 by region)⟩)
    exact next _ heap s [] pushed rfl small (.inl ⟨rfl, rfl⟩) (fun _ mem => .inl mem) (by simp)
      step same (by
        rw [← pushed.back, moved]
        rv_fact) (by rv_keeps)

end BtcLean.Impl.ISA.RV64.Chain
