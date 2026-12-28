import BtcLean.Impl.ISA.RV64.Chain.HeaderTable.TableAt
import BtcLean.Impl.ISA.RV64.Chain.MostWork.Anew
import BtcLean.Impl.ISA.RV64.Chain.Received.ReceivedCalls
import BtcLean.Impl.ISA.RV64.Chain.SinceAfter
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
    (far : ∀ r ∈ (dequeParts (u 2 + 184#64) s).tail, Apart (u 2 - 4160#64, 4560) r)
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
    have header : Apart (u 2 - 4096#64, 4096) (u 2 + 184#64, 80) := by region
    rv_run code'
    refine leads_handed (calls.pushes (d := u 2 + 184#64) (a := n + 40#64)
        ⟨by change (2938428#64 : Word).toNat % 2 = 0; decide, callee, used_part taken low⟩
        queue (deque_apart far low header) (by rv_fact) (by rv_fact) shown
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
        (s.chunk ((s.offset + q.length) / 64), 512) := deque_slot_part _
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

/-- The nodes and the header of a map are different. -/
private theorem pair_nodup (set : PairsAt p H h t key val m) : (h :: t.list).Nodup := by
  have size (a : Word × Nat) (mem : a ∈ pairParts h t.list) : Hits a a.1 := by
    have : 0 < a.2 := by
      rcases List.mem_cons.mp mem with rfl | mem
      · exact Nat.le_of_ble_eq_true rfl
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
      exact Nat.le_of_ble_eq_true rfl
    rw [Hits, BitVec.sub_self]
    exact this
  have apart : (pairParts h t.list).Pairwise fun a b => a.1 ≠ b.1 :=
    set.apart.imp_of_mem fun {a b} one two gap same =>
      gap a.1 (size a one) (same ▸ size b two)
  have all : ((pairParts h t.list).map Prod.fst).Nodup := List.pairwise_map.mpr apart
  simpa [pairParts, Function.comp_def] using all

/-- The loop takes the node in S1 out of the map and returns its block. -/
private theorem child_erase (cover : TipCover p lib H) (host : Host p lib cell m)
    (code : ChainCode p m) (stack : Owned p.readable p.writable 16 (u 2 - 4160#64, 4560))
    (taken : H.Owned m (u 2 - 4160#64) 4560)
    (set : PairsAt p H (chainman + 2600#64) t key val m)
    (gap : ∀ r ∈ pairParts (chainman + 2600#64) t.list, Apart (u 2 - 4160#64, 4560) r)
    (live : chainman + 2600#64 ≠ 0#64) (order : t.list = xs ++ n :: more)
    (number : readLE m (chainman + 2600#64 + 32#64) 8 = cnt) (u9 : u 9 = n)
    (u19 : u 19 = chainman + 4096#64) (u20 : u 20 = chainman + 2600#64)
    (next : ∀ (v : Nat → Word) (fin : Memory) (t' : Shape),
      t'.list = xs ++ more → PairsAt p H (chainman + 2600#64) t' key val fin →
      readLE fin (chainman + 2600#64 + 32#64) 8 = cnt - 1#64 →
      Since H [(n, 48)] ((u 2 - 4096#64, 4096) :: pairParts (chainman + 2600#64) t.list) 0 m fin →
      Frozen p m fin →
      Keeps [2, 3, 4, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] v u →
      (more.headD (chainman + 2600#64) = u 26 →
        Leads p lib ⟨coreRV64ReceivedBlockBase + 776#64, v, fin⟩ post) ∧
      (more.headD (chainman + 2600#64) ≠ u 26 → v 9 = more.headD (chainman + 2600#64) →
        Leads p lib ⟨coreRV64ReceivedBlockBase + 754#64, v, fin⟩ post)) :
    Leads p lib ⟨coreRV64ReceivedBlockBase + 702#64, u, m⟩ post := by
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
  have code' := code.chain .receivedBlock
  have nodup := pair_nodup set
  have shown : ∀ y ∈ (chainman + 2600#64) :: t.list, Shown p.readable 8 (y, 32) := by
    intro y mem
    rcases List.mem_cons.mp mem with rfl | mem
    · have object := set.object
      region
    · have own := set.own y mem
      region
  have callee : Owned p.readable p.writable 16 (u 2 - 4096#64, 4096) := by region
  have low : Part (u 2 - 4096#64, 4096) (u 2 - 4160#64, 4560) := by region
  rv_run code'
  rv_call (leads_treeNextMutable (t := t) (h := chainman + 2600#64) (xs := xs) (x := n)
    (ys := more) code.index (tree := set.tree) (nodup := nodup) (shown := shown) (live := live)
    (split := order)) with v heap1 changes1 v10
  obtain rfl : m = heap1 := .symm <| funext fun a => changes1 a fun _ mem => nomatch mem
  have movable (w : Nat → Word) (w2 : w 2 = u 2) :
      Movable p (w 2 - 4096#64, 4096) ((chainman + 2600#64) :: t.list) := by
    rw [w2]
    exact set.movable fun r mem => (gap r mem).mono low
  have code' := code.chain .receivedBlock
  rv_run code'
  rv_call (leads_treeUnlink (t := t) (h := chainman + 2600#64) (xs := xs) (x := n) (ys := more)
    cover.unlink (tree := set.tree) (own := movable _ ?_) (order := order))
    with w heap2 linked result
  obtain ⟨w10, t', tree, order'⟩ := result
  have mem : n ∈ t.list := by simp [order]
  have used := used_part taken low
  have changed : Since H [] ((u 2 - 4096#64, 4096) :: pairParts (chainman + 2600#64) t.list) 0
      m heap2 := by
    refine .changes (linked.parts ?_) (List.forall_mem_cons.mpr ⟨used, set.used⟩)
    refine List.forall_mem_cons.mpr ⟨⟨_, .head _, .refl⟩, List.forall_mem_map.mpr fun y mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨_, .tail _ (.head _), .head (by decide)⟩
    · exact ⟨_, .tail _ (pair_part mem), .head (by decide)⟩
  have block : H.block heap2 n 48 := changed.blocks n 48 (by decide)
    (set.tree.tree.nonzero n mem) (set.live n mem) (by simp)
  have kept : Keeps [2, 3, 4, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] w u := by rv_keeps
  have s0 : w 8 = more.headD (chainman + 2600#64) := by rv_fact
  have w2 : w 2 = u 2 := (kept 2 (by decide))
  have code' := code.chain .receivedBlock
  rv_run code'
  refine leads_handed (leads_delete (H := H) (n := 48) cover.heaps
      (by change (2938394#64 : Word).toNat % 2 = 0; decide)
      (by change Owned p.readable p.writable 16 (w 2 - 4096#64, 4096); rw [w2]; exact callee)
      (by rv_fact) (by decide)
      (by change H.block heap2 (w 10) 48; rw [w10]; exact block))
    host.keep fun z heap3 z2 rest _ gone same => ?_
  change Leads p lib ⟨2938394#64, z, heap3⟩ post
  change H.Release [(w 2 - 4096#64, 4096)] heap2 heap3 (w 10) 48 at gone
  change z 2 = w 2 at z2
  rw [w2, w10] at gone
  obtain ⟨set', total, same'⟩ := set.freed linked tree order order' used
    (fun r mem => (gap r mem).mono low) gone
  have z19 : z 19 = chainman + 4096#64 := by
    refine (rest 19 (by decide)).trans ?_
    change w 19 = chainman + 4096#64
    rw [kept 19 (by decide), u19]
  have z8 : z 8 = more.headD (chainman + 2600#64) := (rest 8 (by decide)).trans s0
  have code3 := (code.frozen same).chain .receivedBlock
  have object := set.object
  have number3 : readLE heap3 (chainman + 2600#64 + 32#64) 8 = cnt := by rv_fact
  have place : chainman + 4096#64 + 18446744073709550152#64 = chainman + 2600#64 + 32#64 := by
    bv_decide
  have code' := code3
  rv_run code' 748
  have z20 : z 26 = u 26 := (rest 26 (by decide)).trans (kept 26 (by decide))
  refine leads_pause (known := fun fin => Changes [(chainman + 2600#64 + 32#64, 8)] heap3 fin ∧
    readLE fin (chainman + 2600#64 + 32#64) 8 = cnt - 1#64)
    ⟨by region, by
      rw [show chainman + 2600#64 + 32#64 = chainman + 2632#64 by rw [BitVec.add_assoc]; rfl]
      refine Eq.trans (b := cnt + 18446744073709551615#64) (by rv_fact) ?_
      rw [BitVec.sub_eq_add_neg]; rfl⟩ ?_
  intro fin ⟨stores, fewer⟩
  obtain ⟨set'', counted⟩ := set'.counted stores
  have frozen : Frozen p heap3 fin := changes_frozen stores (List.forall_mem_singleton.mpr
    (show Span p.writable (chainman + 2600#64 + 32#64) 8 by region))
  have all : Since H [(n, 48)] ((u 2 - 4096#64, 4096) :: pairParts (chainman + 2600#64) t.list)
      0 m fin :=
    total.after counted (List.forall_mem_singleton.mpr (.inl ⟨_, .tail _ (.head _), .refl⟩))
  have linkedFrozen : Frozen p m heap2 := changes_frozen linked (List.forall_mem_cons.mpr
    ⟨callee.write, fun r mem => by
      obtain ⟨y, one, rfl⟩ := List.mem_map.mp mem
      exact ((movable u rfl).own y one).write⟩)
  have both : Frozen p m fin := (linkedFrozen.trans same).trans frozen
  have code' := (code.frozen (same.trans frozen)).chain .receivedBlock
  rv_run code'
  refine leads_branch (fun stop => ?_) fun go => ?_
  · have regs : Keeps [2, 3, 4, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]
        (Btcd.RiscV.put z 15 (cnt + 18446744073709551615#64)) u := by rv_keeps
    have ⟨done, _⟩ := next _ fin t' order' set'' fewer all both regs
    exact done stop
  · rv_run code' 754
    have regs : Keeps [2, 3, 4, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]
        (Btcd.RiscV.put (Btcd.RiscV.put z 15 (cnt + 18446744073709551615#64)) 9
          (more.headD (chainman + 2600#64))) u := by rv_keeps
    have ⟨_, again⟩ := next _ fin t' order' set'' fewer all both regs
    exact again go rfl

/-- One run of the loop: the value of the node in S1 goes to the queue, and the node leaves
the map. -/
private theorem child_step (calls : ReceivedCalls p lib H K c) (cover : TipCover p lib H)
    (live : chainman + 2600#64 ≠ 0#64) (host : Host p lib cell m) (code : ChainCode p m)
    (stack : Owned p.readable p.writable 16 (u 2 - 4160#64, 4560))
    (taken : H.Owned m (u 2 - 4160#64) 4560) (queue : DequeAt p H (u 2 + 184#64) s q m)
    (far : ∀ r ∈ (dequeParts (u 2 + 184#64) s).tail, Apart (u 2 - 4160#64, 4560) r)
    (set : PairsAt p H (chainman + 2600#64) t key val m)
    (gap : ∀ r ∈ pairParts (chainman + 2600#64) t.list, Apart (u 2 - 4160#64, 4560) r)
    (cross : ∀ a ∈ pairParts (chainman + 2600#64) t.list,
      ∀ b ∈ dequeParts (u 2 + 184#64) s, Apart a b)
    (order : t.list = xs ++ n :: more)
    (number : readLE m (chainman + 2600#64 + 32#64) 8 = cnt)
    (room : ∃ k, H.room m (k + c)) (short : q.length < 2 ^ 24) (small : s.size < 2 ^ 26)
    (u9 : u 9 = n) (u18 : u 18 = s.slot (s.offset + q.length))
    (u19 : u 19 = chainman + 4096#64) (u20 : u 20 = chainman + 2600#64)
    (u23 : u 23 = u 2 + 184#64)
    (next : ∀ (v : Nat → Word) (fin : Memory) (s' : DequeShape) (t' : Shape)
        (gone : List (Word × Nat)),
      DequeAt p H (u 2 + 184#64) s' (q ++ [val n]) fin → s'.offset = s.offset →
      s'.size < 2 ^ 26 →
      (s'.table = s.table ∧ s'.size = s.size ∨ Unused H m (s'.table, 8 * s'.size)) →
      (∀ r ∈ dequeParts (u 2 + 184#64) s',
        r ∈ dequeParts (u 2 + 184#64) s ∨ Unused H m r) →
      t'.list = xs ++ more → PairsAt p H (chainman + 2600#64) t' key val fin →
      readLE fin (chainman + 2600#64 + 32#64) 8 = cnt - 1#64 →
      (∀ g ∈ gone, g = (s.table, 8 * s.size) ∨ g = (n, 48)) →
      Since H gone ((u 2 - 4096#64, 4096) :: (dequeParts (u 2 + 184#64) s ++
        pairParts (chainman + 2600#64) t.list)) c m fin →
      Frozen p m fin → v 18 = s'.slot (s'.offset + (q ++ [val n]).length) →
      Keeps [2, 3, 4, 19, 20, 21, 22, 23, 24, 25, 26, 27] v u →
      (more.headD (chainman + 2600#64) = u 26 →
        Leads p lib ⟨coreRV64ReceivedBlockBase + 776#64, v, fin⟩ post) ∧
      (more.headD (chainman + 2600#64) ≠ u 26 → v 9 = more.headD (chainman + 2600#64) →
        Leads p lib ⟨coreRV64ReceivedBlockBase + 754#64, v, fin⟩ post)) :
    Leads p lib ⟨coreRV64ReceivedBlockBase + 754#64, u, m⟩ post := by
  have mem : n ∈ t.list := by simp [order]
  have low : Part (u 2 - 4096#64, 4096) (u 2 - 4160#64, 4560) := by region
  refine child_push (n := n) (y := val n) calls host code stack taken queue far (set.own n mem)
    (gap _ (pair_part mem)) (set.values n mem) room short small u9 u18 u23
    fun v fin s1 gone queue1 offset size1 table parts returned step frozen v18 kept => ?_
  have some : ∀ g ∈ gone, 0 < g.2 := by
    intro g inside
    obtain rfl := returned g inside
    have fits := queue.fits
    have count := queue.count
    change 0 < 8 * s.size
    omega
  have away : ∀ a ∈ gone ++ (u 2 - 4096#64, 4096) :: dequeParts (u 2 + 184#64) s,
      ∀ r ∈ pairParts (chainman + 2600#64) t.list, Apart a r := by
    intro a inside r within
    rcases List.mem_append.mp inside with inside | inside
    · obtain rfl := returned a inside
      exact (cross r within _ (.tail _ (.head _))).symm
    rcases List.mem_cons.mp inside with rfl | inside
    · exact (gap r within).mono low
    · exact (cross r within a inside).symm
  have set1 := set.since step some away
  have number1 : readLE fin (chainman + 2600#64 + 32#64) 8 = cnt := by
    have header : Copy m fin (chainman + 2600#64) (chainman + 2600#64) 40 := fun _ lt =>
      step.keeps.byte set.taken (fun a inside => (away a inside _ (.head _)).reads) lt
    exact (read_copied (copy_slice (o := 32) (k := 8) header (by decide))).trans number
  have far1 : ∀ r ∈ (dequeParts (u 2 + 184#64) s1).tail, Apart (u 2 - 4160#64, 4560) r := by
    intro r inside
    rcases queue1.tail_from parts r inside with old | new
    · exact far r old
    · exact (Unused.apart new taken).symm
  have cross1 : ∀ a ∈ pairParts (chainman + 2600#64) t.list,
      ∀ b ∈ dequeParts (u 2 + 184#64) s1, Apart a b := by
    intro a within b inside
    rcases parts b inside with old | new
    · exact cross a within b old
    · exact (Unused.apart new (set.used a within)).symm
  have v2 : v 2 = u 2 := kept 2 (by decide)
  refine child_erase (t := t) (xs := xs) (n := n) (more := more) (cnt := cnt) (key := key)
    (val := val) (chainman := chainman) cover (host.frozen frozen) (code.frozen frozen)
    (by rw [v2]; exact stack)
    (by rw [v2]; exact fun i lt => step.used _ (taken i lt) (outside_iff.mpr fun g inside hit => by
      obtain rfl := returned g inside
      exact far _ (.head _) _ (hits_offset lt) hit))
    set1 (by rw [v2]; exact gap) live order number1 ((kept 9 (by decide)).trans u9)
    ((kept 19 (by decide)).trans u19) ((kept 20 (by decide)).trans u20)
    fun w heap t1 order1 set2 number2 step2 frozen2 kept2 => ?_
  rw [v2] at step2
  have subset : ∀ r ∈ pairParts (chainman + 2600#64) t1.list,
      r ∈ pairParts (chainman + 2600#64) t.list := by
    intro r inside
    have sub : t1.list.Sublist t.list := by
      rw [order1, order]
      exact List.Sublist.append_left (List.sublist_cons_self n more) xs
    exact ((sub.map fun x => (x, 48)).cons_cons _).mem inside
  have queue2 : DequeAt p H (u 2 + 184#64) s1 (q ++ [val n]) heap := by
    refine queue1.since step2 (by simp) fun a inside b within => ?_
    rcases List.mem_append.mp inside with inside | inside
    · obtain rfl := List.mem_singleton.mp inside
      exact cross1 _ (pair_part mem) b within
    rcases List.mem_cons.mp inside with rfl | inside
    · exact deque_apart far1 low (by region) b within
    · exact cross1 a inside b within
  have total : Since H (gone ++ [(n, 48)]) ((u 2 - 4096#64, 4096) ::
      (dequeParts (u 2 + 184#64) s ++ pairParts (chainman + 2600#64) t.list)) c m heap := by
    have first := (step.parts (T := (u 2 - 4096#64, 4096) ::
      (dequeParts (u 2 + 184#64) s ++ pairParts (chainman + 2600#64) t.list)) fun r inside => by
        refine ⟨r, ?_, .refl⟩
        rcases List.mem_cons.mp inside with rfl | inside
        · exact .head _
        · exact .tail _ (List.mem_append_left _ inside)).more (others := gone ++ [(n, 48)])
          fun _ inside => List.mem_append_left _ inside
    refine first.join step2 (fun g inside => List.mem_append_right _ inside) fun r inside =>
      .inl ⟨r, ?_, .refl⟩
    rcases List.mem_cons.mp inside with rfl | inside
    · exact .head _
    · exact .tail _ (List.mem_append_right _ inside)
  have regs : Keeps [2, 3, 4, 19, 20, 21, 22, 23, 24, 25, 26, 27] w u := by rv_keeps
  have ⟨done, again⟩ := next w heap s1 t1 (gone ++ [(n, 48)]) queue2 offset size1 table parts
    order1 set2 number2 (fun g inside => by
      rcases List.mem_append.mp inside with inside | inside
      · exact .inl (returned g inside)
      · exact .inr (List.mem_singleton.mp inside))
    total (frozen.trans frozen2) ((kept2 18 (by decide)).trans v18) regs
  have v26 : v 26 = u 26 := kept 26 (by decide)
  exact ⟨fun stop => done (stop.trans v26), fun go => again fun stop => go (stop.trans v26.symm)⟩

/-- The loop over the nodes `n :: more` of the block in S1. -/
private theorem child_loop (calls : ReceivedCalls p lib H K c) (cover : TipCover p lib H)
    (live : chainman + 2600#64 ≠ 0#64) (more : List Word) :
    ∀ (n cnt : Word) (s : DequeShape) (q : List Word) (t : Shape) (u : Nat → Word) (m : Memory),
    Host p lib cell m → ChainCode p m →
    Owned p.readable p.writable 16 (u 2 - 4160#64, 4560) → H.Owned m (u 2 - 4160#64) 4560 →
    DequeAt p H (u 2 + 184#64) s q m →
    (∀ r ∈ (dequeParts (u 2 + 184#64) s).tail, Apart (u 2 - 4160#64, 4560) r) →
    PairsAt p H (chainman + 2600#64) t key val m →
    (∀ r ∈ pairParts (chainman + 2600#64) t.list, Apart (u 2 - 4160#64, 4560) r) →
    (∀ a ∈ pairParts (chainman + 2600#64) t.list,
      ∀ b ∈ dequeParts (u 2 + 184#64) s, Apart a b) →
    t.list = xs ++ (n :: more) ++ zs →
    readLE m (chainman + 2600#64 + 32#64) 8 = cnt →
    (∃ k, H.room m (k + (more.length + 1) * c)) → q.length + more.length + 1 < 2 ^ 24 →
    s.size < 2 ^ 26 → u 9 = n → u 18 = s.slot (s.offset + q.length) →
    u 19 = chainman + 4096#64 → u 20 = chainman + 2600#64 → u 23 = u 2 + 184#64 →
    u 26 = zs.headD (chainman + 2600#64) →
    (∀ (v : Nat → Word) (fin : Memory) (s' : DequeShape) (t' : Shape)
        (gone : List (Word × Nat)),
      DequeAt p H (u 2 + 184#64) s' (q ++ (n :: more).map val) fin → s'.offset = s.offset →
      s'.size < 2 ^ 26 → t'.list = xs ++ zs →
      PairsAt p H (chainman + 2600#64) t' key val fin →
      readLE fin (chainman + 2600#64 + 32#64) 8 = cnt - BitVec.ofNat 64 (more.length + 1) →
      (∀ r ∈ dequeParts (u 2 + 184#64) s',
        r ∈ dequeParts (u 2 + 184#64) s ∨ Anew H gone m r) →
      (∀ g ∈ gone, 0 < g.2 ∧
        Anew H ((s.table, 8 * s.size) :: (n :: more).map fun a => (a, 48)) m g) →
      Since H gone ((u 2 - 4096#64, 4096) :: (dequeParts (u 2 + 184#64) s ++
        pairParts (chainman + 2600#64) t.list)) ((more.length + 1) * c) m fin →
      Frozen p m fin → v 18 = s'.slot (s'.offset + (q ++ (n :: more).map val).length) →
      Keeps [2, 3, 4, 19, 20, 21, 22, 23, 24, 25, 26, 27] v u →
      Leads p lib ⟨coreRV64ReceivedBlockBase + 776#64, v, fin⟩ post) →
    Leads p lib ⟨coreRV64ReceivedBlockBase + 754#64, u, m⟩ post := by
  induction more with
  | nil =>
    intro n cnt s q t u m host code stack taken queue far set gap cross order number room short
      small u9 u18 u19 u20 u23 u26 next
    rw [List.append_assoc] at order
    refine child_step (n := n) (more := zs) (xs := xs) calls cover live host code stack taken
      queue far set gap cross order number
      (room.imp fun k all => by simpa using all) (Nat.lt_of_succ_lt short) small u9 u18 u19 u20
      u23 fun v fin s1 t1 gone queue1 offset size1 table parts order1 set1 number1 returned
        step frozen v18 kept => ⟨fun _ => ?_, fun go => absurd u26.symm go⟩
    refine next v fin s1 t1 gone queue1 offset size1 order1 set1 number1
      (fun r inside => (parts r inside).imp_right fun new x hit own => absurd own (new x hit))
      (fun g inside => ?_) (by simpa using step) frozen v18 kept
    have positive : 0 < g.2 ∧ g ∈ [(s.table, 8 * s.size), (n, 48)] := by
      rcases returned g inside with rfl | rfl
      · have := queue.fits
        have := queue.count
        exact ⟨by change 0 < 8 * s.size; omega, .head _⟩
      · exact ⟨Nat.le_of_ble_eq_true rfl, .tail _ (.head _)⟩
    exact ⟨positive.1, fun x hit _ away => absurd hit (Nat.not_lt.mpr (away g positive.2))⟩
  | cons n' more' ih =>
    intro n cnt s q t u m host code stack taken queue far set gap cross order number room short
      small u9 u18 u19 u20 u23 u26 next
    have nodup := pair_nodup set
    have order0 : t.list = xs ++ n :: (n' :: more' ++ zs) := by
      rw [order, List.append_assoc]
      rfl
    have other : (n' :: more' ++ zs).headD (chainman + 2600#64) ≠ u 26 := by
      rw [u26]
      change n' ≠ zs.headD (chainman + 2600#64)
      rw [order0] at nodup
      obtain ⟨out, inner⟩ := List.nodup_cons.mp nodup
      cases zs with
      | nil => exact fun same => out (same ▸ by simp)
      | cons z rest =>
        intro same
        have later := ((List.nodup_cons.mp (List.nodup_append.mp inner).2.1).2)
        exact (List.nodup_append.mp later).2.2 n' List.mem_cons_self z List.mem_cons_self same
    have length : (n' :: more').length = more'.length + 1 := rfl
    have split : ((n' :: more').length + 1) * c = c + (more'.length + 1) * c := by
      rw [length, Nat.succ_mul, Nat.add_comm]
    have one : ∃ k, H.room m (k + c) := room.imp fun k all =>
      room_fewer (n := (more'.length + 1) * c) (by rwa [split, ← Nat.add_assoc] at all)
    refine child_step (n := n) (more := n' :: more' ++ zs) (xs := xs) calls cover live host code
      stack taken queue far set gap cross order0 number one (by omega) small u9 u18 u19 u20 u23
      fun v fin s1 t1 gone queue1 offset size1 table parts order1 set1 number1 returned step
        frozen v18 kept => ⟨fun stop => absurd stop other, fun _ v9 => ?_⟩
    have v2 : v 2 = u 2 := kept 2 (by decide)
    have low : Part (u 2 - 4096#64, 4096) (u 2 - 4160#64, 4560) := by region
    have subset : ∀ r ∈ pairParts (chainman + 2600#64) t1.list,
        r ∈ pairParts (chainman + 2600#64) t.list := by
      intro r inside
      have sub : t1.list.Sublist t.list := by
        rw [order1, order0]
        exact List.Sublist.append_left (List.sublist_cons_self n _) xs
      exact ((sub.map fun x => (x, 48)).cons_cons _).mem inside
    have positive (g : Word × Nat) (inside : g ∈ gone) :
        0 < g.2 ∧ g ∈ [(s.table, 8 * s.size), (n, 48)] := by
      rcases returned g inside with rfl | rfl
      · have := queue.fits
        have := queue.count
        exact ⟨by change 0 < 8 * s.size; omega, .head _⟩
      · exact ⟨Nat.le_of_ble_eq_true rfl, .tail _ (.head _)⟩
    have far1 : ∀ r ∈ (dequeParts (u 2 + 184#64) s1).tail, Apart (u 2 - 4160#64, 4560) r := by
      intro r inside
      rcases queue1.tail_from parts r inside with old | new
      · exact far r old
      · exact (Unused.apart new taken).symm
    have cross1 : ∀ a ∈ pairParts (chainman + 2600#64) t1.list,
        ∀ b ∈ dequeParts (u 2 + 184#64) s1, Apart a b := by
      intro a within b inside
      rcases parts b inside with old | new
      · exact cross a (subset a within) b old
      · exact (Unused.apart new (set.used a (subset a within))).symm
    have taken1 : H.Owned fin (u 2 - 4160#64) 4560 := fun i lt =>
      step.used _ (taken i lt) (outside_iff.mpr fun g inside hit => by
        rcases returned g inside with rfl | rfl
        · exact far _ (.head _) _ (hits_offset lt) hit
        · exact gap _ (pair_part (by simp [order0])) _ (hits_offset lt) hit)
    have short1 : (q ++ [val n]).length + more'.length + 1 < 2 ^ 24 := by
      rw [List.length_append, List.length_singleton]
      omega
    refine ih n' (cnt - 1#64) s1 (q ++ [val n]) t1 v fin (host.frozen frozen) (code.frozen frozen)
      (by rw [v2]; exact stack) (by rw [v2]; exact taken1) (by rw [v2]; exact queue1)
      (by rw [v2]; exact far1) set1
      (by rw [v2]; exact fun r inside => gap r (subset r inside))
      (by rw [v2]; exact cross1) (by rw [order1, List.append_assoc]) number1
      (step.room |> fun cost => room.imp fun k all => cost _ (by
        rwa [split, Nat.add_comm c, ← Nat.add_assoc] at all)) short1 size1 v9
      (v18.trans rfl) ((kept 19 (by decide)).trans u19) ((kept 20 (by decide)).trans u20)
      (by rw [v2]; exact (kept 23 (by decide)).trans u23) ((kept 26 (by decide)).trans u26)
      fun w last s2 t2 later queue2 offset2 size2 order2 set2 number2 parts2 gone2 step2 frozen2
        w18 kept2 => ?_
    rw [v2] at queue2 parts2 step2
    have both : Since H (gone ++ later) ((u 2 - 4096#64, 4096) ::
        (dequeParts (u 2 + 184#64) s ++ pairParts (chainman + 2600#64) t.list))
        (((n' :: more').length + 1) * c) m last := by
      rw [split]
      refine (step.more (others := gone ++ later) fun _ inside =>
        List.mem_append_left _ inside).join step2 (fun _ inside => List.mem_append_right _ inside)
        fun r inside => ?_
      rcases List.mem_cons.mp inside with rfl | inside
      · exact .inl ⟨_, .head _, .refl⟩
      rcases List.mem_append.mp inside with inside | inside
      · rcases parts r inside with old | new
        · exact .inl ⟨r, .tail _ (List.mem_append_left _ old), .refl⟩
        · exact .inr fun x hit own => absurd own (new x hit)
      · exact .inl ⟨r, .tail _ (List.mem_append_right _ (subset r inside)), .refl⟩
    refine next w last s2 t2 (gone ++ later) ?_ (offset2.trans offset) size2 order2 set2 ?_ ?_ ?_
      both (frozen.trans frozen2) ?_ (by rv_keeps)
    · simpa using queue2
    · rw [number2, length, BitVec.ofNat_add (more'.length + 1) 1]
      bv_omega
    · intro r inside
      rcases parts2 r inside with old | new
      · rcases parts r old with first | fresh
        · exact .inl first
        · exact .inr fun x hit own => absurd own (fresh x hit)
      · exact .inr fun x hit own away => new x hit
          (step.used x own fun g mem => away g (List.mem_append_left _ mem))
          fun g mem => away g (List.mem_append_right _ mem)
    · intro g inside
      rcases List.mem_append.mp inside with inside | inside
      · have ⟨big, within⟩ := positive g inside
        refine ⟨big, fun x hit _ away => absurd hit (Nat.not_lt.mpr (away g ?_))⟩
        rcases List.mem_cons.mp within with rfl | within
        · exact .head _
        obtain rfl := List.mem_singleton.mp within
        exact .tail _ (List.mem_map_of_mem (f := fun a => (a, 48)) (.head _))
      · have ⟨big, anew⟩ := gone2 g inside
        refine ⟨big, fun x hit own away => ?_⟩
        have still : H.taken fin x := step.used x own fun b within => away b (by
          rcases List.mem_cons.mp (positive b within).2 with rfl | rest
          · exact .head _
          obtain rfl := List.mem_singleton.mp rest
          exact .tail _ (List.mem_map_of_mem (f := fun a => (a, 48)) (.head _)))
        refine anew x hit still fun b within => ?_
        rcases List.mem_cons.mp within with rfl | within
        · rcases table with ⟨same, size⟩ | new
          · rw [same, size]
            exact away _ (.head _)
          · exact Nat.not_lt.mp fun inside => new x inside own
        · exact away b (.tail _ (by
            obtain ⟨a, mem, rfl⟩ := List.mem_map.mp within
            exact List.mem_map_of_mem (f := fun a => (a, 48)) (.tail _ mem)))
    · rw [w18, offset2]
      simp

set_option maxRecDepth 65536 in
/-- For the block `x`, `ReceivedBlockTransactions` asks the map for the blocks that wait for `x`,
puts each of them at the end of the queue in the order of the map and takes it out of the map. -/
theorem leads_receivedChildren (calls : ReceivedCalls p lib H K c) (cover : TipCover p lib H)
    (live : chainman + 2600#64 ≠ 0#64) (host : Host p lib cell m) (code : ChainCode p m)
    (stack : Owned p.readable p.writable 16 (u 2 - 4160#64, 4560))
    (taken : H.Owned m (u 2 - 4160#64) 4560) (queue : DequeAt p H (u 2 + 184#64) s q m)
    (far : ∀ r ∈ (dequeParts (u 2 + 184#64) s).tail, Apart (u 2 - 4160#64, 4560) r)
    (set : PairsAt p H (chainman + 2600#64) t key val m)
    (gap : ∀ r ∈ pairParts (chainman + 2600#64) t.list, Apart (u 2 - 4160#64, 4560) r)
    (cross : ∀ a ∈ pairParts (chainman + 2600#64) t.list,
      ∀ b ∈ dequeParts (u 2 + 184#64) s, Apart a b)
    (block : readLE m (u 2 + 48#64) 8 = x)
    (number : readLE m (chainman + 2600#64 + 32#64) 8 = cnt)
    (room : ∃ k, H.room m (k + t.list.length * c)) (short : q.length + t.list.length < 2 ^ 24)
    (small : s.size < 2 ^ 26) (u19 : u 19 = chainman + 4096#64)
    (u20 : u 20 = chainman + 2600#64) (u22 : u 22 = chainman + 2592#64)
    (u23 : u 23 = u 2 + 184#64)
    (next : ∀ (v : Nat → Word) (fin : Memory) (s' : DequeShape) (t' : Shape)
        (gone : List (Word × Nat)) (xs ys zs : List Word),
      t.list = xs ++ ys ++ zs → (∀ a ∈ xs, (key a).toNat < x.toNat) → (∀ a ∈ ys, key a = x) →
      (∀ a ∈ zs, x.toNat < (key a).toNat) →
      DequeAt p H (u 2 + 184#64) s' (q ++ ys.map val) fin → s'.offset = s.offset →
      s'.size < 2 ^ 26 → t'.list = xs ++ zs →
      PairsAt p H (chainman + 2600#64) t' key val fin →
      readLE fin (chainman + 2600#64 + 32#64) 8 = cnt - BitVec.ofNat 64 ys.length →
      (∀ r ∈ dequeParts (u 2 + 184#64) s',
        r ∈ dequeParts (u 2 + 184#64) s ∨ Anew H gone m r) →
      (∀ g ∈ gone, 0 < g.2 ∧
        Anew H ((s.table, 8 * s.size) :: ys.map fun a => (a, 48)) m g) →
      Since H gone ((u 2 + 128#64, 16) :: (u 2 - 4096#64, 4096) ::
        (dequeParts (u 2 + 184#64) s ++ pairParts (chainman + 2600#64) t.list))
        (t.list.length * c) m fin →
      Frozen p m fin → v 18 = s'.slot (s'.offset + (q ++ ys.map val).length) →
      Keeps [2, 3, 4, 19, 20, 21, 22, 23, 24, 25, 27] v u →
      Leads p lib ⟨coreRV64ReceivedBlockBase + 776#64, v, fin⟩ post) :
    Leads p lib ⟨coreRV64ReceivedBlockBase + 668#64, u, m⟩ post := by
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
  have callee : Owned p.readable p.writable 16 (u 2 - 4096#64, 4096) := by region
  have low : Part (u 2 - 4096#64, 4096) (u 2 - 4160#64, 4560) := by region
  have word : Part (u 2 + 48#64, 8) (u 2 - 4160#64, 4560) := by region
  have shown : Shown p.readable 8 (u 2 + 48#64, 8) := by region
  have aside : Apart (u 2 - 4096#64, 4096) (u 2 + 48#64, 8) := by region
  have object : chainman + 2592#64 + 8#64 = chainman + 2600#64 := by
    rw [BitVec.add_assoc]; rfl
  have code' := code.chain .receivedBlock
  rv_run code'
  refine leads_handed (calls.ranges (h := chainman + 2600#64) (t := t) (key := key) (val := val)
      (a := u 2 + 48#64) (k := x)
      ⟨by change (2938332#64 : Word).toNat % 2 = 0; decide, callee, used_part taken low⟩ set
      (fun r mem => (gap r mem).mono low) (by rv_fact) (by rv_fact) shown aside block)
    keep fun w heap w2 saves _ out same => ?_
  change Leads p lib ⟨2938332#64, w, heap⟩ post
  obtain ⟨found, xs, ys, zs, split, less, equal, more, first, last⟩ := out
  change Since H [] [(u 2 - 4096#64, 4096)] 0 m heap at found
  change w 2 = u 2 at w2
  have away : ∀ a ∈ [(u 2 - 4096#64, 4096)],
      ∀ r ∈ pairParts (chainman + 2600#64) t.list, Apart a r := fun a inside r within => by
    obtain rfl := List.mem_singleton.mp inside
    exact (gap r within).mono low
  have away' : ∀ a ∈ [(u 2 - 4096#64, 4096)],
      ∀ r ∈ dequeParts (u 2 + 184#64) s, Apart a r := fun a inside r within => by
    obtain rfl := List.mem_singleton.mp inside
    exact deque_apart far low (by region) r within
  have set1 := set.since found (by simp) (by simpa using away)
  have queue1 := queue.since found (by simp) (by simpa using away')
  have number1 : readLE heap (chainman + 2600#64 + 32#64) 8 = cnt := by
    have header : Copy m heap (chainman + 2600#64) (chainman + 2600#64) 40 :=
      found.copy set.taken fun a inside => away a inside _ (.head _)
    exact (read_copied (copy_slice (o := 32) (k := 8) header (by decide))).trans number
  have cursor : readLE heap (u 2 + 232#64) 8 = s.slot (s.offset + q.length) := by
    have := queue1.back
    rwa [BitVec.add_assoc] at this
  have code' := (code.frozen same).chain .receivedBlock
  rv_run code' 686
  have mine : Part (u 2 + 128#64, 16) (u 2 - 4160#64, 4560) := by region
  refine leads_pause (known := fun fin => Changes [(u 2 + 128#64, 16)] heap fin) (by region) ?_
  intro fin stores
  have frozen : Frozen p heap fin := changes_frozen stores (List.forall_mem_singleton.mpr
    (show Span p.writable (u 2 + 128#64) 16 by region))
  have taken1 : H.Owned heap (u 2 - 4160#64) 4560 := found.owned taken
  have stored : Since H [] [(u 2 + 128#64, 16)] 0 heap fin :=
    .changes stores (List.forall_mem_singleton.mpr (used_part taken1 mine))
  have frameAway : ∀ a ∈ [(u 2 + 128#64, 16)],
      ∀ r ∈ pairParts (chainman + 2600#64) t.list, Apart a r := fun a inside r within => by
    obtain rfl := List.mem_singleton.mp inside
    exact (gap r within).mono mine
  have frameAway' : ∀ a ∈ [(u 2 + 128#64, 16)],
      ∀ r ∈ dequeParts (u 2 + 184#64) s, Apart a r := fun a inside r within => by
    obtain rfl := List.mem_singleton.mp inside
    exact deque_apart far mine (by region) r within
  have set2 := set1.since stored (by simp) (by simpa using frameAway)
  have queue2 := queue1.since stored (by simp) (by simpa using frameAway')
  have number2 : readLE fin (chainman + 2600#64 + 32#64) 8 = cnt := by
    have header : Copy heap fin (chainman + 2600#64) (chainman + 2600#64) 40 :=
      stored.copy set1.taken fun a inside => frameAway a inside _ (.head _)
    exact (read_copied (copy_slice (o := 32) (k := 8) header (by decide))).trans number1
  have start : Since H [] ((u 2 + 128#64, 16) :: (u 2 - 4096#64, 4096) ::
      (dequeParts (u 2 + 184#64) s ++ pairParts (chainman + 2600#64) t.list)) 0 m fin :=
    (found.parts (T := (u 2 + 128#64, 16) :: (u 2 - 4096#64, 4096) ::
        (dequeParts (u 2 + 184#64) s ++ pairParts (chainman + 2600#64) t.list))
      (List.forall_mem_singleton.mpr ⟨_, .tail _ (.head _), .refl⟩)).before stored
      (List.forall_mem_singleton.mpr ⟨_, .head _, .refl⟩)
  have code' := (code.frozen (same.trans frozen)).chain .receivedBlock
  rv_run code'
  have order : t.list = xs ++ (ys ++ zs) := by rw [split, List.append_assoc]
  refine leads_branch (fun stop => ?_) fun go => ?_
  · rv_run code' 776
    have nodup := pair_nodup set
    have none : ys = [] := by
      cases ys with
      | nil => rfl
      | cons n more =>
        rw [order] at nodup
        have inner := (List.nodup_cons.mp nodup).2
        have out := (List.nodup_cons.mp nodup).1
        refine absurd stop fun same => ?_
        change zs.headD (chainman + 2600#64) = n at same
        have later := (List.nodup_append.mp inner).2.1
        cases zs with
        | nil => exact out (same ▸ by simp)
        | cons z rest =>
          exact (List.nodup_append.mp later).2.2 n List.mem_cons_self z List.mem_cons_self
            same.symm
    subst none
    refine next _ fin s t [] xs [] zs split less equal more (by simpa using queue2) rfl small
      (by simpa using split) set2 (by simpa using number2) (fun r inside => .inl inside) (by simp)
      (start.less (Nat.zero_le _)) (same.trans frozen) (by
        simp only [List.map_nil, List.append_nil]
        rv_fact) (by rv_keeps)
  · cases ys with
    | nil => exact absurd rfl go
    | cons n rest =>
      have length : rest.length + 1 ≤ t.list.length := by
        rw [order, List.length_append, List.length_append, List.length_cons]
        omega
      have still (a : Word) (own : H.taken m a) : H.taken fin a :=
        start.used a own (by simp [Outside])
      have enough : ∃ k, H.room fin (k + (rest.length + 1) * c) := room.imp fun k all => by
        have some : H.room m (k + (rest.length + 1) * c) :=
          room_fewer (n := (t.list.length - (rest.length + 1)) * c) (by
            rwa [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_cancel' length])
        exact start.room _ some
      refine child_loop (xs := xs) (zs := zs) (key := key) (val := val) calls cover live rest n
        cnt s q t _ fin (host.frozen (same.trans frozen)) (code.frozen (same.trans frozen))
        (by change Owned p.readable p.writable 16 (w 2 - 4160#64, 4560); rw [w2]; exact stack)
        (by change H.Owned fin (w 2 - 4160#64) 4560; rw [w2]; exact stored.owned taken1)
        (by change DequeAt p H (w 2 + 184#64) s q fin; rw [w2]; exact queue2)
        (by change ∀ r ∈ (dequeParts (w 2 + 184#64) s).tail, Apart (w 2 - 4160#64, 4560) r
            rw [w2]; exact far)
        set2
        (by change ∀ r ∈ pairParts (chainman + 2600#64) t.list, Apart (w 2 - 4160#64, 4560) r
            rw [w2]; exact gap)
        (by change ∀ a ∈ pairParts (chainman + 2600#64) t.list,
              ∀ b ∈ dequeParts (w 2 + 184#64) s, Apart a b
            rw [w2]; exact cross)
        split number2 enough (by rw [order, List.length_append, List.length_append,
          List.length_cons] at short; omega) small rfl (by rv_fact) (by rv_fact)
        (by rv_fact) (by rv_fact) (by rv_fact)
        fun v last s' t' gone queue3 offset size list set3 number3 parts anew step frozen3 v18
          kept => ?_
      change Keeps [2, 3, 4, 19, 20, 21, 22, 23, 24, 25, 26, 27] v _ at kept
      change DequeAt p H (w 2 + 184#64) s' _ last at queue3
      change ∀ r ∈ dequeParts (w 2 + 184#64) s',
        r ∈ dequeParts (w 2 + 184#64) s ∨ Anew H gone fin r at parts
      change Since H gone ((w 2 - 4096#64, 4096) :: (dequeParts (w 2 + 184#64) s ++
        pairParts (chainman + 2600#64) t.list)) ((rest.length + 1) * c) fin last at step
      rw [w2] at queue3 parts step
      have both : Since H gone ((u 2 + 128#64, 16) :: (u 2 - 4096#64, 4096) ::
          (dequeParts (u 2 + 184#64) s ++ pairParts (chainman + 2600#64) t.list))
          (t.list.length * c) m last := by
        refine Since.less (d := t.list.length * c) ?_ (Nat.le_refl _)
        refine ((start.more (others := gone) (by simp)).join step (fun _ inside => inside)
          fun r inside => .inl ⟨r, .tail _ inside, .refl⟩).less ?_
        rw [Nat.zero_add]
        exact Nat.mul_le_mul_right c length
      refine next v last s' t' gone xs (n :: rest) zs split less equal more queue3 offset size
        list set3 number3 (fun r inside => (parts r inside).imp_right fun new a hit own =>
          new a hit (still a own))
        (fun g inside => ⟨(anew g inside).1, fun a hit own => (anew g inside).2 a hit
          (still a own)⟩)
        both ((same.trans frozen).trans frozen3) v18 (by rv_keeps)

end BtcLean.Impl.ISA.RV64.Chain
