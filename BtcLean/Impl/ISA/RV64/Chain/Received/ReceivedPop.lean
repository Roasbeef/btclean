import BtcLean.Impl.ISA.RV64.Chain.HeaderTable.TableAt
import BtcLean.Impl.ISA.RV64.Chain.MostWork.Anew
import BtcLean.Impl.ISA.RV64.Chain.Received.DequeAt
import BtcLean.Impl.ISA.RV64.Chain.Tips.ChainCode

/-!
  # The next block of the queue in `ReceivedBlockTransactions` of Core on RV64

  Checked claims:
  * `leads_receivedPop`: the loop takes the first block out of the queue.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell x txs at_ : Word}
  {u : Nat → Word} {m : Memory} {post : State → Prop} {s : DequeShape} {rest : List Word}

set_option maxRecDepth 65536 in
/-- At the head of the loop, `ReceivedBlockTransactions` removes the first block of the queue
at `sp + 184`, which is the block in S1, and loads the number of transactions up to it. It
returns the first chunk of the queue if the block was the last one of that chunk. -/
theorem leads_receivedPop (cover : lib.Covers (heapLibrary H)) (host : Host p lib cell m)
    (code : ChainCode p m) (stack : Owned p.readable p.writable 16 (u 2 - 4160#64, 4560))
    (taken : H.Owned m (u 2 - 4160#64) 4560)
    (queue : DequeAt p H (u 2 + 184#64) s (x :: rest) m)
    (far : ∀ q ∈ (dequeParts (u 2 + 184#64) s).tail, Apart (u 2 - 4160#64, 4560) q)
    (start : at_ = coreRV64ReceivedBlockBase + 456#64 ∨
      at_ = coreRV64ReceivedBlockBase + 790#64)
    (u9 : u 9 = x) (u10 : u 10 = s.slot s.offset) (u15 : u 15 = s.chunk 0 + 504#64)
    (shown : Shown p.readable 8 (x + 80#64, 8)) (value : readLE m (x + 80#64) 8 = txs)
    (entry : Apart (u 2 - 4160#64, 4560) (x + 80#64, 8)) (held : H.Owned m (x + 80#64) 8)
    (beside : ∀ q ∈ (dequeParts (u 2 + 184#64) s).tail, Apart q (x + 80#64, 8))
    (next : ∀ (v : Nat → Word) (fin : Memory) (s' : DequeShape) (gone : List (Word × Nat)),
      DequeAt p H (u 2 + 184#64) s' rest fin → s'.table = s.table → s'.size = s.size →
      (∀ q ∈ dequeParts (u 2 + 184#64) s', q ∈ dequeParts (u 2 + 184#64) s) →
      (∀ g ∈ gone, g = (s.chunk 0, 512)) →
      Since H gone [(u 2 - 4096#64, 4096), (u 2 + 200#64, 32)] 0 m fin → Frozen p m fin →
      v 13 = txs → Keeps [2, 3, 4, 9, 19, 20, 21, 22, 23, 24, 25, 26, 27] v u →
      Leads p lib ⟨coreRV64ReceivedBlockBase + 466#64, v, fin⟩ post) :
    Leads p lib ⟨at_, u, m⟩ post := by
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
  have code' := code.chain .receivedBlock
  have small := queue.small
  have first : s.slot s.offset = s.chunk 0 + BitVec.ofNat 64 (8 * s.offset) := by
    rw [DequeShape.slot, Nat.div_eq_of_lt small, Nat.mod_eq_of_lt small]
  have last : s.slot s.offset = s.chunk 0 + 504#64 ↔ s.offset = 63 := by
    rw [first]
    constructor
    · intro same
      have := congrArg BitVec.toNat (BitVec.add_right_inj (s.chunk 0) |>.mp same)
      simp only [BitVec.toNat_ofNat] at this
      omega
    · intro same; rw [same]
  have headChunk : s.chunk 0 ∈ s.chunks := chunk_mem (by have := queue.count; omega)
  have chunkOwn := queue.own _ (chunk_part (d := u 2 + 184#64) headChunk)
  have object := queue.own _ (List.mem_cons_self : (u 2 + 184#64, 80) ∈ dequeParts _ s)
  have objectUsed := queue.used _ (List.mem_cons_self : (u 2 + 184#64, 80) ∈ dequeParts _ s)
  have xAway : Apart (u 2 - 4160#64, 4560) (x + 80#64, 8) := entry
  have plain : s.offset < 63 → ∀ w : Nat → Word, w 2 = u 2 → w 9 = x → w 10 = s.slot s.offset →
      Keeps [2, 3, 4, 9, 19, 20, 21, 22, 23, 24, 25, 26, 27] w u →
      Leads p lib ⟨coreRV64ReceivedBlockBase + 460#64, w, m⟩ post := by
    intro room w w2 w9 w10 kept
    have code' := code.chain .receivedBlock
    rv_run code' 466
    refine leads_pause (known := fun heap => Changes [(u 2 + 184#64 + 16#64, 8)] m heap ∧
      readLE heap (u 2 + 184#64 + 16#64) 8 = s.slot s.offset + 8#64)
      ⟨by region, by rv_fact⟩ ?_
    intro heap ⟨stores, cursor⟩
    have part : Part (u 2 + 184#64 + 16#64, 8) (u 2 + 200#64, 32) := by
      rw [BitVec.add_assoc]; exact .head (by decide)
    have field : Part (u 2 + 200#64, 32) (u 2 - 4160#64, 4560) := by region
    have used : H.Owned m (u 2 + 200#64) 32 := used_part taken field
    have larger : Changes [(u 2 - 4160#64, 4560)] m heap := changes_parts stores
      (List.forall_mem_singleton.mpr ⟨_, List.mem_singleton_self _, part.trans field⟩)
    refine next _ heap { s with offset := s.offset + 1 } [] (queue.popped room stores cursor)
      rfl rfl (fun _ mem => mem) (by simp) ((Since.changes (S := [(u 2 + 200#64, 32)])
        (changes_parts stores (List.forall_mem_singleton.mpr
          ⟨_, List.mem_singleton_self _, part⟩))
        (List.forall_mem_singleton.mpr used)).parts
          (List.forall_mem_singleton.mpr ⟨_, .tail _ (.head _), .refl⟩))
      (changes_frozen larger (List.forall_mem_singleton.mpr stack.write)) (by rv_fact)
      (by rv_keeps)
  have turn : s.offset = 63 → ∀ w : Nat → Word, w 2 = u 2 → w 9 = x →
      Keeps [2, 3, 4, 9, 19, 20, 21, 22, 23, 24, 25, 26, 27] w u →
      Leads p lib ⟨coreRV64ReceivedBlockBase + 794#64, w, m⟩ post := by
    intro full w w2 w9 kept
    have code' := code.chain .receivedBlock
    have chunkValue : readLE m (u 2 + 208#64) 8 = s.chunk 0 := by
      rw [← queue.frontFirst, BitVec.add_assoc]
      rfl
    have block := (queue.blocks _ headChunk).2
    have callee : Owned p.readable p.writable 16 (u 2 - 4096#64, 4096) := by region
    rv_run code'
    refine leads_handed (leads_delete (H := H) (n := 512) cover
      (by exact (by decide : (2938464#64 : Word).toNat % 2 = 0))
      (by change Owned p.readable p.writable 16 (w 2 - 4096#64, 4096); rw [w2]; exact callee)
      (by rv_fact) (by decide)
      (by change H.block m (s.chunk 0) 512; exact block)) host.keep
      fun q heap q2 saves keeps release same => ?_
    change Leads p lib ⟨2938464#64, q, heap⟩ post
    change H.Release [(w 2 - 4096#64, 4096)] m heap (s.chunk 0) 512 at release
    change H.Keeps [(s.chunk 0, 512), (w 2 - 4096#64, 4096)] m heap at keeps
    rw [w2] at release keeps
    have far' : Apart (u 2 - 4096#64, 4096) (s.table, 8 * s.size) :=
      (far _ (List.mem_cons_self : (s.table, 8 * s.size) ∈ _)).mono (by region)
    have across (a : Word) (n : Nat) (t : Word × Nat) (mine : t ∈ dequeParts (u 2 + 184#64) s)
        (part : Part (a, n) t) (one : Apart (s.chunk 0, 512) t)
        (two : Apart (u 2 - 4096#64, 4096) (a, n)) : readLE heap a n = readLE m a n :=
      read_copied fun _ lt => keeps.byte
        (fun _ inside => (queue.used t mine).hit (r := t) (part _ (hits_offset inside)))
        (fun b inside => (List.forall_mem_cons.mpr ⟨one.mono_right part,
          List.forall_mem_singleton.mpr two⟩ :
            ∀ r ∈ [(s.chunk 0, 512), (u 2 - 4096#64, 4096)], Apart r (a, n)) b inside |>.reads) lt
    have apartObject : Apart (s.chunk 0, 512) (u 2 + 184#64, 80) :=
      ((List.pairwise_cons.mp queue.apart).1 _
        (.tail _ (List.mem_map_of_mem (f := fun c => (c, 512)) headChunk))).symm
    have apartTable : Apart (s.chunk 0, 512) (s.table, 8 * s.size) :=
      ((List.pairwise_cons.mp (List.pairwise_cons.mp queue.apart).2).1 _
        (List.mem_map_of_mem (f := fun c => (c, 512)) headChunk)).symm
    have header (o : Nat) (fit : o + 8 ≤ 80) :
        readLE heap (u 2 + 184#64 + BitVec.ofNat 64 o) 8 =
          readLE m (u 2 + 184#64 + BitVec.ofNat 64 o) 8 := by
      have part : Part (u 2 + 184#64 + BitVec.ofNat 64 o, 8) (u 2 + 184#64, 80) :=
        .at_ (s := (u 2 + 184#64, 80)) (BitVec.ofNat 64 o) 8 (by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact fit)
      exact across _ 8 _ List.mem_cons_self part apartObject
        ((by region : Apart (u 2 - 4096#64, 4096) (u 2 + 184#64, 80)).mono_right part)
    obtain ⟨c, c', others, chunks⟩ : ∃ c c' others, s.chunks = c :: c' :: others := by
      have count := queue.count
      rw [full] at count
      match same : s.chunks with
      | [] => rw [same] at count; simp at count
      | [c] => rw [same] at count; simp at count; omega
      | c :: c' :: others => exact ⟨c, c', others, rfl⟩
    have head : s.chunk 0 = c := by simp [DequeShape.chunk, chunks]
    have fits := queue.fits
    have size : s.chunks.length = others.length + 2 := by rw [chunks]; rfl
    have node : readLE heap (u 2 + 224#64) 8 = s.table + BitVec.ofNat 64 (8 * s.base) := by
      have := header 40 (by decide)
      rw [BitVec.add_assoc] at this
      refine this.trans ?_
      rw [← queue.frontNode, BitVec.add_assoc]
    have place : 8 * (s.base + 1) + 8 ≤ 8 * s.size := by omega
    have bound := queue.bound
    have entryPart : Part (s.table + BitVec.ofNat 64 (8 * (s.base + 1)), 8)
        (s.table, 8 * s.size) := entry_part queue (by omega)
    have following : readLE heap (s.table + BitVec.ofNat 64 (8 * (s.base + 1))) 8 = c' := by
      have tableApart : Apart (u 2 - 4096#64, 4096)
          (s.table + BitVec.ofNat 64 (8 * (s.base + 1)), 8) := far'.mono_right entryPart
      refine (across _ 8 _ (.tail _ (.head _)) entryPart apartTable tableApart).trans
        (queue.entries 1 c' ?_)
      simp [chunks]
    have step : BitVec.ofNat 64 (8 * s.base) + 8#64 = BitVec.ofNat 64 (8 * (s.base + 1)) := by
      rw [Nat.mul_add, BitVec.ofNat_add]
    have tableOwn := queue.own _ (.tail _ (.head _) : (s.table, 8 * s.size) ∈ dequeParts _ s)
    have entryOwn : Owned p.readable p.writable 8
        (s.table + BitVec.ofNat 64 (8 * s.base), 16) := by
      have slice := owned_slice tableOwn (o := 8 * s.base) (k := 16) (by omega)
      refine ⟨⟨?_, slice.read⟩, slice.write⟩
      have aligned := tableOwn.aligned
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at aligned ⊢
      omega
    have following' : readLE heap (s.table + (BitVec.ofNat 64 (8 * s.base) + 8#64)) 8 = c' := by
      rw [step]; exact following
    replace code := code.frozen same
    have code' := code.chain .receivedBlock
    rv_run code' 466
    refine leads_pause (known := fun fin => Changes [(u 2 + 200#64, 32)] heap fin ∧
      readLE fin (u 2 + 200#64) 8 = c' ∧ readLE fin (u 2 + 208#64) 8 = c' ∧
      readLE fin (u 2 + 216#64) 8 = c' + 512#64 ∧
      readLE fin (u 2 + 224#64) 8 = s.table + BitVec.ofNat 64 (8 * (s.base + 1)))
      ⟨by region, by rv_fact, by rv_fact, by rv_fact, by
        refine Eq.trans (b := s.table + (BitVec.ofNat 64 (8 * s.base) + 8#64)) (by rv_fact) ?_
        rw [step]⟩ ?_
    intro fin ⟨stores, at16, at24, at32, at40⟩
    have fieldPart : Part (u 2 + 200#64, 32) (u 2 + 184#64, 80) := by region
    have used : H.Owned heap (u 2 + 200#64) 32 := fun i lt => release.taken _
      (used_part objectUsed fieldPart i lt)
      (Nat.not_lt.mp fun hit => apartObject (u 2 + 200#64 + BitVec.ofNat 64 i) (head.symm ▸ hit)
        (fieldPart _ (hits_offset lt)))
    have freed : Since H [(c, 512)] [(u 2 - 4096#64, 4096)] 0 m heap :=
      .release (head ▸ release)
    have together : Since H [(c, 512)] [(u 2 + 184#64 + 16#64, 32), (u 2 - 4096#64, 4096)] 0 m
        fin := by
      have place' : u 2 + 184#64 + 16#64 = u 2 + 200#64 := by rw [BitVec.add_assoc]; rfl
      rw [place']
      refine (freed.parts (List.forall_mem_singleton.mpr ⟨_, .tail _ (.head _), .refl⟩)).join
        (.changes stores (List.forall_mem_singleton.mpr used)) (by simp)
        (List.forall_mem_singleton.mpr (.inl ⟨_, .head _, .refl⟩))
    have callee' : ∀ r ∈ [(u 2 - 4096#64, 4096)], ∀ t ∈ dequeParts (u 2 + 184#64) s,
        Apart r t := by
      refine List.forall_mem_singleton.mpr fun t mem => ?_
      rcases List.mem_cons.mp mem with rfl | mem
      · exact (by region : Apart (u 2 - 4096#64, 4096) (u 2 + 184#64, 80))
      · exact (far t mem).mono (by region)
    have left : DequeAt p H (u 2 + 184#64)
        { s with base := s.base + 1, chunks := c' :: others, offset := 0 } rest fin := by
      refine queue.stepped full chunks together callee' ?_ ?_ ?_ ?_
      · rw [BitVec.add_assoc]; exact at16
      · rw [BitVec.add_assoc]; exact at24
      · rw [BitVec.add_assoc]; exact at32
      · rw [BitVec.add_assoc]; exact at40
    have parts : ∀ q ∈ dequeParts (u 2 + 184#64)
        { s with base := s.base + 1, chunks := c' :: others, offset := 0 },
        q ∈ dequeParts (u 2 + 184#64) s := by
      intro q mem
      refine (List.Sublist.cons_cons _ (.cons_cons _ ?_)).mem mem
      change ((c' :: others).map fun c => (c, 512)).Sublist (s.chunks.map fun c => (c, 512))
      rw [chunks]
      exact .cons _ (List.Sublist.refl _)
    have value' : readLE heap (x + 80#64) 8 = txs := by
      refine (read_copied fun i lt => keeps.byte held (fun b inside => ?_) lt).trans value
      refine (List.forall_mem_cons.mpr ⟨?_, List.forall_mem_singleton.mpr ?_⟩ :
        ∀ r ∈ [(s.chunk 0, 512), (u 2 - 4096#64, 4096)], Apart r (x + 80#64, 8)) b inside
        |>.reads
      · exact beside _ (.tail _ (List.mem_map_of_mem (f := fun c => (c, 512)) headChunk))
      · exact entry.mono (by region)
    have frozen : Frozen p m fin := same.trans (changes_frozen
      (changes_parts (qs := [(u 2 - 4160#64, 4560)]) stores
        (List.forall_mem_singleton.mpr ⟨_, List.mem_singleton_self _, by region⟩))
      (List.forall_mem_singleton.mpr stack.write))
    refine next _ fin _ [(c, 512)] left rfl rfl parts
      (List.forall_mem_singleton.mpr (by rw [head]))
      (together.parts (T := [(u 2 - 4096#64, 4096), (u 2 + 200#64, 32)]) ?_) frozen ?_ ?_
    · refine List.forall_mem_cons.mpr ⟨⟨_, .tail _ (.head _), ?_⟩,
        List.forall_mem_singleton.mpr ⟨_, .head _, .refl⟩⟩
      rw [BitVec.add_assoc]
      exact .refl
    · refine Eq.trans (b := readLE heap (x + 80#64) 8) (by rv_fact) value'
    · intro j mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact q2.trans (kept 2 (by decide))
      all_goals exact (saves _ (by decide)).trans (kept _ (by decide))
  have branch : Leads p lib ⟨if s.slot s.offset = s.chunk 0 + 504#64 then
      coreRV64ReceivedBlockBase + 794#64 else coreRV64ReceivedBlockBase + 460#64, u, m⟩ post := by
    refine leads_branch (fun full => ?_) fun other => ?_
    · exact turn (last.mp full) u rfl u9 fun _ _ => rfl
    · exact plain (by have := mt last.mpr other; omega) u rfl u9 u10 fun _ _ => rfl
  rcases start with rfl | rfl
  · rv_run code'
    exact branch
  · rv_run code'
    exact branch

end BtcLean.Impl.ISA.RV64.Chain
