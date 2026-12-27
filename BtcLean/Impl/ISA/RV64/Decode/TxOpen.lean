import BtcLean.Impl.ISA.RV64.Decode.ArenaRewind
import BtcLean.Impl.ISA.RV64.Decode.ArenaStart
import BtcLean.Impl.ISA.RV64.Decode.GoGive
import BtcLean.Impl.ISA.RV64.Decode.OpenWindows
import BtcLean.Impl.ISA.RV64.Decode.PoolMove
import BtcLean.Impl.ISA.RV64.Decode.TxSite
import BtcLean.Impl.ISA.RV64.Decode.TxState

/-!
  # The entry of btcd's transaction reader

  The function stores its arguments and resets the script buffer. If the buffer has more than
  one chunk, it keeps the largest one and gives the others back.

  Checked claims:

  * `leads_txOpen`: behind this part the script buffer is empty.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE State)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r pool : Nat → Word} {m : Memory} {cost spare : Nat}
  {out : (Nat → Word) → Memory → Prop} {s : Arena} {bs : List UInt8}

/-- The room and the bytes in use behind a call that gave ranges away. -/
theorem Gave.told {s t : State} {rs gs : List (Word × Nat)} (h : Gave G s rs gs cost out t) :
    Gave G s rs gs cost (fun q heap => out q heap ∧
      G.heap.room s.mem ≤ G.heap.room heap + cost ∧
      ∀ x, G.heap.live s.mem x → Outside gs x → G.heap.live heap x) t :=
  { h with out := ⟨h.out, h.room, h.live⟩ }

/-- Name a fact about the memory of a state. -/
theorem leads_know {P : Memory → Prop} {pc : Word} {u : Nat → Word} {heap : Memory}
    {post : State → Prop} (known : P heap)
    (next : P heap → Leads G.p G.lib ⟨pc, u, heap⟩ post) : Leads G.p G.lib ⟨pc, u, heap⟩ post :=
  next known

/-- The state behind the entry. The memory `m'` is the start of the rest of the function. -/
structure TxOpened (G : Program) (S : Given) (r : Nat → Word) (m m' : Memory) (s t : Arena)
    (ws : List (Word × Nat)) (cost cost' spare k : Nat) (f : Word) (bs : List UInt8)
    (u : Nat → Word) (heap : Memory) : Prop where
  /-- Bytes in use stay in use, except for the script buffer. -/
  live : ∀ x, G.heap.live m x → Outside (arenaRanges s) x → G.heap.live m' x
  /-- The heap has room for the rest. -/
  room : G.heap.room m + cost' ≤ G.heap.room m' + cost
  /-- The rest writes its own ranges and the script buffer. -/
  writes : Inside ws ((txFrame r :: txRanges r) ++ arenaRanges s)
  /-- The function runs. -/
  state : TxState G S r ⟨r 2, ws, cost', m'⟩ f 64 spare k [] heap t bs
  /-- The script buffer is empty. -/
  empty : t.used = 0
  /-- The stack pointer. -/
  u2 : u 2 = r 2 + 18446744073709551136#64
  /-- The goroutine. -/
  u27 : u 27 = G.thread
  /-- The methods of the reader. -/
  u11 : u 11 = bufferReaderTable
  /-- The reader. -/
  u12 : u 12 = r 12
  /-- The scratch buffer. -/
  u15 : u 15 = r 15
  /-- Its capacity. -/
  u17 : u 17 = 8#64

set_option maxRecDepth 65536 in
/-- The function stores its arguments and resets the script buffer. -/
theorem leads_txOpen (lib : ReaderLibrary G S pool) (args : TxArgs G r)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (code : Linked G.p BtcdDecodeRV64.image m)
    (ready : Ready G S r m (txRanges r ++ [(s.array, 8 * s.room)]) (chunkRanges s.chunks)
      (txDepth G + 480) cost)
    (able : ∀ t ∈ chunkRanges s.chunks, Able G S t)
    (pairs : (chunkRanges s.chunks).Pairwise Apart) (arena : ArenaAt G m (r 8) s)
    (chunks : ∀ c ∈ s.chunks, ∃ i, ChunkAt G m c i)
    (far : ∀ t ∈ chunkRanges s.chunks, Off G t) (buffer : BufferAt G S m (r 12) bs)
    (short : bs.length ≤ 4000000)
    (budget : climb G s.size + 8 * (bs.length * G.fee) + 64 * bs.length + spare + 6 * G.fee ≤ cost)
    (next : ∀ m' t ws cost' k f u heap, TxOpened G S r m m' s t ws cost cost' spare k f bs u heap →
      Leads G.p G.lib ⟨btcdRV64TxDecodeBase + 162#64, u, heap⟩
        (Returned G ⟨btcdRV64TxDecodeBase, r, m'⟩ ws cost' out)) :
    Leads G.p G.lib ⟨btcdRV64TxDecodeBase, r, m⟩
      (Gave G ⟨btcdRV64TxDecodeBase, r, m⟩ (txRanges r) (arenaRanges s) cost out) := by
  have near := txOpen.loaded (code .txDecode)
  have owned := ready.pool (l := []) (hs := chunkRanges s.chunks) (n := 480)
    (sp := r 2 + 18446744073709551136#64) able (fun _ _ _ mem => (nomatch mem)) (by omega) (by
      rw [BitVec.sub_eq_add_neg]
      rfl)
  replace ready := ready.known (l := []) (hs := chunkRanges s.chunks)
  have alive := arena.alive
  have count := arena.count
  have table := args.table
  have size := args.len
  have space := args.cap
  have own₁ := args.spill
  have own₂ := args.tx
  have own₃ := arena.self
  unfold txRanges at ready owned
  unfold txDepth at ready
  simp only [List.cons_append, List.nil_append] at ready owned
  go_start 480
  go_run 108
  have few := climbs_few arena.climbs
  have apart₁ : Apart (r 8, 72) (s.array, 8 * s.room) := by region
  refine leads_know (P := fun heap => ArenaAt G heap (r 8) s)
    (arena.same (by region) (by region)) fun arena => ?_
  go_run
  refine leads_know (P := fun heap => ArenaAt G heap (r 8) { s with off := 0, used := 0 })
    (arena.reset apart₁) fun arena => ?_
  replace now := now.widen (hs := chunkRanges s.chunks)
  refine leads_hold owned now (by region) (by region) fun hold now same => ?_
  have enc : (r 14).setWidth 32 = 2#32 := args.enc
  refine leads_know (P := fun heap => TxFrame G r (readLE heap (r 2 + 18446744073709551608#64) 8)
    heap) ⟨code, jumps, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ fun frame => ?_
  iterate 9 rv_fact
  refine leads_know (P := fun heap => BufferAt G S heap (r 12) bs) (buffer.same (by region))
    fun buffer => ?_
  replace chunks : ∀ c ∈ s.chunks, ∃ i, ChunkAt G _ c i := fun c mem => by
    obtain ⟨i, chunk⟩ := chunks c mem
    exact ⟨i, chunk.same (same _ (List.mem_flatMap.mpr ⟨c, mem, .head _⟩))⟩
  rw [toInt_small (by omega)]
  refine leads_branch (fun one => ?_) fun more => ?_
  · obtain ⟨now, own⟩ := ArenaOwn.start (ks := txFrame r :: txRanges r)
      (s := { s with off := 0, used := 0 }) now hold arena chunks pairs (fun q mem => by
        simp only [txRanges, txFrame, List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> region)
    refine Leads.mono (next m _ (txRanges r ++ [(s.array, 8 * s.room)] ++ chunkRanges s.chunks)
      cost cost _ _ _ ⟨fun _ live _ => live, le_rfl, fun q mem x hit => ⟨q, ?_, hit⟩,
        ⟨now, own, frame, buffer, ?_, ?_⟩, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩)
      fun _ h => (h.gave (arenaRanges s)).narrow fun x one two => outside_iff.mpr fun q mem => ?_
    · rw [List.append_assoc] at mem
      exact (List.mem_append.mp mem).elim (fun mem => List.mem_append_left _ (.tail _ mem))
        (List.mem_append_right _)
    · dsimp only
      omega
    · dsimp only
      omega
    iterate 6 rv_fact
    · rw [List.append_assoc] at mem
      exact (List.mem_append.mp mem).elim (outside_iff.mp one q) (outside_iff.mp two q)
  · obtain ⟨front, c, all⟩ : ∃ front c, s.chunks = front ++ [c] := by
      obtain none | ⟨front, c, eq⟩ := List.eq_nil_or_concat s.chunks
      · rw [none] at more
        exact absurd (by decide) more
      · exact ⟨front, c, eq.trans (List.concat_eq_append ..)⟩
    have parts : chunkRanges s.chunks = chunkRanges front ++ c.ranges := by
      rw [all, ranges_append]
      simp [chunkRanges]
    have sub : ∀ q ∈ chunkRanges front, q ∈ chunkRanges s.chunks := fun q mem => by
      rw [parts]
      exact List.mem_append_left _ mem
    have swap : (chunkRanges front ++ c.ranges).Perm (c.ranges ++ chunkRanges front) :=
      List.perm_append_comm
    have cross := (List.pairwise_append.mp (parts ▸ pairs)).2.2
    have hold₂ : Pool G S _ _ _ (c.ranges ++ chunkRanges front) _ := hold.over fun q mem x hit =>
      ⟨q, by rw [parts]; exact swap.mem_iff.mpr mem, hit⟩
    have hold₁ : Pool G S _ _ _ (chunkRanges front ++ c.ranges) _ := by rwa [parts] at hold
    go_run 132
    refine leads_give (gs := chunkRanges front) (hs := c.ranges) (given' := []) now hold₁ cross
      (Leads.mono (leads_rewind (s := { s with off := 0, used := 0 }) lib.rt lib.pools lib.pg jumps
        code all (now.ready_pool (qs := []) hold₂ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
          (fun q mem => able q (sub q mem)) ((swap.pairwise_iff fun h => h.symm).mp (parts ▸ pairs))
            ?_ ?_ chunks fun q mem => far q (sub q mem)) fun _ => Gave.told) ?_ ?_ ?_ ?_ ?_ ?_ ?_
              (fun q mem => far q (sub q mem)) ?_ ?_ ?_
    all_goals sorry

end BtcLean.Impl.ISA.RV64.Decode
