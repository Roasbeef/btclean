import BtcLean.Impl.ISA.RV64.Decode.ArenaStart
import BtcLean.Impl.ISA.X86.BtcdDecode.ArenaRelease
import BtcLean.Impl.ISA.X86.BtcdDecode.ArenaRewind
import BtcLean.Impl.ISA.X86.BtcdDecode.GoGive
import BtcLean.Impl.ISA.X86.BtcdDecode.TxOpened
import BtcLean.Impl.ISA.X86.BtcdDecode.TxSite

/-!
  # The start of btcd's transaction reader on x86-64

  The function stores its arguments and resets the script buffer. If the buffer has
  more than one chunk, it keeps only the last one.

  Checked claims: `leads_txOpen` runs the function up to the first read.
-/

namespace BtcLean.Impl.ISA.X86.BtcdDecode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE State)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Go (Able Activation Off Given Now Pool)
open BtcLean.Impl.ISA.RV64.Decode (Arena ArenaAt ArenaOwn BufferAt Chunk ChunkAt arenaRanges
  chunkRanges climb climbs_few ranges_append)
open BtcLean.Impl.ISA.X86.Go Wide

variable {G : Program} {S : Given} {r pool : Nat → Word} {m : Memory} {cost spare : Nat}
  {out : (Nat → Word) → Memory → Prop} {s : Arena} {bs : List UInt8} {f : Flags} {fs : Word}

/-- Prove a fact about the current memory and give it a name. -/
theorem leads_know {G : Program} {P : Memory → Prop} {pc fs : Word} {u : Nat → Word} {g : Flags}
    {heap : Memory} {post : State → Prop} (known : P heap)
    (next : P heap → Leads G.p G.lib ⟨pc, u, g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨pc, u, g, heap, fs⟩ post :=
  next known

/-- Move the pool and the state to the current memory. -/
theorem leads_pool {G : Program} {S : Given} {A : Activation} {sp : Word} {depth k : Nat}
    {w l l' new hs : List (Word × Nat)} {m : Memory} {pc fs : Word} {u : Nat → Word} {g : Flags}
    {heap : Memory} {post : State → Prop} (hold : Pool G.base S A sp l hs m)
    (now : Now G.base S A sp depth w l' new k m) (sub : Covered w l) (stores : Changes w m heap)
    (next : Pool G.base S A sp l hs heap → Now G.base S A sp depth w l' new k heap →
      (∀ q ∈ hs, Same q m heap) → Leads G.p G.lib ⟨pc, u, g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨pc, u, g, heap, fs⟩ post :=
  next (hold.stores now.able stores) (now.stores stores) (hold.same sub stores)

/-- The same as `ArenaAt.reset` with the stores in the order of this binary. -/
private theorem _root_.BtcLean.Impl.ISA.RV64.Decode.ArenaAt.reset_up {G : RV64.Go.Program}
    {m : Memory} {a : Word} {s : Arena} (h : ArenaAt G m a s)
    (apart : Apart (a, 72) (s.array, 8 * s.room)) :
    ArenaAt G (storeLE 8 (storeLE 8 m (a + 48#64) 0#64) (a + 56#64) 0#64) a
      { s with off := 0, used := 0 } := by
  have first := h.ptr
  have second := h.count
  have third := h.cap
  have four := h.data
  have five := h.len
  have six := h.space
  have seven := h.alive
  refine ⟨h.self, h.slots, h.few, h.fit, ?_, ?_, ?_, ?_, h.bytes, ?_, ?_, ?_, ?_, ?_, ?_, h.last,
    h.climbs, Nat.zero_le _, le_rfl, Nat.zero_le _⟩
  case refine_4 =>
    intro i lt
    have := h.fit
    exact (Same.read (r := (s.array, 8 * s.room)) (by region) (by region)).trans (h.items i lt)
  all_goals x_fact

/-- The memory with the saved frame pointer and the arguments in their slots. -/
private def openStores (r : Nat → Word) (m : Memory) : Memory :=
  let a := storeLE 8 (storeLE 8 m (r 4 + 18446744073709551608#64) (r 5)) (r 4 + 8#64) (r 0)
  let b := storeLE 4 (storeLE 4 a (r 4 + 32#64) (BitVec.setWidth 64 (BitVec.setWidth 32 (r 7))))
    (r 4 + 36#64) (BitVec.setWidth 64 (BitVec.setWidth 32 (r 6)))
  let c := storeLE 8 (storeLE 8 (storeLE 8 b (r 4 + 64#64) (r 11)) (r 4 + 56#64) 8#64)
    (r 4 + 48#64) 8#64
  storeLE 8 (storeLE 8 (storeLE 8 c (r 4 + 40#64) (r 8)) (r 4 + 24#64) (r 1))
    (r 4 + 16#64) bufferReaderTable

set_option maxRecDepth 65536 in
/-- `leads_rewind` with what happened to the heap. -/
private theorem leads_rewindTold (rt : Runtime G) (pools : ScriptPools G pool)
    (gl : PoolGlobals G S pool) {s : Arena} {front : List Chunk} {c : Chunk}
    (code : Linked G.p BtcdDecodeAMD64.image m) (all : s.chunks = front ++ [c])
    (ready : Ready G S r m [(r 4 + 8#64, 8), (r 0, 72), (s.array, 8 * s.room)]
      (c.ranges ++ chunkRanges front) (G.deep + 88 + 120) (6 * G.fee))
    (able : ∀ t ∈ chunkRanges front, Able G.base S t)
    (pairs : (c.ranges ++ chunkRanges front).Pairwise Apart)
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 8)) (arena : ArenaAt G.base m (r 0) s)
    (chunks : ∀ c ∈ s.chunks, ∃ i, ChunkAt G.base m c i)
    (far : ∀ t ∈ chunkRanges front, Off G.base t) :
    Leads G.p G.lib ⟨btcdAMD64ArenaRewindBase, r, f, m, fs⟩
      (Gave G ⟨btcdAMD64ArenaRewindBase, r, f, m, fs⟩
        [(r 4 + 8#64, 8), (r 0, 72), (s.array, 8 * s.room)] (chunkRanges front) (6 * G.fee)
          fun _ heap => ArenaAt G.base heap (r 0) { s with chunks := [c] } ∧
            G.heap.room m ≤ G.heap.room heap + 6 * G.fee ∧
            ∀ x, G.heap.live m x → ISA.Outside (chunkRanges front) x → G.heap.live heap x) :=
  Leads.mono (leads_rewind rt pools gl code all ready able pairs spill arena chunks far)
    fun _ h => h.told

set_option maxRecDepth 65536 in
/-- The function stores its arguments and resets the script buffer. -/
theorem leads_txOpen (lib : ReaderLibrary G S pool) (args : TxArgs G r)
    (code : Linked G.p BtcdDecodeAMD64.image m)
    (ready : Ready G S r m (txRanges r ++ [(s.array, 8 * s.room)]) (chunkRanges s.chunks)
      (txDepth G + 496) cost)
    (able : ∀ t ∈ chunkRanges s.chunks, Able G.base S t)
    (pairs : (chunkRanges s.chunks).Pairwise Apart) (arena : ArenaAt G.base m (r 11) s)
    (chunks : ∀ c ∈ s.chunks, ∃ i, ChunkAt G.base m c i)
    (far : ∀ t ∈ chunkRanges s.chunks, Off G.base t) (buffer : BufferAt G.base S m (r 1) bs)
    (short : bs.length ≤ 4000000)
    (budget : climb G.base s.size + 8 * (bs.length * G.fee) + 64 * bs.length + spare +
      6 * G.fee ≤ cost)
    (next : ∀ m' t ws cost' k fl u g heap,
      TxOpened G S r m m' s t ws cost cost' spare k fl bs u heap →
      Leads G.p G.lib ⟨btcdAMD64TxDecodeBase + 197#64, u, g, heap, fs⟩
        (Returned G ⟨btcdAMD64TxDecodeBase, r, f, m', fs⟩ ws cost' out)) :
    Leads G.p G.lib ⟨btcdAMD64TxDecodeBase, r, f, m, fs⟩
      (Gave G ⟨btcdAMD64TxDecodeBase, r, f, m, fs⟩ (txRanges r) (arenaRanges s) cost out) := by
  have owned := ready.pool (l := []) (hs := chunkRanges s.chunks) (n := 496)
    (sp := r 4 + 18446744073709551120#64) able
    (fun t mem => away_cons (fun x one two => off_return ready (far t mem) (r 4, 8) (.head _) x
      one two) fun _ one => nomatch one) (by omega) (by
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
  have own₃ : Owned (reads G.p) (writes G.p) 8 (r 11, 72) := arena.self
  unfold txRanges at ready owned
  unfold txDepth at ready
  simp only [List.cons_append, List.nil_append] at ready owned
  xgo_start 488
  xgo_run 197
  have few := climbs_few arena.climbs
  have fit := arena.fit
  have room_few := arena.few
  rw [toInt_small (by omega)]
  have enc : (r 6).setWidth 32 = 2#32 := args.enc
  by_cases one : s.chunks.length ≤ 1
  · rw [ite_eq_left (by omega : ((s.chunks.length : Nat) : Int) ≤ 1)]
    have args' := args
    have apart₁ : Apart (r 11, 72) (s.array, 8 * s.room) := by region
    refine leads_know (P := fun heap => ArenaAt G.base heap (r 11) { s with off := 0, used := 0 })
      ((arena.same (by region) (by region)).reset_up apart₁) fun arena => ?_
    replace now := now.widen (hs := chunkRanges s.chunks)
    refine leads_pool owned now (by region) (by region) fun hold now same => ?_
    refine leads_know (P := fun heap => TxFrame G r (readLE heap (r 4 + 18446744073709551600#64) 8)
      heap) ?_ fun frame => ?_
    · refine ⟨code, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals try simp only [enc]
      all_goals x_fact
      rfl
    refine leads_know (P := fun heap => BufferAt G.base S heap (r 1) bs) ?_ fun buffer' => ?_
    · exact buffer.same (by region)
    replace chunks : ∀ c ∈ s.chunks, ∃ i, ChunkAt G.base _ c i := fun c mem => by
      obtain ⟨i, chunk⟩ := chunks c mem
      exact ⟨i, chunk.same (same _ (List.mem_flatMap.mpr ⟨c, mem, .head _⟩))⟩
    have join : (txFrame r :: txRanges r) ++ [(s.array, 8 * s.room)] =
        [(r 4 + 18446744073709551120#64, 496), (r 4 + 8#64, 64), (r 0, 64), (r 1, 40), (r 8, 8),
          (r 11, 72), (s.array, 8 * s.room)] := rfl
    obtain ⟨now, own⟩ := ArenaOwn.start (ks := txFrame r :: txRanges r)
      (s := { s with off := 0, used := 0 })
      (by rw [join]; refine now.less ?_ ?_ (n' := []) ?_ le_rfl le_rfl <;> region)
      (by rw [join]; exact hold.less (by region)) arena chunks pairs (fun q mem => by
        simp only [txRanges, txFrame, List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> region)
    refine Leads.mono (next m _ (txRanges r ++ [(s.array, 8 * s.room)] ++ chunkRanges s.chunks)
      cost cost _ _ _ _ ⟨fun _ live _ => live, le_rfl, fun q mem x hit => ⟨q, ?_, hit⟩,
        ⟨now, own, frame, ready.link, buffer', ?_, ?_⟩, rfl, ?_, rfl, ?_, ?_, ?_, ?_⟩)
      fun _ h => (h.gave (arenaRanges s)).narrow fun x one two => outside_iff.mpr fun q mem => ?_
    · rw [List.append_assoc] at mem
      exact (List.mem_append.mp mem).elim (fun mem => List.mem_append_left _ (.tail _ mem))
        (List.mem_append_right _)
    · dsimp only
      omega
    · dsimp only
      omega
    · xgo_midway
    iterate 4 x_fact
    · rw [List.append_assoc] at mem
      exact (List.mem_append.mp mem).elim (outside_iff.mp one q) (outside_iff.mp two q)
  · rw [ite_eq_right (by omega : ¬((s.chunks.length : Nat) : Int) ≤ 1)]
    obtain ⟨front, c, all⟩ : ∃ front c, s.chunks = front ++ [c] := by
      obtain none | ⟨front, c, eq⟩ := List.eq_nil_or_concat s.chunks
      · rw [none] at one
        exact absurd (Nat.zero_le 1) one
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
    replace now := now.widen (hs := chunkRanges s.chunks)
    have hold₁ := owned.over (ks := chunkRanges front ++ c.ranges) fun q mem x hit =>
      ⟨q, by rwa [parts], hit⟩
    have hold₂ := owned.over (ks := c.ranges ++ chunkRanges front) fun q mem x hit =>
      ⟨q, by rw [parts]; exact swap.mem_iff.mpr mem, hit⟩
    have apart₁ : Apart (r 11, 72) (s.array, 8 * s.room) := by region
    have small : (chunkRanges front).length = (chunkRanges front).length := rfl
    have keep : ∀ mm, Changes [(r 4 + 18446744073709551120#64, 496), (r 4 + 8#64, 64), (r 0, 64),
        (r 1, 40), (r 8, 8), (r 11, 72), (s.array, 8 * s.room)] m mm →
        G.heap.room m ≤ G.heap.room mm ∧ ∀ x, G.heap.live m x → G.heap.live mm x :=
      fun mm stores => ⟨by
        have := (now.stores stores).room
        dsimp only at this
        omega, (now.stores stores).live⟩
    xgo_run
    apply leads_give (gs := chunkRanges front) (hs := c.ranges) (given' := []) now hold₁ cross
    case call =>
      refine leads_rewindTold lib.rt lib.pools lib.pg (s := { s with off := 0, used := 0 })
        (front := front) (c := c) ?code all ?ready (fun q mem => able q (sub q mem))
        ((swap.pairwise_iff fun h => h.symm).mp (parts ▸ pairs)) ?spill ?arena ?chunks
        fun q mem => far q (sub q mem)
      case ready =>
        refine ready_pool (qs := []) now hold₂ ?rstores ?rlink ?rhigh ?rfree ?rforward ?rlz ?rhz
          ?rtop ?rthread ?rsub ?ruse ?rshows ?rdeep ?rcheap ?rseparate
        all_goals try simp only [↓readPut]
        all_goals xgo_side
      all_goals try simp only [↓readPut]
      case arena =>
        have spilled := arena.same (heap := openStores r m) (by simp only [openStores]; region)
          (by simp only [openStores]; region)
        simp only [openStores] at spilled
        exact (spilled.reset_up apart₁).same (same_store (fun _ _ => rfl) (by region) _)
          (same_store (fun _ _ => rfl) (by region) _)
      case chunks =>
        intro e mem
        obtain ⟨i, chunk⟩ := chunks e mem
        exact ⟨i, chunk.same (by
          exact owned.same (w := [(r 4 + 18446744073709551120#64, 496), (r 4 + 8#64, 64),
            (r 11, 72)]) (m' := _) (by region) (by region) (e.box, 24)
            (List.mem_flatMap.mpr ⟨e, mem, .head _⟩))⟩
      all_goals xgo_side
    case cheap =>
      have := G.fee
      omega
    case off => exact fun q mem => far q (sub q mem)
    case cover =>
      intro x _ off
      rw [List.append_nil]
      exact outside_iff.mpr fun q mem => outside_iff.mp off q (.tail _ (sub q mem))
    case wider =>
      intro x one two
      refine outside_iff.mpr fun q mem => ?_
      exact (List.mem_append.mp (show q ∈ txRanges r ++ arenaRanges s from mem)).elim
        (outside_iff.mp one q) (outside_iff.mp two q)
    case link => rfl
    case home => simp
    case next =>
      intro q g heap htop kept forward now still spares held bytes out frozen
      obtain ⟨arena, room, live⟩ := out
      simp only [BitVec.add_assoc, addLiterals] at htop
      simp only [↓readPut, addLiterals, BitVec.add_assoc] at spares arena
      x_transport frozen
      try simp only [readMemory]
      go_new
      xgo_run 197
      have ranges : chunkRanges [c] = c.ranges := by simp [chunkRanges]
      have pairs' : (chunkRanges [c]).Pairwise Apart := by
        rw [ranges]
        exact (List.pairwise_append.mp (parts ▸ pairs)).2.1
      have back : readLE heap (r 4) 8 = readLE m (r 4) 8 := by x_fact
      refine leads_know (P := fun heap => TxFrame G r
        (readLE heap (r 4 + 18446744073709551600#64) 8) heap) ?_ fun frame => ?_
      · refine ⟨code, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        all_goals x_fact
        all_goals simp [enc]
      have buffer' : BufferAt G.base S heap (r 1) bs := buffer.same (by region)
      obtain ⟨i, chunk⟩ := chunks c (all ▸ List.mem_append_right _ (.head _))
      replace chunk := chunk.same (bytes _ (.head _))
      have join : (txFrame r :: txRanges r) ++ [(s.array, 8 * s.room)] =
          [(r 4 + 18446744073709551120#64, 496), (r 4 + 8#64, 64), (r 0, 64), (r 1, 40),
            (r 8, 8), (r 11, 72), (s.array, 8 * s.room)] := rfl
      obtain ⟨now, own⟩ := ArenaOwn.start (ks := txFrame r :: txRanges r)
        (s := { s with off := 0, used := 0, chunks := [c] })
        (by rw [join]; refine now.less ?_ ?_ (n' := []) ?_ le_rfl le_rfl <;> region)
        (by rw [join, ranges]; exact held.less (by region)) arena
        (List.forall_mem_singleton.mpr ⟨i, chunk⟩) pairs' (fun q mem => by
          simp only [txRanges, txFrame, List.mem_cons, List.not_mem_nil, or_false] at mem
          rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> region)
      refine Leads.mono (next heap _ ((txFrame r :: txRanges r) ++ [(s.array, 8 * s.room)] ++
        c.ranges) (cost - 6 * G.fee) (cost - 6 * G.fee) _ _ _ _
        ⟨fun x use off => ?_, ?_, fun q mem x hit => ⟨q, ?_, hit⟩,
          ⟨?_, own, frame, back ▸ ready.link, buffer', ?_, ?_⟩, rfl, ?_, back, ?_, ?_, ?_, ?_⟩)
        fun _ h => h.gave []
      · refine live x ((keep _ (by region)).2 x use) (outside_iff.mpr fun q mem =>
          outside_iff.mp off q (.tail _ (sub q mem)))
      · have paid := fun stores => (keep _ stores).1.trans room
        have := paid (by region)
        omega
      · rw [List.append_assoc] at mem
        refine (List.mem_append.mp mem).elim (List.mem_append_left _) fun mem =>
          List.mem_append_right _ ?_
        rcases List.mem_cons.mp mem with rfl | mem
        · exact .head _
        · refine .tail _ ?_
          rw [parts]
          exact List.mem_append_right _ mem
      · exact now
      · dsimp only
        omega
      · dsimp only
        omega
      · xgo_midway
      all_goals x_fact
    all_goals xgo_side

end BtcLean.Impl.ISA.X86.BtcdDecode
