import BtcLean.Impl.ISA.RV64.Chain.Received.ReceivedLoop
import BtcLean.Impl.ISA.RV64.Chain.Received.ReceivedParent
import BtcLean.Impl.ISA.RV64.Chain.Received.ReceivedQueue
import BtcLean.Impl.ISA.RV64.Chain.Received.ReceivedStart
import BtcLean.Impl.ISA.RV64.WideFixed

/-!
  # Core's `ReceivedBlockTransactions` on RV64

  Core v28.0 calls this function when it has stored the transactions of a block. The function
  records the number of transactions, the position of the block and its new status in the block
  index entry, and it adds the entry to the set of changed entries.

  If the previous block has all its predecessors, or if there is no previous block, the function
  then numbers the block and each block that waited for it, in the order of a queue, and offers
  each of them as a candidate for the best chain. Otherwise it puts the block into the map of the
  waiting blocks, if the previous block has a valid header.

  `own` gives the number of transactions of each block, and `key` and `val` give the block that a
  node of the map waits for and the block that waits. The memory that the function may write is
  the stack, the main lock, the arrival counter, the known entries, both sets and the map.

  Checked claims:
  * `leads_receivedBlockTransactions`: the run of the whole function if the previous block has
    all its predecessors. The candidates are the old ones and each block of `drain` that does not
    come before the tip of the active chain. The blocks of `stuck` still wait.
  * `leads_receivedBlockTransactionsWaiting`: the run of the whole function if a predecessor is
    missing. No candidate is added.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)}
  {cell block e pos begin_ end_ par seg f g : Word} {own key val : Word → Word}
  {K : ChainPlace} {V : ChainView} {t : Shape} {r : Nat → Word} {m : Memory} {c n : Nat}

/-- What holds before the call, apart from the previous block. `begin_` and `end_` bound the
transactions of the block, `pos` points to its position on disk, and `par` points to the
consensus parameters with the SegWit height `seg`. -/
structure ReceivedCall (p : Permissions) (lib : Library) (H : Heap (Data p))
    (cell block e pos begin_ end_ par seg f g : Word) (own key val : Word → Word)
    (K : ChainPlace) (V : ChainView) (t : Shape) (n c : Nat) (r : Nat → Word) (m : Memory) :
    Prop where
  /-- The functions of the C++ library. -/
  calls : ReceivedCalls p lib H K c
  /-- The functions of the sets and of the heap. -/
  cover : TipCover p lib H
  /-- The stack guard and the library. -/
  host : Host p lib cell m
  /-- The code is in memory. -/
  code : ChainCode p m
  /-- The return address is even. -/
  link : (r 1).toNat % 2 = 0
  /-- The stack. -/
  stack : Owned p.readable p.writable 16 (r 2 - 4672#64, 4672)
  /-- The chain selection. -/
  here : SelectionAt p H (r 2 - 4672#64, 4672) K V m
  /-- The lock and the other data, apart from the chain selection and the stack. -/
  site : ReceivedSite p lib H f g (r 2 - 4672#64, 4672) K V
    (pairParts (K.chainman + 2600#64) t.list) m
  /-- The map of the waiting blocks. -/
  map : PairsAt p H (K.chainman + 2600#64) t key val m
  /-- The number of its nodes. -/
  count : readLE m (K.chainman + 2600#64 + 32#64) 8 = BitVec.ofNat 64 t.list.length
  /-- The arrival counter. -/
  counter : readLE m (K.chainman + 3220#64) 4 = BitVec.ofNat 64 n
  /-- The `BlockManager` is a part of the `ChainstateManager`. -/
  manager : K.manager = K.chainman + 2048#64
  /-- The header of the map is not at the null address. -/
  live : K.chainman + 2600#64 ≠ 0#64
  /-- The first argument. -/
  r10 : r 10 = K.chainman
  /-- The second argument, the block. -/
  r11 : r 11 = block
  /-- The third argument, the entry. -/
  r12 : r 12 = e
  /-- The fourth argument, the position. -/
  r13 : r 13 = pos
  /-- The program may read the vector of transactions. -/
  vtx : Shown p.readable 8 (block + 80#64, 16)
  /-- Its start. -/
  first : readLE m (block + 80#64) 8 = begin_
  /-- Its end. -/
  last : readLE m (block + 88#64) 8 = end_
  /-- The program may read the position. -/
  place : Shown p.readable 4 (pos, 8)
  /-- The program may write the entry. -/
  entry : Owned p.readable p.writable 8 (e, 152)
  /-- The entry is known. -/
  known : e ∈ K.known
  /-- It is not a candidate yet. -/
  other : e ∉ V.tips.list.map V.key
  /-- The position is not on the stack. -/
  posOff : Apart (r 2 - 4672#64, 4672) (pos, 8)
  /-- It is not in the entry. -/
  posOff' : Apart (e, 152) (pos, 8)
  /-- The previous block is known and it is another block. -/
  parent : K.tree.prev e ≠ 0#64 → K.tree.prev e ∈ K.known ∧ K.tree.prev e ≠ e
  /-- The block has no number for its chain yet, or the right one. -/
  settled : K.tree.txs e = 0#64 ∨ K.tree.txs e = countAt own K.tree.prev K.tree.txs e
  /-- The program may read the pointer to the consensus parameters. -/
  params : Shown p.readable 8 (K.chainman + 1832#64, 8)
  /-- The pointer. -/
  value : readLE m (K.chainman + 1832#64) 8 = par
  /-- The pointer is not on the stack. -/
  paramsOff : Apart (r 2 - 4672#64, 4672) (K.chainman + 1832#64, 8)
  /-- It is not in the entry. -/
  paramsOff' : Apart (e, 152) (K.chainman + 1832#64, 8)
  /-- The program may read the SegWit height. -/
  segwit : Shown p.readable 4 (par + 136#64, 4)
  /-- The SegWit height. -/
  height : readLE m (par + 136#64) 4 = seg
  /-- It is not on the stack. -/
  segOff : Apart (r 2 - 4672#64, 4672) (par + 136#64, 4)
  /-- It is not in the entry. -/
  segOff' : Apart (e, 152) (par + 136#64, 4)
  /-- `own e` is the number of transactions in the vector. -/
  number : own e = (((end_ - begin_).sshiftRight 4).setWidth 32).setWidth 64

variable (p lib H cell block e pos begin_ end_ par seg f g own key val K V t n c r m)

/-- The new status of the entry. -/
def receivedEntry : Word :=
  receivedStatus (decide ((seg.setWidth 32).toInt ≤ ((K.tree.height e).setWidth 32).toInt))
    (V.status e)

variable {p lib H cell block e pos begin_ end_ par seg f g own key val K V t n c r m}

/-- The fields that the function writes into the entry, and the set of changed entries. -/
def EntryReceived (own : Word → Word) (e pos st : Word) (W : ChainView) (m fin : Memory) : Prop :=
  W.status e = st ∧ e ∈ W.changed.list.map W.changedKey ∧ readLE fin (e + 72#64) 4 = own e ∧
    readLE fin (e + 28#64) 4 = readLE m pos 4 ∧
    readLE fin (e + 32#64) 4 = readLE m (pos + 4#64) 4 ∧ readLE fin (e + 36#64) 4 = 0#64

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
-- One proof joins the start, the queue, the loop and the return of the function.
/-- If there is no previous block or the previous block has all its predecessors,
`ReceivedBlockTransactions` returns with these facts. It numbers the block `e` and each block
that waited for it, in the order `drain`, each one with its number of transactions and the next
arrival number. The candidates are the old ones and each of these blocks that does not come
before the tip of the active chain. The blocks `stuck` still wait in the map. -/
theorem leads_receivedBlockTransactions
    (call : ReceivedCall p lib H cell block e pos begin_ end_ par seg f g own key val K V t n c
      r m)
    (complete : K.tree.prev e = 0#64 ∨ K.tree.txs (K.tree.prev e) ≠ 0#64)
    (few : n + t.list.length + 1 < 2 ^ 31) (short : t.list.length + 1 < 2 ^ 24)
    (nodup : (e :: t.list.map val).Nodup)
    (blocks : ∀ y ∈ t.list.map val, y ∈ K.known ∧ y ∉ V.tips.list.map V.key ∧
      readLE m (y + 72#64) 4 = own y ∧ Owned p.readable p.writable 8 (y, 152) ∧
        K.tree.txs y = 0#64)
    (links : ∀ a ∈ t.list, K.tree.prev (val a) = key a)
    (tip : ∀ k, V.active.getLast? = some k → k ∈ K.known ∧ k ∉ e :: t.list.map val)
    (room : ∃ k, H.room m (k + 3 + (1 + t.list.length) * (c + 1 + t.list.length * c))) :
    let D := drain (t.list.map fun a => (key a, val a)) [e]
    let K' := K.numbers (counted own K.tree.prev K.tree.txs D) (numbered K.tree.ranks.turn n D)
    Leads p lib ⟨coreRV64ReceivedBlockBase, r, m⟩
      (Handed H ⟨coreRV64ReceivedBlockBase, r, m⟩
        (receivedParts (r 2 - 4672#64, 4672) K V (pairParts (K.chainman + 2600#64) t.list))
        fun _ fin => ∃ (W : ChainView) (t' : Shape),
          SelectionAt p H (r 2 - 4672#64, 4672) K' W fin ∧ W.active = V.active ∧
          EntryReceived own e pos (receivedEntry e seg K V) W m fin ∧
          (∀ y, y ∈ W.tips.list.map W.key ↔
            y ∈ V.tips.list.map V.key ∨ y ∈ D ∧ ¬Behind K' V y) ∧
          PairsAt p H (K.chainman + 2600#64) t' key val fin ∧
          (t'.list.map fun a => (key a, val a)) =
            stuck (t.list.map fun a => (key a, val a)) [e] ∧
          readLE fin (K.chainman + 2600#64 + 32#64) 8 = BitVec.ofNat 64 t'.list.length ∧
          readLE fin (K.chainman + 3220#64) 4 = BitVec.ofNat 64 (n + D.length)) := by
  intro D K'
  have here := call.here
  have around := call.site
  have known := call.known
  have eown : (e, 152) ∈ selectionParts (r 2 - 4672#64, 4672) K V := by
    simp [selectionParts, known]
  have spart : (r 2 - 4672#64, 4672) ∈ selectionParts (r 2 - 4672#64, 4672) K V := .head _
  have taken : H.Owned m (r 2 - 4672#64) 4672 := here.used _ spart
  obtain ⟨_, _, _, _, _, s6⟩ := here.below
  have room1 : ∃ k, H.room m (k + 1) := room.imp fun k all =>
    room_fewer (n := k + 3 + (1 + t.list.length) * (c + 1 + t.list.length * c) - (k + 1)) (by
      rwa [Nat.add_sub_cancel' (by omega)])
  have settled : K.tree.txs e = 0#64 ∨ K.tree.txs e =
      countAt (fun _ => ((end_ - begin_).sshiftRight 4).setWidth 32 |>.setWidth 64) K.tree.prev
        K.tree.txs e := by
    rw [countAt, ← call.number]
    exact call.settled
  refine leads_receivedStart (block := block) (e := e) (pos := pos) (begin_ := begin_)
    (end_ := end_) (par := par) (seg := seg) call.cover call.host call.code call.manager
    call.stack taken here call.r10 call.r11 call.r12 call.r13 call.vtx call.first call.last
    call.place call.entry known call.other call.posOff call.posOff' call.parent settled
    call.params call.value call.paramsOff call.paramsOff' call.segwit call.height call.segOff
    call.segOff' room1 fun v fin1 dirty key' cost kind found here1 ntx at28 at32 at36 step1
    same1 v2 v9 v21 v25 saved canary s1 s8 s9 s18 s19 s20 s21 s22 s23 s24 s25 s26 => ?_
  obtain ⟨u2, hu2⟩ : ∃ u2 : Word, u2 = r 2 - 400#64 := ⟨_, rfl⟩
  have S : (r 2 - 4672#64, 4672) = (u2 - 4272#64, 4672) := by
    rw [hu2]
    congr 1
    bv_omega
  rw [← hu2] at v2
  obtain ⟨V1, hV1⟩ : ∃ V1 : ChainView, V1 = { V with
      status := Function.update V.status e (receivedEntry e seg K V)
      changed := dirty, changedKey := key' } := ⟨_, rfl⟩
  have here1' : SelectionAt p H (r 2 - 4672#64, 4672) K V1 fin1 := by rw [hV1]; exact here1
  have tips1 : V1.tips = V.tips ∧ V1.key = V.key ∧ V1.active = V.active := by
    rw [hV1]; exact ⟨rfl, rfl, rfl⟩
  have fresh : ∀ q ∈ setParts (K.manager + 128#64) dirty.list,
      q ∈ setParts (K.manager + 128#64) V.changed.list ∨ Unused H m q := by
    rcases kind with ⟨rfl, _, _⟩ | ⟨⟨_, a, perm, new⟩, _⟩
    · exact fun _ mem => .inl mem
    intro q mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact .inl (.head _)
    obtain ⟨y, among, rfl⟩ := List.mem_map.mp mem
    rcases List.mem_cons.mp (perm.mem_iff.mp among) with rfl | among
    · exact .inr new
    · exact .inl (.tail _ (List.mem_map_of_mem (f := fun x => (x, 40)) among))
  have selected : ∀ b ∈ selectionParts (r 2 - 4672#64, 4672) K V1,
      b ∈ selectionParts (r 2 - 4672#64, 4672) K V ∨ Unused H m b := by
    intro b mem
    rw [hV1] at mem
    simp only [selectionParts, List.mem_cons, List.mem_append] at mem ⊢
    rcases mem with one | one | one | one | one | one | one
    · exact .inl (.inl one)
    · exact .inl (.inr (.inl one))
    · exact .inl (.inr (.inr (.inl one)))
    · exact .inl (.inr (.inr (.inr (.inl one))))
    · exact .inl (.inr (.inr (.inr (.inr (.inl one)))))
    · rcases fresh b one with old | new
      · exact .inl (.inr (.inr (.inr (.inr (.inr (.inl old))))))
      · exact .inr new
    · exact .inl (.inr (.inr (.inr (.inr (.inr (.inr one))))))
  have mapUsed : ∀ a ∈ pairParts (K.chainman + 2600#64) t.list, H.Owned m a.1 a.2 :=
    call.map.used
  have mapOff1 : ∀ a ∈ pairParts (K.chainman + 2600#64) t.list,
      ∀ b ∈ selectionParts (r 2 - 4672#64, 4672) K V1, Apart a b := by
    intro a within b mem
    rcases selected b mem with old | new
    · exact around.aside a within b old
    · exact (new.apart (mapUsed a within)).symm
  -- A range in use that is clear of the writes of the start keeps its bytes.
  have dirtyOff : ∀ q ∈ setParts (K.manager + 128#64) V.changed.list,
      q ∈ selectionParts (r 2 - 4672#64, 4672) K V := fun q mem => by
    simp [selectionParts, mem]
  have keep1 {a : Word} {l : Nat} (owned : H.Owned m a l)
      (stacked : Apart (r 2 - 4672#64, 4672) (a, l)) (entry : Apart (e, 152) (a, l))
      (changed : ∀ q ∈ setParts (K.manager + 128#64) V.changed.list, Apart q (a, l)) :
      Copy m fin1 a a l := fun _ lt => by
    refine step1.keeps.byte owned (fun q mem => Apart.reads (a := q.1) (n := q.2)
      (r := (a, l)) ?_) lt
    rcases List.mem_cons.mp mem with rfl | mem
    · exact stacked
    rcases List.mem_cons.mp mem with rfl | mem
    · exact entry
    · exact changed q mem
  have map1 : PairsAt p H (K.chainman + 2600#64) t key val fin1 :=
    call.map.since step1 (by simp) fun q mem b within => by
      rcases List.mem_cons.mp mem with rfl | mem
      · exact (around.aside b within _ spart).symm
      rcases List.mem_cons.mp mem with rfl | mem
      · exact (around.aside b within _ eown).symm
      · exact (around.aside b within _ (dirtyOff q mem)).symm
  have stackUsed : H.Owned fin1 (r 2 - 4672#64) 4672 := step1.owned taken
  have low : Part (u2 - 4160#64, 4560) (r 2 - 4672#64, 4672) := by rw [S]; region
  have old1 := here1'.entries e known
  have eown1 : (e, 152) ∈ selectionParts (r 2 - 4672#64, 4672) K V1 := by
    simp [selectionParts, known]
  have above (some : K.tree.prev e ≠ 0#64) :
      Shown p.readable 8 (K.tree.prev e + 80#64, 8) ∧
        Shown p.readable 4 (K.tree.prev e + 88#64, 4) ∧
          readLE fin1 (K.tree.prev e + 80#64) 8 = K.tree.txs (K.tree.prev e) ∧
            readLE fin1 (K.tree.prev e + 88#64) 4 = V1.status (K.tree.prev e) := by
    have entry := here1'.entries _ (call.parent some).1
    have shown := entry.shown
    exact ⟨by region, by region, entry.txs, entry.status⟩
  have link : Shown p.readable 8 (e + 8#64, 8) := by
    have shown := old1.shown
    region
  have roomParent : ∃ k, H.room fin1 (k + c) := room.imp fun k all => by
    have big : (1 + t.list.length) * (c + 1 + t.list.length * c) =
        (c + 1 + t.list.length * c) + t.list.length * (c + 1 + t.list.length * c) := by
      rw [Nat.add_mul, Nat.one_mul]
    have := step1.room (k + 2 + (1 + t.list.length) * (c + 1 + t.list.length * c)) (by
      rwa [show k + 2 + (1 + t.list.length) * (c + 1 + t.list.length * c) + 1 =
        k + 3 + (1 + t.list.length) * (c + 1 + t.list.length * c) by omega])
    refine room_fewer (n := 3 + t.list.length * c +
      t.list.length * (c + 1 + t.list.length * c)) ?_
    rwa [show k + c + (3 + t.list.length * c +
      t.list.length * (c + 1 + t.list.length * c)) =
        k + 2 + (1 + t.list.length) * (c + 1 + t.list.length * c) by rw [big]; omega]
  refine leads_receivedParent (K := K) (chainman := K.chainman) (e := e)
    (prev := K.tree.prev e) (txs := K.tree.txs (K.tree.prev e))
    (st := V1.status (K.tree.prev e)) (t := t) (key := key) (val := val) call.calls
    (call.host.frozen same1) (call.code.frozen same1)
    (by rw [v2]; exact (by rw [hu2]; have := call.stack; region :
      Owned p.readable p.writable 16 (u2 - 4160#64, 4560)))
    (by rw [v2]; exact used_part stackUsed low) map1
    (by rw [v2]; exact fun q mem => ((mapOff1 q mem _ (.head _)).mono_right low).symm)
    roomParent v9 v21 v25 link old1.prev above
    (fun _ w w2 w9 w21 w25 kept => ?queue)
    (fun some none => absurd none (complete.resolve_left some))
  rw [v2] at w2
  -- The queue with the block.
  have room2 : ∃ k, H.room fin1 (k + 2) := room.imp fun k all => by
    refine room_fewer (n := (1 + t.list.length) * (c + 1 + t.list.length * c)) ?_
    refine step1.room _ ?_
    rwa [show k + 2 + (1 + t.list.length) * (c + 1 + t.list.length * c) + 1 =
      k + 3 + (1 + t.list.length) * (c + 1 + t.list.length * c) by omega]
  refine leads_receivedQueue (e := e) (chainman := K.chainman) call.cover
    (call.host.frozen same1) (call.code.frozen same1)
    (by rw [w2]; exact (by rw [hu2]; have := call.stack; region :
      Owned p.readable p.writable 16 (u2 - 4160#64, 4560)))
    (by rw [w2]; exact used_part stackUsed low) room2 w9 w21 w25
    fun x fin2 table chunk queue2 newTable newChunk held step2 same2 _ x2 x9 x10 x15 x19 x20
      x21 x22 x23 x24 x25 kept2 => ?_
  rw [w2] at queue2 held step2 x2 x23 x24
  obtain ⟨s, hs⟩ : ∃ s : DequeShape, s = ⟨table, 8, 3, [chunk], 0⟩ := ⟨_, rfl⟩
  rw [← hs] at queue2
  have tail : ∀ q ∈ (dequeParts (u2 + 184#64) s).tail, Unused H fin1 q := by
    rw [hs]
    intro q mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact newTable
    obtain rfl := List.mem_singleton.mp mem
    exact newChunk
  have word : Part (u2 + 48#64, 8) (r 2 - 4672#64, 4672) := by rw [S]; region
  have old2 : Part (u2 - 4160#64, 4424) (r 2 - 4672#64, 4672) := by rw [S]; region
  have here2 : SelectionAt p H (r 2 - 4672#64, 4672) K V1 fin2 :=
    here1'.quiet step2 (List.forall_mem_singleton.mpr old2)
  have value2 := (here2.entries e known).txs
  have part80 : Part (e + 80#64, 8) (e, 152) :=
    .at_ (s := (e, 152)) 80#64 8 (Nat.le_of_ble_eq_true rfl)
  have entryOff : Apart (r 2 - 4672#64, 4672) (e, 152) := s6 e known
  have shown2 : Shown p.readable 8 (e + 80#64, 8) := by
    have shown := old1.shown
    region
  have x10' : x 10 = s.slot s.offset := by
    rw [x10, hs]
    simp [DequeShape.slot, DequeShape.chunk]
  have x15' : x 15 = s.chunk 0 + 504#64 := by
    rw [x15, hs]
    rfl
  have host2 := call.host.frozen (same1.trans same2)
  refine leads_receivedPop (H := H) (s := s) (x := e) (rest := [])
    (txs := K.tree.txs e) call.cover.heaps host2 (call.code.frozen (same1.trans same2))
    (by rw [x2]; exact (by rw [hu2]; have := call.stack; region :
      Owned p.readable p.writable 16 (u2 - 4160#64, 4560)))
    (by rw [x2]; exact step2.owned (used_part stackUsed low)) (by rw [x2]; exact queue2)
    (by rw [x2]; exact fun q mem => (tail q mem).apart (used_part stackUsed low) |>.symm)
    (.inl rfl) x9 x10' x15' shown2 value2
    (by rw [x2]; exact (entryOff.mono low).mono_right part80)
    (used_part (here2.used _ eown1) part80)
    (by
      rw [x2]
      exact fun q mem => (tail q mem).apart (used_part (here1'.used _ eown1) part80))
    fun y fin3 s' gone queue3 _ size' parts3 released step3 same3 y13 kept3 => ?_
  rw [x2] at queue3 parts3 step3
  have front : Part (u2 + 200#64, 32) (r 2 - 4672#64, 4672) := by rw [S]; region
  have callee : Part (u2 - 4096#64, 4096) (r 2 - 4672#64, 4672) := by rw [S]; region
  have chunkTail : (s.chunk 0, 512) ∈ (dequeParts (u2 + 184#64) s).tail := by
    rw [hs]
    exact .tail _ (.head _)
  have step13 : Since H gone [(u2 - 4160#64, 4424), (u2 - 4096#64, 4096), (u2 + 200#64, 32)]
      (2 + 0) fin1 fin3 :=
    (step2.parts (T := [(u2 - 4160#64, 4424), (u2 - 4096#64, 4096), (u2 + 200#64, 32)])
      (List.forall_mem_singleton.mpr ⟨_, .head _, .refl⟩)).also step3
      (List.forall_mem_cons.mpr ⟨.of_part (.tail _ (.head _)) .refl,
        List.forall_mem_singleton.mpr (.of_part (.tail _ (.tail _ (.head _))) .refl)⟩)
  have inStack : ∀ q ∈ [(u2 - 4160#64, 4424), (u2 - 4096#64, 4096), (u2 + 200#64, 32)],
      Part q (r 2 - 4672#64, 4672) :=
    List.forall_mem_cons.mpr ⟨old2, List.forall_mem_cons.mpr
      ⟨callee, List.forall_mem_singleton.mpr front⟩⟩
  have goneNew : ∀ b ∈ gone, Unused H fin1 b ∧ 0 < b.2 := fun b mem => by
    rw [released b mem]
    exact ⟨tail _ chunkTail, Nat.le_of_ble_eq_true rfl⟩
  have keep13 {a : Word} {l : Nat} (owned : H.Owned fin1 a l)
      (writes : ∀ q ∈ [(u2 - 4160#64, 4424), (u2 - 4096#64, 4096), (u2 + 200#64, 32)],
        Apart q (a, l)) : Copy fin1 fin3 a a l := fun _ lt => by
    refine step13.keeps.byte owned (fun q mem => Apart.reads (a := q.1) (n := q.2)
      (r := (a, l)) ?_) lt
    rcases List.mem_append.mp mem with mem | mem
    · exact (goneNew q mem).1.apart owned
    · exact writes q mem
  have stacked13 {a : Word} {l : Nat} (stacked : Apart (r 2 - 4672#64, 4672) (a, l)) :
      ∀ q ∈ [(u2 - 4160#64, 4424), (u2 - 4096#64, 4096), (u2 + 200#64, 32)], Apart q (a, l) :=
    fun q mem => stacked.mono (inStack q mem)
  -- A range in use that is clear of the stack, the entry and the changed entries.
  have keep3 {a : Word} {l : Nat} (owned : H.Owned m a l)
      (stacked : Apart (r 2 - 4672#64, 4672) (a, l)) (entry : Apart (e, 152) (a, l))
      (changed : ∀ q ∈ setParts (K.manager + 128#64) V.changed.list, Apart q (a, l)) :
      Copy m fin3 a a l :=
    copy_trans (keep13 (step1.owned owned) (stacked13 stacked))
      (keep1 owned stacked entry changed)
  have pointer3 : Copy m fin3 (K.chainman + 16#64) (K.chainman + 16#64) 8 :=
    keep3 around.pointer around.site.above (around.fixed _ eown).2.symm
      fun q mem => (around.fixed q (dirtyOff q mem)).2.symm
  have counter3 : Copy m fin3 (K.chainman + 3220#64) (K.chainman + 3220#64) 4 :=
    keep3 around.counter (around.fixed _ spart).1.symm (around.fixed _ eown).1.symm
      fun q mem => (around.fixed q (dirtyOff q mem)).1.symm
  have own3 {a : Word} {l : Nat} (owned : H.Owned m a l) : H.Owned fin3 a l := fun i lt =>
    step13.used _ (step1.owned owned i lt) (outside_iff.mpr fun b mem hit =>
      (goneNew b mem).1 _ hit (step1.owned owned i lt))
  have used1 {b : Word × Nat} (mem : b ∈ selectionParts (r 2 - 4672#64, 4672) K V1) :
      H.Owned fin1 b.1 b.2 := here1'.used b mem
  have here3 : SelectionAt p H (r 2 - 4672#64, 4672) K V1 fin3 :=
    here1'.across step13 (fun b mem => (goneNew b mem).2)
      (fun b mem q inside => (goneNew b mem).1.apart (used1 inside))
      fun q mem => .inl (inStack q mem)
  have map3 : PairsAt p H (K.chainman + 2600#64) t key val fin3 :=
    map1.since step13 (fun b mem => (goneNew b mem).2) fun q mem b within => by
      rcases List.mem_append.mp mem with mem | mem
      · exact (goneNew q mem).1.apart (map1.used b within)
      · exact ((mapOff1 b within _ (.head _)).mono_right (inStack q mem)).symm
  have tail3 : ∀ q ∈ (dequeParts (u2 + 184#64) s').tail, Unused H fin1 q := fun q mem =>
    tail q ((queue3.tail_from (P := fun _ => False) (fun r mem => .inl (parts3 r mem))
      q mem).resolve_right id)
  have around3 : ReceivedSite p lib H f g (r 2 - 4672#64, 4672) K V1
      (pairParts (K.chainman + 2600#64) t.list ++ (dequeParts (u2 + 184#64) s').tail) fin3 := by
    have frozen : Frozen p m fin3 := same1.trans (same2.trans same3)
    have locked : H.Owned m mainLock 40 := around.site.taken
    refine
      { site :=
          { code := around.site.code.frozen frozen
            lock := around.site.lock.frozen frozen
            taken := own3 locked
            off := fun b mem => (selected b mem).elim (around.site.off b)
              fun new => (new.apart locked).symm
            shown := around.site.shown
            above := around.site.above
            beside := around.site.beside
            value := by
              rw [read_copied pointer3]
              exact around.site.value
            alive := around.site.alive }
        pointer := own3 around.pointer
        write := around.write
        counter := own3 around.counter
        fixed := fun b mem => (selected b mem).elim (around.fixed b) fun new =>
          ⟨(new.apart around.counter).symm, (new.apart around.pointer).symm⟩
        locked := around.locked
        held := fun a mem => (List.mem_append.mp mem).elim (map3.used a) fun mem =>
          queue3.used a (List.mem_of_mem_tail mem)
        clear := fun a mem => (List.mem_append.mp mem).elim (around.clear a) fun mem =>
          ⟨(tail3 a mem).apart (step1.owned around.pointer),
            (tail3 a mem).apart (step1.owned around.counter),
            (tail3 a mem).apart (step1.owned locked)⟩
        aside := fun a mem b inside => (List.mem_append.mp mem).elim
          (fun within => mapOff1 a within b inside)
          fun within => (tail3 a within).apart (used1 inside) }
  have blockPart : ∀ y ∈ e :: t.list.map val, y ∈ K.known := fun y mem =>
    (List.mem_cons.mp mem).elim (fun is => is ▸ known) fun mem => (blocks y mem).1
  have fields (o l : Nat) (fit : o + l ≤ 152) :
      Copy fin1 fin3 (e + BitVec.ofNat 64 o) (e + BitVec.ofNat 64 o) l := by
    have part : Part (e + BitVec.ofNat 64 o, l) (e, 152) :=
      .at_ (s := (e, 152)) (BitVec.ofNat 64 o) l (by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact fit)
    exact keep13 (used_part (used1 eown1) part) (stacked13 (entryOff.mono_right part))
  have blocks3 : ∀ y ∈ e :: t.list.map val, readLE fin3 (y + 72#64) 4 = own y := by
    intro y mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact (read_copied (fields 72 4 (by decide))).trans (ntx.trans call.number.symm)
    have ⟨known', _, value', _, _⟩ := blocks y mem
    have yown : (y, 152) ∈ selectionParts (r 2 - 4672#64, 4672) K V := by
      simp [selectionParts, known']
    have ne : y ≠ e := fun is => (List.nodup_cons.mp nodup).1 (is ▸ mem)
    have part : Part (y + 72#64, 4) (y, 152) :=
      .at_ (s := (y, 152)) 72#64 4 (Nat.le_of_ble_eq_true rfl)
    have pair : Apart (e, 152) (y, 152) := by
      have turns : Std.Symm fun a b : Word => Apart (a, 152) (b, 152) :=
        ⟨fun _ _ gap => gap.symm⟩
      exact here.beside.2.2.2.2.2.forall known known' ne.symm
    exact (read_copied (keep3 (used_part (here.used _ yown) part)
      ((s6 y known').mono_right part) (pair.mono_right part) fun q mem =>
        (here.beside.2.2.2.2.1 q mem y known').mono_right part)).trans value'
  have count3 : readLE fin3 (K.chainman + 2600#64 + 32#64) 8 =
      BitVec.ofNat 64 t.list.length := by
    have header : (K.chainman + 2600#64, 40) ∈ pairParts (K.chainman + 2600#64) t.list :=
      .head _
    have object : Copy m fin3 (K.chainman + 2600#64) (K.chainman + 2600#64) 40 :=
      keep3 (mapUsed _ header) (around.aside _ header _ spart).symm
        (around.aside _ header _ eown).symm
        fun q mem => (around.aside _ header q (dirtyOff q mem)).symm
    exact (read_copied (copy_slice (o := 32) (k := 8) object (by decide))).trans call.count
  have block3 : readLE fin3 (u2 + 48#64) 8 = e := by
    have word' : H.Owned fin2 (u2 + 48#64) 8 := step2.owned (used_part stackUsed word)
    have : Copy fin2 fin3 (u2 + 48#64) (u2 + 48#64) 8 := by
      refine fun _ lt => step3.keeps.byte word' (fun q mem => Apart.reads (a := q.1)
        (n := q.2) (r := (u2 + 48#64, 8)) ?_) lt
      rcases List.mem_append.mp mem with mem | mem
      · exact (goneNew q mem).1.apart (used_part stackUsed word)
      rcases List.mem_cons.mp mem with rfl | mem
      · change Apart (u2 - 4096#64, 4096) (u2 + 48#64, 8)
        region
      obtain rfl := List.mem_singleton.mp mem
      change Apart (u2 + 200#64, 32) (u2 + 48#64, 8)
      region
    exact (read_copied this).trans held
  have state : ReceivedState p lib H f g u2 own key val K V1 t s' e [] n fin3 :=
    { selection := S ▸ here3
      around := S ▸ around3
      queue := queue3
      map := map3
      cross := fun a within b mem => ((tail3 b mem).apart (map1.used a within)).symm
      count := count3
      block := block3
      counter := (read_copied counter3).trans call.counter
      few := by simpa using few
      short := by simpa using short
      small := by rw [size', hs]; change 8 < 2 ^ 26; decide
      nodup := by simpa using nodup
      blocks := fun y mem => by
        rw [List.nil_append] at mem
        rw [tips1.1, tips1.2.1]
        rcases List.mem_cons.mp mem with is | inside
        · refine ⟨blockPart y mem, is ▸ call.other, blocks3 y mem, is ▸ call.entry⟩
        · have ⟨known', out, _, write, _⟩ := blocks y inside
          exact ⟨known', out, blocks3 y mem, write⟩
      first := call.settled
      later := fun y mem => (blocks y (by simpa using mem)).2.2.2.2
      prev := fun y mem some => by
        obtain rfl := List.mem_singleton.mp mem
        exact (call.parent some).1
      links := links
      tip := fun k last => by
        rw [tips1.2.2] at last
        simpa using tip k last }
  have room3 : ∃ k, H.room fin3
      (k + (1 + ([] : List Word).length + t.list.length) * (c + 1 + t.list.length * c)) :=
    room.imp fun k all => by
      rw [List.length_nil, Nat.add_zero]
      refine step13.room _ (step1.room _ ?_)
      rwa [show k + (1 + t.list.length) * (c + 1 + t.list.length * c) + (2 + 0) + 1 =
        k + 3 + (1 + t.list.length) * (c + 1 + t.list.length * c) by omega]
  have regs : ∀ i ∈ [9, 19, 20, 21, 22, 23, 24, 25], y i = x i := fun i mem =>
    kept3 i (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
      omega)
  have y2 : y 2 = u2 := (kept3 2 (by decide)).trans x2
  have frozen3 : Frozen p m fin3 := same1.trans (same2.trans same3)
  refine leads_receivedLoop (f := f) (g := g) (u2 := u2) (own := own) (key := key)
    (val := val) (c := c) (t0 := t.list.length) call.cover K V1 t s' e [] n y fin3 call.calls
    call.live state (call.host.frozen frozen3) (call.code.frozen frozen3)
    (by rw [← S]; exact call.stack) room3 (le_refl _) y2 ((regs 9 (by decide)).trans x9) y13
    ((regs 19 (by decide)).trans x19) ((regs 20 (by decide)).trans x20)
    ((regs 21 (by decide)).trans x21) ((regs 22 (by decide)).trans x22)
    ((regs 23 (by decide)).trans x23) ((regs 24 (by decide)).trans x24)
    fun z fin4 W t' gone4 sel4 view4 tips4 map4 stuck4 count4 counter4 since4 freed4 entries4
      saved4 same4 z2 kept4 => ?_
  rw [← S] at sel4
  -- The return.
  have saved3 : Copy fin1 fin3 (u2 + 296#64) (u2 + 296#64) 104 := by
    have part : Part (u2 + 296#64, 104) (r 2 - 4672#64, 4672) := by rw [S]; region
    refine keep13 (used_part stackUsed part) fun q mem => ?_
    rcases List.mem_cons.mp mem with rfl | mem
    · region
    rcases List.mem_cons.mp mem with rfl | mem
    · region
    obtain rfl := List.mem_singleton.mp mem
    region
  have frame : Copy fin1 fin4 (u2 + 296#64) (u2 + 296#64) 104 := copy_trans saved4 saved3
  have slot (o k : Nat) (fit : o + 8 ≤ 104) (sum : k + o = 104) :
      readLE fin4 (r 2 - BitVec.ofNat 64 k) 8 = readLE fin1 (r 2 - BitVec.ofNat 64 k) 8 := by
    have place : r 2 - BitVec.ofNat 64 k = u2 + 296#64 + BitVec.ofNat 64 o := by
      have : (104#64 : Word) = BitVec.ofNat 64 k + BitVec.ofNat 64 o := by
        rw [← BitVec.ofNat_add, sum]
      rw [hu2]
      bv_omega
    rw [place]
    exact read_copied (copy_slice (o := o) (k := 8) frame fit)
  have frozen4 : Frozen p m fin4 := frozen3.trans same4
  have guard : readLE fin4 cell 8 = readLE m cell 8 := Frozen.read frozen4 call.host.guardFixed
  have z25 : z 25 = cell := (kept4 25 (by decide)).trans ((regs 25 (by decide)).trans x25)
  refine leads_receivedReturn (cell := cell) (r := r) (call.host.frozen frozen4)
    (call.code.frozen frozen4) call.link
    (by have := call.stack; region : Owned p.readable p.writable 16 (r 2 - 400#64, 400))
    (z2.trans hu2) z25
    ((slot 0 104 (by decide) rfl).trans (canary.trans guard.symm))
    ((slot 96 8 (by decide) rfl).trans s1) ((slot 88 16 (by decide) rfl).trans s8)
    ((slot 80 24 (by decide) rfl).trans s9) ((slot 72 32 (by decide) rfl).trans s18)
    ((slot 64 40 (by decide) rfl).trans s19) ((slot 56 48 (by decide) rfl).trans s20)
    ((slot 48 56 (by decide) rfl).trans s21) ((slot 40 64 (by decide) rfl).trans s22)
    ((slot 32 72 (by decide) rfl).trans s23) ((slot 24 80 (by decide) rfl).trans s24)
    ((slot 16 88 (by decide) rfl).trans s25) ((slot 8 96 (by decide) rfl).trans s26)
    (fun i mem => ?_) fun final top kept => ?_
  · have one : i ∈ [3, 4, 25, 27] ∧ i ∈ [2, 3, 4, 9, 19, 20, 21, 22, 23, 24, 25, 26, 27] ∧
        i ∈ [3, 4, 26, 27] ∧ i ∈ [2, 3, 4, 9, 20, 21, 22, 23, 24, 25, 26, 27] ∧
          i ∈ [3, 4, 27] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
      omega
    exact (kept4 i one.1).trans ((kept3 i one.2.1).trans ((kept2 i one.2.2.1).trans
      ((kept i one.2.2.2.1).trans (saved i one.2.2.2.2))))
  -- What the function leaves alone.
  have keeps : H.Keeps (receivedParts (r 2 - 4672#64, 4672) K V
      (pairParts (K.chainman + 2600#64) t.list)) m fin4 := by
    intro a owned gap
    have clear {q : Word × Nat} (mem : q ∈ receivedParts (r 2 - 4672#64, 4672) K V
        (pairParts (K.chainman + 2600#64) t.list)) : ¬Hits q a :=
      outside_iff.mp gap q mem
    have stack : ¬Hits (r 2 - 4672#64, 4672) a := clear (.head _)
    have entries (y : Word) (mem : y ∈ K.known) : ¬Hits (y, 152) a :=
      clear (by simp [receivedParts, mem])
    have changed (q : Word × Nat) (mem : q ∈ setParts (K.manager + 128#64) V.changed.list) :
        ¬Hits q a := clear (by simp [receivedParts, mem])
    have first := step1.keeps a owned (outside_iff.mpr fun q mem => by
      rcases List.mem_cons.mp mem with rfl | mem
      · exact stack
      rcases List.mem_cons.mp mem with rfl | mem
      · exact entries e known
      · exact changed q mem)
    have second := step13.keeps a first.2 (outside_iff.mpr fun q mem hit => by
      rcases List.mem_append.mp mem with mem | mem
      · exact (goneNew q mem).1 a hit first.2
      · exact stack (inStack q mem a hit))
    have outside : ∀ q ∈ receivedParts (u2 - 4272#64, 4672) K V1
        (pairParts (K.chainman + 2600#64) t.list ++ (dequeParts (u2 + 184#64) s').tail),
        ¬Hits q a := by
      intro q mem hit
      rw [← S] at mem
      simp only [receivedParts, List.mem_cons, List.mem_append] at mem
      rcases mem with rfl | rfl | rfl | ((mem | mem) | mem) | mem | mem
      · exact stack hit
      · exact clear (.tail _ (.head _)) hit
      · exact clear (.tail _ (.tail _ (.head _))) hit
      · obtain ⟨y, among, rfl⟩ := List.mem_map.mp mem
        exact entries y among hit
      · rw [tips1.1] at mem
        exact clear (by simp [receivedParts, mem]) hit
      · rw [hV1] at mem
        rcases fresh q mem with old | new
        · exact changed q old hit
        · exact new a hit owned
      · exact clear (by simp [receivedParts, mem]) hit
      · exact tail3 q mem a hit first.2
    have third := since4.keeps a second.2 (outside_iff.mpr fun q mem hit => by
      rcases List.mem_append.mp mem with mem | mem
      · refine (freed4 q mem).2 a hit second.2 (outside_iff.mpr fun b within => ?_)
        exact outside b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_append_right _ within))))
      · exact outside q mem hit)
    exact ⟨third.1.trans (second.1.trans first.1), third.2⟩
  -- The entry and the result.
  have final4 (o l : Nat) (low : 28 ≤ o) (fit : o + l ≤ 80) :
      readLE fin4 (e + BitVec.ofNat 64 o) l = readLE fin3 (e + BitVec.ofNat 64 o) l := by
    have inside := copy_slice (o := o - 28) (k := l) (entries4 e known) (by omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add,
      show 28 + (o - 28) = o by omega] at inside
    exact read_copied inside
  have entry : EntryReceived own e pos (receivedEntry e seg K V) W m fin4 := by
    have status : W.status = V1.status := by rw [view4]
    have changed' : W.changed = dirty ∧ W.changedKey = key' := by
      rw [view4, hV1]
      exact ⟨rfl, rfl⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [status, hV1]
      exact Function.update_self ..
    · rw [changed'.1, changed'.2]
      exact found
    · exact (final4 72 4 (by decide) (by decide)).trans
        ((read_copied (fields 72 4 (by decide))).trans (ntx.trans call.number.symm))
    · exact (final4 28 4 (by decide) (by decide)).trans
        ((read_copied (fields 28 4 (by decide))).trans at28)
    · exact (final4 32 4 (by decide) (by decide)).trans
        ((read_copied (fields 32 4 (by decide))).trans at32)
    · exact (final4 36 4 (by decide) (by decide)).trans
        ((read_copied (fields 36 4 (by decide))).trans at36)
  have done := handed_back (pc := coreRV64ReceivedBlockBase) (r := r) (m := m) (p := p)
    (lib := lib) (H := H) (u := final) (heap := fin4)
    (rs := receivedParts (r 2 - 4672#64, 4672) K V (pairParts (K.chainman + 2600#64) t.list))
    (out := fun _ fin => ∃ (W : ChainView) (t' : Shape),
      SelectionAt p H (r 2 - 4672#64, 4672) K' W fin ∧ W.active = V.active ∧
      EntryReceived own e pos (receivedEntry e seg K V) W m fin ∧
      (∀ y, y ∈ W.tips.list.map W.key ↔
        y ∈ V.tips.list.map V.key ∨ y ∈ D ∧ ¬Behind K' V y) ∧
      PairsAt p H (K.chainman + 2600#64) t' key val fin ∧
      (t'.list.map fun a => (key a, val a)) =
        stuck (t.list.map fun a => (key a, val a)) [e] ∧
      readLE fin (K.chainman + 2600#64 + 32#64) 8 = BitVec.ofNat 64 t'.list.length ∧
      readLE fin (K.chainman + 3220#64) 4 = BitVec.ofNat 64 (n + D.length))
    call.link rfl top kept keeps
    ⟨W, t', sel4, by rw [view4]; exact tips1.2.2, entry, fun y => by
      have now := tips4 y
      have behind : Behind K' V1 y ↔ Behind K' V y := by
        unfold Behind
        rw [tips1.2.2]
      rw [tips1.1, tips1.2.1] at now
      exact now.trans (or_congr_right (and_congr_right fun _ => not_congr behind)),
      map4, stuck4, count4, counter4⟩
  rwa [even_target _ call.link] at done

set_option maxRecDepth 65536 in
/-- If the previous block lacks a predecessor, `ReceivedBlockTransactions` adds no candidate. If
the header of the previous block is valid and no ancestor has failed, the map has one more pair:
the block `e` waits for the previous block. Otherwise the map is unchanged. -/
theorem leads_receivedBlockTransactionsWaiting
    (call : ReceivedCall p lib H cell block e pos begin_ end_ par seg f g own key val K V t n c
      r m)
    (previous : K.tree.prev e ≠ 0#64) (missing : K.tree.txs (K.tree.prev e) = 0#64)
    (room : ∃ k, H.room m (k + c + 1)) :
    Leads p lib ⟨coreRV64ReceivedBlockBase, r, m⟩
      (Handed H ⟨coreRV64ReceivedBlockBase, r, m⟩
        (receivedParts (r 2 - 4672#64, 4672) K V (pairParts (K.chainman + 2600#64) t.list))
        fun _ fin => ∃ (W : ChainView),
          SelectionAt p H (r 2 - 4672#64, 4672) K W fin ∧
          EntryReceived own e pos (receivedEntry e seg K V) W m fin ∧
          W.tips = V.tips ∧ W.key = V.key ∧
          (V.status (K.tree.prev e) &&& 96#64 = 0#64 ∧
              V.status (K.tree.prev e) &&& 6#64 ≠ 0#64 ∧
              (∃ (t' : Shape) (key' val' : Word → Word),
                PairsAt p H (K.chainman + 2600#64) t' key' val' fin ∧
                (t'.list.map fun a => (key' a, val' a)).Perm
                  ((K.tree.prev e, e) :: t.list.map fun a => (key a, val a))) ∨
            ¬(V.status (K.tree.prev e) &&& 96#64 = 0#64 ∧
                V.status (K.tree.prev e) &&& 6#64 ≠ 0#64) ∧
              PairsAt p H (K.chainman + 2600#64) t key val fin)) := by
  have here := call.here
  have around := call.site
  have known := call.known
  have eown : (e, 152) ∈ selectionParts (r 2 - 4672#64, 4672) K V := by
    simp [selectionParts, known]
  have spart : (r 2 - 4672#64, 4672) ∈ selectionParts (r 2 - 4672#64, 4672) K V := .head _
  have taken : H.Owned m (r 2 - 4672#64) 4672 := here.used _ spart
  obtain ⟨_, _, _, _, _, s6⟩ := here.below
  have room1 : ∃ k, H.room m (k + 1) := room.imp fun k all =>
    room_fewer (n := c) (by rwa [Nat.add_right_comm])
  have settled : K.tree.txs e = 0#64 ∨ K.tree.txs e =
      countAt (fun _ => ((end_ - begin_).sshiftRight 4).setWidth 32 |>.setWidth 64) K.tree.prev
        K.tree.txs e := by
    rw [countAt, ← call.number]
    exact call.settled
  refine leads_receivedStart (block := block) (e := e) (pos := pos) (begin_ := begin_)
    (end_ := end_) (par := par) (seg := seg) call.cover call.host call.code call.manager
    call.stack taken here call.r10 call.r11 call.r12 call.r13 call.vtx call.first call.last
    call.place call.entry known call.other call.posOff call.posOff' call.parent settled
    call.params call.value call.paramsOff call.paramsOff' call.segwit call.height call.segOff
    call.segOff' room1 fun v fin1 dirty key' cost kind found here1 ntx at28 at32 at36 step1
    same1 v2 v9 v21 v25 saved canary s1 s8 s9 s18 s19 s20 s21 s22 s23 s24 s25 s26 => ?_
  obtain ⟨u2, hu2⟩ : ∃ u2 : Word, u2 = r 2 - 400#64 := ⟨_, rfl⟩
  rw [← hu2] at v2
  obtain ⟨V1, hV1⟩ : ∃ V1 : ChainView, V1 = { V with
      status := Function.update V.status e (receivedEntry e seg K V)
      changed := dirty, changedKey := key' } := ⟨_, rfl⟩
  have here1' : SelectionAt p H (r 2 - 4672#64, 4672) K V1 fin1 := by rw [hV1]; exact here1
  have fresh : ∀ q ∈ setParts (K.manager + 128#64) dirty.list,
      q ∈ setParts (K.manager + 128#64) V.changed.list ∨ Unused H m q := by
    rcases kind with ⟨rfl, _, _⟩ | ⟨⟨_, a, perm, new⟩, _⟩
    · exact fun _ mem => .inl mem
    intro q mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact .inl (.head _)
    obtain ⟨y, among, rfl⟩ := List.mem_map.mp mem
    rcases List.mem_cons.mp (perm.mem_iff.mp among) with rfl | among
    · exact .inr new
    · exact .inl (.tail _ (List.mem_map_of_mem (f := fun x => (x, 40)) among))
  have selected : ∀ b ∈ selectionParts (r 2 - 4672#64, 4672) K V1,
      b ∈ selectionParts (r 2 - 4672#64, 4672) K V ∨ Unused H m b := by
    intro b mem
    rw [hV1] at mem
    simp only [selectionParts, List.mem_cons, List.mem_append] at mem ⊢
    rcases mem with one | one | one | one | one | one | one
    · exact .inl (.inl one)
    · exact .inl (.inr (.inl one))
    · exact .inl (.inr (.inr (.inl one)))
    · exact .inl (.inr (.inr (.inr (.inl one))))
    · exact .inl (.inr (.inr (.inr (.inr (.inl one)))))
    · rcases fresh b one with old | new
      · exact .inl (.inr (.inr (.inr (.inr (.inr (.inl old))))))
      · exact .inr new
    · exact .inl (.inr (.inr (.inr (.inr (.inr (.inr one))))))
  have mapUsed : ∀ a ∈ pairParts (K.chainman + 2600#64) t.list, H.Owned m a.1 a.2 :=
    call.map.used
  have mapOff1 : ∀ a ∈ pairParts (K.chainman + 2600#64) t.list,
      ∀ b ∈ selectionParts (r 2 - 4672#64, 4672) K V1, Apart a b := by
    intro a within b mem
    rcases selected b mem with old | new
    · exact around.aside a within b old
    · exact (new.apart (mapUsed a within)).symm
  have dirtyOff : ∀ q ∈ setParts (K.manager + 128#64) V.changed.list,
      q ∈ selectionParts (r 2 - 4672#64, 4672) K V := fun q mem => by
    simp [selectionParts, mem]
  have map1 : PairsAt p H (K.chainman + 2600#64) t key val fin1 :=
    call.map.since step1 (by simp) fun q mem b within => by
      rcases List.mem_cons.mp mem with rfl | mem
      · exact (around.aside b within _ spart).symm
      rcases List.mem_cons.mp mem with rfl | mem
      · exact (around.aside b within _ eown).symm
      · exact (around.aside b within _ (dirtyOff q mem)).symm
  have stackUsed : H.Owned fin1 (r 2 - 4672#64) 4672 := step1.owned taken
  have low : Part (u2 - 4160#64, 4560) (r 2 - 4672#64, 4672) := by rw [hu2]; region
  have old1 := here1'.entries e known
  have eown1 : (e, 152) ∈ selectionParts (r 2 - 4672#64, 4672) K V1 := by
    simp [selectionParts, known]
  have prior : V1.status (K.tree.prev e) = V.status (K.tree.prev e) := by
    rw [hV1]
    exact Function.update_of_ne (call.parent previous).2 ..
  have above (some : K.tree.prev e ≠ 0#64) :
      Shown p.readable 8 (K.tree.prev e + 80#64, 8) ∧
        Shown p.readable 4 (K.tree.prev e + 88#64, 4) ∧
          readLE fin1 (K.tree.prev e + 80#64) 8 = K.tree.txs (K.tree.prev e) ∧
            readLE fin1 (K.tree.prev e + 88#64) 4 = V.status (K.tree.prev e) := by
    have entry := here1'.entries _ (call.parent some).1
    have shown := entry.shown
    exact ⟨by region, by region, entry.txs, entry.status.trans prior⟩
  have link : Shown p.readable 8 (e + 8#64, 8) := by
    have shown := old1.shown
    region
  have roomParent : ∃ k, H.room fin1 (k + c) := room.imp fun k all => step1.room _ all
  refine leads_receivedParent (K := K) (chainman := K.chainman) (e := e)
    (prev := K.tree.prev e) (txs := K.tree.txs (K.tree.prev e))
    (st := V.status (K.tree.prev e)) (t := t) (key := key) (val := val) call.calls
    (call.host.frozen same1) (call.code.frozen same1)
    (by rw [v2]; exact (by rw [hu2]; have := call.stack; region :
      Owned p.readable p.writable 16 (u2 - 4160#64, 4560)))
    (by rw [v2]; exact used_part stackUsed low) map1
    (by rw [v2]; exact fun q mem => ((mapOff1 q mem _ (.head _)).mono_right low).symm)
    roomParent v9 v21 v25 link old1.prev above
    (fun complete => absurd missing (complete.resolve_left previous))
    fun _ _ w fin2 inserted same2 frame2 w2 w25 kept => ?_
  rw [v2] at w2 inserted frame2
  have callee : Part (u2 - 4160#64, 4360) (r 2 - 4672#64, 4672) := by rw [hu2]; region
  -- The map after this step, and the memory that it writes.
  obtain ⟨step2, mapped⟩ :
      Since H [] ((u2 - 4160#64, 4360) :: pairParts (K.chainman + 2600#64) t.list) c fin1 fin2 ∧
        (V.status (K.tree.prev e) &&& 96#64 = 0#64 ∧
            V.status (K.tree.prev e) &&& 6#64 ≠ 0#64 ∧
            (∃ (t' : Shape) (key' val' : Word → Word),
              PairsAt p H (K.chainman + 2600#64) t' key' val' fin2 ∧
              (t'.list.map fun a => (key' a, val' a)).Perm
                ((K.tree.prev e, e) :: t.list.map fun a => (key a, val a))) ∨
          ¬(V.status (K.tree.prev e) &&& 96#64 = 0#64 ∧
              V.status (K.tree.prev e) &&& 6#64 ≠ 0#64) ∧
            PairsAt p H (K.chainman + 2600#64) t key val fin2) := by
    rcases inserted with ⟨sound, header, t', node, xs, zs, order, order', _, _, new, map2,
      step2⟩ | ⟨unsound, rfl⟩
    · refine ⟨step2, .inl ⟨sound, header, t', _, _, map2, ?_⟩⟩
      have other : ∀ a ∈ xs ++ zs, a ≠ node := by
        intro a mem is
        have used := map1.used (a, 48) (pair_part (order ▸ mem))
        exact new a (is ▸ by simp [Hits]) (by
          have := used 0 (Nat.le_of_ble_eq_true rfl)
          rwa [BtcLean.Impl.ISA.Tokenizer.word, BitVec.add_zero] at this)
      have same (l : List Word) (all : ∀ a ∈ l, a ≠ node) :
          (l.map fun a => (Function.update key node (K.tree.prev e) a,
            Function.update val node e a)) = l.map fun a => (key a, val a) :=
        List.map_congr_left fun a mem => by
          rw [Function.update_of_ne (all a mem), Function.update_of_ne (all a mem)]
      rw [order', order, List.map_append, List.map_cons, List.map_append,
        same xs fun a mem => other a (List.mem_append_left _ mem),
        same zs fun a mem => other a (List.mem_append_right _ mem), Function.update_self,
        Function.update_self]
      exact List.perm_middle
    · exact ⟨(Since.refl (S := (u2 - 4160#64, 4360) ::
        pairParts (K.chainman + 2600#64) t.list)).less (Nat.zero_le c),
        .inr ⟨unsound, map1⟩⟩
  have here2 : SelectionAt p H (r 2 - 4672#64, 4672) K V1 fin2 := by
    refine here1'.aside step2 fun q mem => ?_
    rcases List.mem_cons.mp mem with rfl | mem
    · exact .inl callee
    · exact .inr (mapOff1 q mem)
  have keep2 {a : Word} {l : Nat} (owned : H.Owned fin1 a l)
      (stacked : Apart (r 2 - 4672#64, 4672) (a, l))
      (map : ∀ x ∈ pairParts (K.chainman + 2600#64) t.list, Apart x (a, l)) :
      Copy fin1 fin2 a a l := fun _ lt => by
    refine step2.keeps.byte owned (fun q mem => Apart.reads (a := q.1) (n := q.2)
      (r := (a, l)) ?_) lt
    rcases List.mem_cons.mp mem with rfl | mem
    · exact stacked.mono callee
    · exact map q mem
  have fields (o l : Nat) (fit : o + l ≤ 152) :
      readLE fin2 (e + BitVec.ofNat 64 o) l = readLE fin1 (e + BitVec.ofNat 64 o) l := by
    have part : Part (e + BitVec.ofNat 64 o, l) (e, 152) :=
      .at_ (s := (e, 152)) (BitVec.ofNat 64 o) l (by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact fit)
    exact read_copied (keep2 (used_part (here1'.used _ eown1) part)
      ((s6 e known).mono_right part) fun x within =>
        (mapOff1 x within _ eown1).mono_right part)
  have saved2 : Copy fin1 fin2 (u2 + 296#64) (u2 + 296#64) 104 := by
    have part : Part (u2 + 296#64, 104) (r 2 - 4672#64, 4672) := by rw [hu2]; region
    refine fun _ lt => step2.keeps.byte (used_part stackUsed part)
      (fun q mem => Apart.reads (a := q.1) (n := q.2) (r := (u2 + 296#64, 104)) ?_) lt
    rcases List.mem_cons.mp mem with rfl | mem
    · change Apart (u2 - 4160#64, 4360) (u2 + 296#64, 104)
      region
    · exact (mapOff1 q mem _ (.head _)).mono_right part
  have slot (o k : Nat) (fit : o + 8 ≤ 104) (sum : k + o = 104) :
      readLE fin2 (r 2 - BitVec.ofNat 64 k) 8 = readLE fin1 (r 2 - BitVec.ofNat 64 k) 8 := by
    have place : r 2 - BitVec.ofNat 64 k = u2 + 296#64 + BitVec.ofNat 64 o := by
      have : (104#64 : Word) = BitVec.ofNat 64 k + BitVec.ofNat 64 o := by
        rw [← BitVec.ofNat_add, sum]
      rw [hu2]
      bv_omega
    rw [place]
    exact read_copied (copy_slice (o := o) (k := 8) saved2 fit)
  have frozen2 : Frozen p m fin2 := same1.trans same2
  have guard : readLE fin2 cell 8 = readLE m cell 8 := Frozen.read frozen2 call.host.guardFixed
  refine leads_receivedReturn (cell := cell) (r := r) (call.host.frozen frozen2)
    (call.code.frozen frozen2) call.link
    (by have := call.stack; region : Owned p.readable p.writable 16 (r 2 - 400#64, 400))
    (w2.trans hu2) w25
    ((slot 0 104 (by decide) rfl).trans (canary.trans guard.symm))
    ((slot 96 8 (by decide) rfl).trans s1) ((slot 88 16 (by decide) rfl).trans s8)
    ((slot 80 24 (by decide) rfl).trans s9) ((slot 72 32 (by decide) rfl).trans s18)
    ((slot 64 40 (by decide) rfl).trans s19) ((slot 56 48 (by decide) rfl).trans s20)
    ((slot 48 56 (by decide) rfl).trans s21) ((slot 40 64 (by decide) rfl).trans s22)
    ((slot 32 72 (by decide) rfl).trans s23) ((slot 24 80 (by decide) rfl).trans s24)
    ((slot 16 88 (by decide) rfl).trans s25) ((slot 8 96 (by decide) rfl).trans s26)
    (fun i mem => (kept i (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
      omega)).trans (saved i mem)) fun final top preserved => ?_
  have keeps : H.Keeps (receivedParts (r 2 - 4672#64, 4672) K V
      (pairParts (K.chainman + 2600#64) t.list)) m fin2 := by
    intro a owned gap
    have clear {q : Word × Nat} (mem : q ∈ receivedParts (r 2 - 4672#64, 4672) K V
        (pairParts (K.chainman + 2600#64) t.list)) : ¬Hits q a :=
      outside_iff.mp gap q mem
    have stack : ¬Hits (r 2 - 4672#64, 4672) a := clear (.head _)
    have first := step1.keeps a owned (outside_iff.mpr fun q mem => by
      rcases List.mem_cons.mp mem with rfl | mem
      · exact stack
      rcases List.mem_cons.mp mem with rfl | mem
      · exact clear (by simp [receivedParts, known])
      · exact clear (by simp [receivedParts, mem]))
    have second := step2.keeps a first.2 (outside_iff.mpr fun q mem hit => by
      rcases List.mem_cons.mp mem with rfl | mem
      · exact stack (callee a hit)
      · exact clear (by simp [receivedParts, mem]) hit)
    exact ⟨second.1.trans first.1, second.2⟩
  have entry : EntryReceived own e pos (receivedEntry e seg K V) V1 m fin2 := by
    refine ⟨by rw [hV1]; exact Function.update_self .., by rw [hV1]; exact found, ?_, ?_, ?_, ?_⟩
    · exact (fields 72 4 (by decide)).trans (ntx.trans call.number.symm)
    · exact (fields 28 4 (by decide)).trans at28
    · exact (fields 32 4 (by decide)).trans at32
    · exact (fields 36 4 (by decide)).trans at36
  have done := handed_back (pc := coreRV64ReceivedBlockBase) (r := r) (m := m) (p := p)
    (lib := lib) (H := H) (u := final) (heap := fin2)
    (rs := receivedParts (r 2 - 4672#64, 4672) K V (pairParts (K.chainman + 2600#64) t.list))
    (out := fun _ fin => ∃ (W : ChainView),
      SelectionAt p H (r 2 - 4672#64, 4672) K W fin ∧
      EntryReceived own e pos (receivedEntry e seg K V) W m fin ∧
      W.tips = V.tips ∧ W.key = V.key ∧
      (V.status (K.tree.prev e) &&& 96#64 = 0#64 ∧
          V.status (K.tree.prev e) &&& 6#64 ≠ 0#64 ∧
          (∃ (t' : Shape) (key' val' : Word → Word),
            PairsAt p H (K.chainman + 2600#64) t' key' val' fin ∧
            (t'.list.map fun a => (key' a, val' a)).Perm
              ((K.tree.prev e, e) :: t.list.map fun a => (key a, val a))) ∨
        ¬(V.status (K.tree.prev e) &&& 96#64 = 0#64 ∧
            V.status (K.tree.prev e) &&& 6#64 ≠ 0#64) ∧
          PairsAt p H (K.chainman + 2600#64) t key val fin))
    call.link rfl top preserved keeps
    ⟨V1, here2, entry, by rw [hV1], by rw [hV1], mapped⟩
  rwa [even_target _ call.link] at done

end BtcLean.Impl.ISA.RV64.Chain
