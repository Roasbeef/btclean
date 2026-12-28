import BtcLean.Impl.ISA.RV64.Chain.BtcdCacheAdd
import BtcLean.Impl.ISA.RV64.Chain.BtcdCoinAddLoop
import BtcLean.Impl.ISA.RV64.Chain.Go.BlockInputs
import BtcLean.Impl.ISA.RV64.Chain.Go.BoxInputs
import BtcLean.Impl.ISA.RV64.Chain.Go.Resume
import BtcLean.Impl.ISA.RV64.Chain.SanityMore

/-!
  # Adding all outputs of a transaction to btcd's coin cache on RV64

  Checked claims:
  * `leads_callCacheAdd`: a call of `(*utxoCache).addTxOut` from a function with its own ranges.
  * `leads_cacheCoinbase`: the inlined test for a coinbase.
  * `leads_cacheAddEach`: the loop adds the outputs one by one.
  * `leads_cacheAddAll`: `(*utxoCache).addTxOuts` adds the outputs that Core adds too.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {W : CoinMapView} {r : Nat → Word} {m : Memory}
  {f : List (BitVec 8) → Option Word} {t : CoinTable} {n height D : Nat}
  {ms es hs new : List (Word × Nat)} {o : OutPoint} {out : TxOut} {base : Bool}
  {A : Activation} {post : State → Prop} {depth k : Nat}

/-- The ranges that `addTxOuts` writes and relies on, apart from the coins and the ids. The caller
has the stack pointer `x`, and the cache is at `v`. -/
abbrev cacheAllHolds (x v : Word) : List (Word × Nat) :=
  [(x + 18446744073709551480#64, 136), (x + 8#64, 24), (v + 88#64, 8)]

/-- Adding these outputs to a cache with at most `N` entries takes at most this much. -/
def cacheAllCost (G : Program) (W : CoinMapView) (outs : List TxOut) (N : Nat) : Nat :=
  (outs.map fun out => cacheAddCost G W out N).sum

/-- The cache is at `v` and the output at `b`. The ranges `ks` stay as they are. The function
gets new storage for the map and the entry, and the copy of the script is an input from then
on. -/
theorem leads_callCacheAdd {sp v b : Word} {m' : Memory} {w l ks : List (Word × Nat)}
    (rt : Runtime G) (tokens : TokenLibrary G) (table : OpcodeRecords G S)
    (lib : MapSliceLibrary G W D) (room : G.deep + 368 ≤ D)
    (type : Constant S btcdRV64CoinEntryTypeBase btcdRV64CoinEntryType)
    (byte : Constant S btcdRV64ByteTypeBase btcdRV64ByteType)
    (now : Now G S A sp depth w l new k m) (pool : Pool G S A sp l (ms ++ es) m)
    (other : Pool G S A sp l ks m) (far : ∀ s ∈ ms ++ es, Away s ks)
    (code : CoinCode G.p m') (cache : Linked G.p BtcdCacheRV64.image m')
    (coins : CoinsAt G S W m' (v + 24#64) ms es f t n) (output : OutputAt G S b out)
    (small : out.scriptPubKey.code.val.length < 2 ^ 31) (low : height < 2 ^ 31)
    (stores : Changes w m m') (link : (r 1).toNat % 2 = 0) (top : r 2 = sp)
    (thread : r 27 = G.thread) (at10 : r 10 = v) (at11 : r 11 = b)
    (first : r 12 &&& 255#64 = if base then 1#64 else 0#64)
    (at_ : r 13 = BitVec.ofNat 64 height) (key : keyAt m' (sp + 8#64) 36 = spendKey o)
    (deep : D + 96 ≤ depth) (sub : Covered [(sp + 8#64, 64), (v + 88#64, 8)] w)
    (use : Covered [(sp + 8#64, 64), (v + 88#64, 8)] l) (inner : Covered w l)
    (cheap : cacheAddCost G W out n ≤ k)
    (args : Owned G.p.readable G.p.writable 8 (sp + 8#64, 64))
    (total : Owned G.p.readable G.p.writable 8 (v + 88#64, 8))
    (off : Away (sp + 8#64, 64) [(v + 88#64, 8)])
    (next : ∀ q heap, q 2 = sp → q 27 = G.thread → Now G S A sp depth w l new k m' →
      Now G S A sp depth w l new (k - cacheAddCost G W out n) heap → Still S.I S.start heap →
      Spares l [(sp + 8#64, 64), (v + 88#64, 8)] m' heap →
      Pool G S A sp l ks heap ∧ (∀ s ∈ ks, Same s m heap) ∧ q 10 = 0#64 ∧ (∃ ms' es' f' vs,
        CoinsAt G (S.keep heap vs) W heap (v + 24#64) ms' es' f' (t.put o ⟨out, height, base⟩)
          (n + 1) ∧
        Pool G S A sp l (ms' ++ es' ++ vs) heap ∧ (∀ s ∈ ms' ++ es' ++ vs, Away s ks) ∧
        (∀ s ∈ ms' ++ es' ++ vs, Fresh G A.mem heap (ms ++ es) s) ∧
        (∀ s ∈ ms', Fresh G m' heap ms s) ∧ (∀ s ∈ es', Fresh G m' heap es s) ∧
        (∀ s ∈ vs, Fresh G m' heap [] s) ∧ ∀ s ∈ vs, Away s (ms' ++ es')) →
      Frozen G.p m' heap → Leads G.p G.lib ⟨r 1, q, heap⟩ post) :
    Leads G.p G.lib ⟨btcdRV64CacheAddBase, r, m'⟩ post := by
  subst top at10 at11
  have ready := now.ready_pool (qs := []) pool stores link rfl thread sub use
    (fun _ mem => nomatch mem) deep cheap ⟨by simpa using off, away_nil, trivial⟩
  refine leads_renew (rs := [(r 2 + 8#64, 64), (r 10 + 88#64, 8)]) now pool other far
    (leads_cacheAdd (base := base) (height := height) rt tokens table lib room type byte code cache
      ready pool.able args total coins output small first at_ low key)
    stores rfl thread sub use inner cheap
    fun q heap top thread was after still spares out frozen => ?_
  obtain ⟨renew, other, same, zero, -, ms', es', f', vs, coins, one, two, three, four⟩ := out
  have fresh : ∀ s ∈ ms' ++ es' ++ vs, Fresh G m' heap (ms ++ es) s := fun s mem => by
    rcases List.mem_append.mp mem with mem | mem
    · rcases List.mem_append.mp mem with mem | mem
      · exact (one s mem).more (List.subset_append_left _ _)
      · exact (two s mem).more (List.subset_append_right _ _)
    · exact (three s mem).more (List.nil_subset _)
  obtain ⟨pool', far', fresh'⟩ := renew _ fresh
  exact next q heap top thread was after still spares
    ⟨other, same, zero, ms', es', f', vs, coins, pool', far', fresh', one, two, three, four⟩ frozen

set_option maxRecDepth 65536 in
/-- The test for a coinbase in the cache's `addTxOuts`. Its result is in X5. -/
theorem leads_cacheCoinbase {tx : Tx} {x v b : Word} (lib : BlockLibrary G)
    (gl : Globals G S) (jumps : Linked G.p BtcdJumpsRV64.image m)
    (code : Linked G.p BtcdCacheRV64.image m)
    (now : Now G S A (x + 18446744073709551480#64) depth (cacheAllHolds x v) (cacheAllHolds x
      v) new k
      m)
    (pool : Pool G S A (x + 18446744073709551480#64) (cacheAllHolds x v) hs m)
    (deep : G.deep ≤ depth)
    (_ : Owned G.p.readable G.p.writable 8 (x + 18446744073709551480#64, 136))
    (args : Owned G.p.readable G.p.writable 8 (x + 8#64, 24)) (box : BoxAt G S b tx)
    (top : r 2 = x + 18446744073709551480#64) (thread : r 27 = G.thread) (at11 : r 11 = b)
    (saved : readLE m (x + 8#64) 8 = v) (saved' : readLE m (x + 16#64) 8 = b) :
    Leads G.p G.lib ⟨0x2f54f0#64, r, m⟩ (Meet G S A (x + 18446744073709551480#64) depth
      (cacheAllHolds x v) (cacheAllHolds x v) new hs k m m 0x2f554c#64 fun q =>
        q 2 = x + 18446744073709551480#64 ∧ q 27 = G.thread ∧
          q 5 = (if tx.Coinbase then 1#64 else 0#64) ∧ q 11 = b) := by
  delta cacheAllHolds at *
  have at_ := box.msg
  have shown := at_.shown
  have within := at_.own
  have shown' := box.shown
  have within' := box.own
  have still := now.world.still
  have skirts := now.skirts
  have len := at_.ins.len
  have lt := at_.ins.small
  have rows := at_.inputs
  simp only [BitVec.add_assoc, addLiterals] at len
  have tell := coinbase_slots tx
  generalize slots tx = xs at *
  have single : BitVec.ofNat 64 xs.length + 18446744073709551615#64 = 0#64 ↔ xs.length = 1 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    omega
  go_run
  refine leads_branch (fun one => ?_) fun more => ?_
  · obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp (single.mp one)
    obtain ⟨shown', inside, one, rest⟩ := rows
    have vout := one.index
    have size : x.input.prevout.txid.bytes.length = 32 := x.input.prevout.txid.2
    have shownx := one.shown
    have ownx := one.own
    have mask : 18446744073709551615#64 >>> 32 = 4294967295#64 := by decide
    go_run
    rw [mask]
    refine leads_branch (fun last => ?_) fun other => ?_
    · go_run
      go_keep pool lib.texts x.input.prevout.txid.bytes (List.replicate 32 0) with q heap eq
      · rw [size]
      · exact one.hash
      · exact gl.zeroHash
      · rw [size, List.length_replicate]
      by_cases zero : x.input.prevout.txid.bytes = List.replicate 32 0
      · rw [ite_eq_left zero] at eq
        go_run 0x8c
        exact .done ⟨rfl, ⟨by simp only [↓readPut], by simp only [↓readPut], by
          rw [ite_eq_left (tell.mpr ⟨x, rfl, (null_parts _).mpr ⟨last, zero⟩⟩)]
          simp only [↓readPut], by simp only [↓readPut]⟩, now, spares, pool, bytes⟩
      · rw [ite_eq_right zero] at eq
        go_run 0x8c
        refine .done ⟨rfl, ⟨by simp only [↓readPut], by simp only [↓readPut], ?_, by
          simp only [↓readPut]⟩, now, spares, pool, bytes⟩
        rw [ite_eq_right]
        · simp only [↓readPut]
        · rw [tell]
          rintro ⟨y, eq', null⟩
          cases eq'
          exact zero ((null_parts _).mp null).2
    · go_run 0x8c
      refine now.met_keep pool (by region) (by region) ⟨by simp only [↓readPut],
        by simp only [↓readPut], ?_, by simp only [↓readPut]⟩ rfl
      rw [ite_eq_right]
      · simp only [↓readPut]
      · rw [tell]
        simp [null_parts, other]
  · go_run 0x8c
    refine now.met_keep pool (by region) (by region) ⟨by simp only [↓readPut],
      by simp only [↓readPut], ?_, by simp only [↓readPut]⟩ rfl
    rw [ite_eq_right]
    · simp only [↓readPut]
    · rw [tell]
      rintro ⟨y, rfl, -⟩
      exact more (single.mpr rfl)

/-- What the cache's `addTxOuts` keeps on its stack during the loop. -/
structure CacheAddSlots (u : Nat → Word) (body : TxBody) (base : Bool) (height : Nat)
    (q : Nat → Word) (m : Memory) : Prop where
  /-- The stack pointer. -/
  top : q 2 = u 2 + 18446744073709551480#64
  /-- The goroutine. -/
  thread : q 27 = u 27
  /-- The return address. -/
  back : readLE m (u 2 + 18446744073709551480#64) 8 = u 1
  /-- The cache. -/
  cache : readLE m (u 2 + 8#64) 8 = u 10
  /-- The transaction is a coinbase. -/
  first : readLE m (u 2 + 18446744073709551555#64) 1 = if base then 1#64 else 0#64
  /-- The height. -/
  at_ : readLE m (u 2 + 24#64) 4 = BitVec.ofNat 64 height
  /-- The id. -/
  key : Symbolic.Bytes m (u 2 + 18446744073709551556#64) body.txid.bytes
  /-- The number of outputs. -/
  count : readLE m (u 2 + 18446744073709551600#64) 8 = BitVec.ofNat 64 body.outputs.val.length

/-- A range that was new after a later state was new after an earlier one. -/
private theorem fresh_earlier {m₀ m₁ m₂ : Memory} {old : List (Word × Nat)} {s : Word × Nat}
    (h : Fresh G m₁ m₂ old s) (live : ∀ x, G.heap.live m₀ x → G.heap.live m₁ x) :
    Fresh G m₀ m₂ old s := fun x hit =>
  ⟨(h x hit).1, (h x hit).2.1, (h x hit).2.2.1, fun use => (h x hit).2.2.2 (live x use)⟩

/-- Two steps that each get new storage. -/
private theorem fresh_twice {m₀ m₁ m₂ : Memory} {old old' : List (Word × Nat)} {s : Word × Nat}
    (h : Fresh G m₁ m₂ old s) (first : ∀ o ∈ old, Fresh G m₀ m₁ old' o)
    (live : ∀ x, G.heap.live m₀ x → G.heap.live m₁ x) : Fresh G m₀ m₂ old' s := fun x hit =>
  ⟨(h x hit).1, (h x hit).2.1, (h x hit).2.2.1, fun use => by
    obtain ⟨o, mem, other⟩ := (h x hit).2.2.2 (live x use)
    exact (first o mem x other).2.2.2 use⟩

/-- New storage does not meet a range that is in use and was not given up. -/
private theorem fresh_away {m₁ m₂ : Memory} {old : List (Word × Nat)} {s u : Word × Nat}
    (h : Fresh G m₁ m₂ old s) (live : ∀ x, Hits u x → G.heap.live m₁ x) (away : Away u old) :
    Apart u s := fun x one two => by
  obtain ⟨o, mem, other⟩ := (h x two).2.2.2 (live x one)
  exact away o mem x one other

set_option maxRecDepth 65536 in
/-- The loop adds the outputs from the number `i` on. The ranges `ks` stay as they are. The
copies of the scripts `ws` are inputs behind the loop. -/
theorem leads_cacheAddEach {body : TxBody} {d : Word} {base : Bool} {N : Nat} {S₀ : Given}
    {u : Nat → Word} {ks : List (Word × Nat)} (rt : Runtime G) (tokens : TokenLibrary G)
    (table : OpcodeRecords G S₀) (lib : MapSliceLibrary G W D) (room : G.deep + 368 ≤ D)
    (type : Constant S₀ btcdRV64CoinEntryTypeBase btcdRV64CoinEntryType)
    (byte : Constant S₀ btcdRV64ByteTypeBase btcdRV64ByteType)
    (outs : Pointers G S₀ (OutputAt G S₀) d body.outputs.val)
    (few : body.outputs.val.length < 2 ^ 31)
    (short : ∀ o ∈ body.outputs.val, o.scriptPubKey.code.val.length < 2 ^ 31)
    (low : height < 2 ^ 31) (link : (u 1).toNat % 2 = 0) (thread : u 27 = G.thread)
    (frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551480#64, 136))
    (args : Owned G.p.readable G.p.writable 8 (u 2 + 8#64, 24))
    (total : Owned G.p.readable G.p.writable 8 (u 10 + 88#64, 8))
    (away : Away (u 2 + 18446744073709551480#64, 136) [(u 2 + 8#64, 24), (u 10 + 88#64, 8)])
    (apart : Away (u 2 + 8#64, 24) [(u 10 + 88#64, 8)]) (j : Nat) :
    ∀ (i : Nat) (S : Given) (_ : Extends S₀ S) (q : Nat → Word) (heap : Memory)
      (ms es : List (Word × Nat)) (f : List (BitVec 8) → Option Word) (t : CoinTable) (n : Nat),
      i + j = body.outputs.val.length → CoinCode G.p heap →
      Linked G.p BtcdCacheRV64.image heap →
      Now G S ⟨u 2, cacheAllHolds (u 2) (u 10) ++ (ms ++ es) ++ ks,
          cacheAllCost G W (body.outputs.val.drop i) N, heap⟩
        (u 2 + 18446744073709551480#64) (D + 96)
        (cacheAllHolds (u 2) (u 10) ++ (ms ++ es) ++ ks)
        (cacheAllHolds (u 2) (u 10) ++ (ms ++ es) ++ ks) []
        (cacheAllCost G W (body.outputs.val.drop i) N) heap →
      (∀ s ∈ ms ++ es, Away s (cacheAllHolds (u 2) (u 10) ++ ks)) →
      (∀ s ∈ ks, Away s (cacheAllHolds (u 2) (u 10))) →
      CoinsAt G S W heap (u 10 + 24#64) ms es f t n → n + j ≤ N →
      CacheAddSlots u body base height q heap → q 7 = BitVec.ofNat 64 i →
      q 5 = BitVec.ofNat 64 body.outputs.val.length → q 6 = d + BitVec.ofNat 64 (8 * i) →
      Leads G.p G.lib ⟨0x2f55f2#64, q, heap⟩
        (Returned G ⟨btcdRV64CacheAddAllBase, u, heap⟩
          (cacheAllHolds (u 2) (u 10) ++ (ms ++ es) ++ ks)
          (cacheAllCost G W (body.outputs.val.drop i) N) fun q last =>
            q 10 = 0#64 ∧ q 11 = 0#64 ∧ (∀ s ∈ ks, Same s heap last) ∧ ∃ ms' es' f' ws,
              CoinsAt G (S.keep last ws) W last (u 10 + 24#64) ms' es' f'
                (t.putAll ⟨height, base⟩ (body.creates.drop i)) (n + j) ∧
              (∀ s ∈ ms', Fresh G heap last ms s) ∧ (∀ s ∈ es', Fresh G heap last es s) ∧
              (∀ s ∈ ws, Fresh G heap last [] s) ∧ ∀ s ∈ ws, Away s (ms' ++ es' ++ ks)) := by
  induction j with
  | zero =>
    intro i S ext q heap ms es f t n eq code cache now far stable coins le
      ⟨top, thread', back, saved, first, at_, key, count⟩ at7 at5 at6
    obtain rfl : i = body.outputs.val.length := by omega
    delta cacheAllHolds at *
    obtain ⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩ := code
    go_run
    rw [ite_eq_left (le_refl _)]
    go_run
    refine now.back (fun _ _ => rfl) (by with_reducible assumption) rfl
      (by simp only [↓readPut]) (by simp only [↓readPut, readKnown]) ?_
    intro made
    simp only [↓readPut]
    refine ⟨trivial, trivial, fun _ _ => same_refl, ms, es, f, [], ?held, ?one, ?two, ?three, ?four⟩
    case held =>
      rw [List.drop_eq_nil_of_le (by simp [TxBody.creates])]
      exact (extends_keep now.world.still).coins coins
    case one =>
      intro s mem x hit
      have among : s ∈ [(u 2 + 18446744073709551480#64, 136), (u 2 + 8#64, 24),
          (u 10 + 88#64, 8)] ++ (ms ++ es) ++ ks := by simp [mem]
      exact ⟨(now.able s among x hit).1, (now.able s among x hit).2.1, (now.held s among x
        hit).live,
        fun _ => ⟨s, mem, hit⟩⟩
    case two =>
      intro s mem x hit
      have among : s ∈ [(u 2 + 18446744073709551480#64, 136), (u 2 + 8#64, 24),
          (u 10 + 88#64, 8)] ++ (ms ++ es) ++ ks := by simp [mem]
      exact ⟨(now.able s among x hit).1, (now.able s among x hit).2.1, (now.held s among x
        hit).live,
        fun _ => ⟨s, mem, hit⟩⟩
    case three => exact fun _ mem => nomatch mem
    case four => exact fun _ mem => nomatch mem
  | succ j ih =>
    intro i S ext q heap ms es f t n eq code cache now far stable coins le
      ⟨top, thread', back, saved, first, at_, key, count⟩ at7 at5 at6
    delta cacheAllHolds at *
    obtain ⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩ := code
    have lt : i < body.outputs.val.length := by omega
    have outs' := ext.pointers (fun _ _ h => ext.output h) outs
    obtain ⟨shown, own, out⟩ := outs'.at_ lt
    go_run
    rw [ite_eq_right (by rw [toInt_small (by omega), toInt_small (by omega)]; omega)]
    generalize at_a : d + BitVec.ofNat 64 (8 * i) = a at *
    have still := now.world.still
    have skirts := now.skirts
    go_run
    have apart_ks : ∀ s ∈ ks, Away s ([(u 2 + 18446744073709551480#64, 136), (u 2 + 8#64, 24),
        (u 10 + 88#64, 8)] ++ (ms ++ es)) := fun s mem q one =>
      (List.mem_append.mp one).elim (stable s mem q) fun one =>
        (far q one s (List.mem_append_right _ mem)).symm
    have other := now.pool apart_ks
    have now₁ := now.drop_pool
    have pool := now₁.pool fun s mem q one => far s mem q (List.mem_append_left _ one)
    have now₀ := now₁.drop_pool
    refine leads_callCacheAdd (out := body.outputs.val[i]) (base := base) (height := height)
      (f := f) (t := t) (n := n) (o := ⟨body.txid, UInt32.ofNat i⟩) (b := S.data a) (v := u 10)
      rt tokens (OpcodeRecords.more table ext) lib room (ext.constant type) (ext.constant byte)
        now₀ pool
      (other.less fun s mem => ⟨s, List.mem_append_left _ mem, .refl⟩)
      (fun s mem q one => far s mem q (List.mem_append_right _ one)) ?code ?cache ?coins out
      (short _ (List.getElem_mem lt)) low ?stores ?link ?top ?thread ?at10 ?at11 ?first ?at_ ?key
      le_rfl ?sub ?use ?inner ?cheap ?args total ?off ?next
    case code => exact ⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩
    case cache => exact cache
    case coins =>
      refine coins.same lib.toCoinMapRules (fun s mem => ?_) fun s mem => ?_
      · refine pool.same (w := [(u 2 + 18446744073709551480#64, 136)]) ?_ ?_ s
          (List.mem_append_left _ mem) <;> go_side
      · refine pool.same (w := [(u 2 + 18446744073709551480#64, 136)]) ?_ ?_ s
          (List.mem_append_right _ mem) <;> go_side
    case first => simp only [↓readPut]; cases base <;> rfl
    case at_ => simp only [↓readPut]; exact signed_height low
    case cheap =>
      rw [List.drop_eq_getElem_cons lt]
      simp only [cacheAllCost, List.map_cons, List.sum_cons]
      have := lib.mono (show n ≤ N by omega)
      exact (Nat.add_le_add_left this _).trans (Nat.le_add_right _ _)
    case key =>
      refine keyAt_spend (fun k lt => ?_) ?_
      · refine .trans (copy_halves (n := 8) (m := heap) (b := u 2 + 18446744073709551556#64)
          (fun k lt => ?_) k (by simpa using lt)) (key k lt)
        interval_cases k <;> simp only [Nat.reduceMul, BitVec.add_assoc, addLiterals,
          readMemory] <;> exact half_copied _ _
      · simp only [BitVec.add_assoc, addLiterals, readMemory]
        rw [signed_height (by omega), height_stored (by omega)]
        exact congrArg _ (UInt32.toNat_ofNat_of_lt' (show i < 4294967296 by omega)).symm
    case next =>
      intro q₀ heap₀ t₀ th₀ was₀
      have mid_world := was₀.world
      have mid_live := was₀.live
      revert q₀ heap₀ t₀ th₀ was₀
      go_next q heap' ⟨other', same, zero, ms', es', f', vs, coins', pool', far'', fresh', one, two,
        three, four⟩
      go_run 0x132
      have split : cacheAllCost G W (body.outputs.val.drop i) N =
          cacheAddCost G W body.outputs.val[i] N +
            cacheAllCost G W (body.outputs.val.drop (i + 1)) N := by
        rw [List.drop_eq_getElem_cons lt]
        simp only [cacheAllCost, List.map_cons, List.sum_cons]
      have after := now.less
        (w' := [(u 2 + 18446744073709551480#64, 136), (u 2 + 8#64, 24), (u 10 + 88#64, 8)])
        (l' := [(u 2 + 18446744073709551480#64, 136), (u 2 + 8#64, 24), (u 10 + 88#64, 8)])
        (n' := []) (d := D + 96) (k' := cacheAllCost G W (body.outputs.val.drop (i + 1)) N)
        (fun s mem => ⟨s, mem, .refl⟩) (fun s mem => ⟨s, mem, .refl⟩) (fun _ mem => nomatch mem)
        le_rfl (by
          rw [split]
          have := lib.mono (show n ≤ N by omega)
          simp only [cacheAddCost]
          omega)
      have all := (after.with_pool other').with_pool pool'
      have inner : Covered ([(u 2 + 18446744073709551480#64, 136), (u 2 + 8#64, 24),
          (u 10 + 88#64, 8)] ++ (ms' ++ es') ++ ks)
          ([(u 2 + 18446744073709551480#64, 136), (u 2 + 8#64, 24), (u 10 + 88#64, 8)] ++ ks ++
            (ms' ++ es' ++ vs)) := fun s mem => by
        refine ⟨s, ?_, .refl⟩
        rcases List.mem_append.mp mem with mem | mem
        · rcases List.mem_append.mp mem with mem | mem
          · exact List.mem_append_left _ (List.mem_append_left _ mem)
          · exact List.mem_append_right _ (List.mem_append_left _ mem)
        · exact List.mem_append_left _ (List.mem_append_right _ mem)
      have lasting : ∀ s ∈ vs, Lasting G heap' s := fun s mem =>
        (three s mem).lasting mid_world (fun _ mem => nomatch mem)
      have clear : ∀ s ∈ [(u 2 + 18446744073709551480#64, 136), (u 2 + 8#64, 24),
          (u 10 + 88#64, 8)] ++ (ms' ++ es') ++ ks, Away s vs := fun s mem v one => by
        rcases List.mem_append.mp mem with mem | mem
        · rcases List.mem_append.mp mem with mem | mem
          · exact fresh_away (three v one) (fun x hit => mid_live x (now₀.held s mem x
            hit).live) away_nil
          · exact (four v one s mem).symm
        · exact (far'' v (List.mem_append_right _ one) s mem).symm
      have onward := all.keep (K := vs) lasting inner inner clear
      have back' := ih (i + 1) (S.keep heap' vs) (ext.trans (extends_keep still))
        (Btcd.RiscV.put (Btcd.RiscV.put (Btcd.RiscV.put (Btcd.RiscV.put q 8 (BitVec.ofNat 64 i)) 7
          (BitVec.ofNat 64 i + 1#64)) 6 (a + 8#64)) 5 (BitVec.ofNat 64 body.outputs.val.length))
        heap' ms' es' f' (t.put ⟨body.txid, UInt32.ofNat i⟩
          ⟨body.outputs.val[i], ⟨height, base⟩⟩) (n + 1) (by omega)
        ⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩ cache onward
        (fun s mem q one => by
          rcases List.mem_append.mp one with one | one
          · exact pool'.away s (List.mem_append_left _ mem) q one
          · exact far'' s (List.mem_append_left _ mem) q one)
        stable coins' (by omega) ?slots ?at7 ?at5 ?at6
      case slots =>
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        all_goals try simp only [↓readPut]
        all_goals try simp only [readMemory]
        case refine_2 => exact thread.symm
        case refine_7 => exact key.same (Hash256.length_val _) (by region)
      case at7 =>
        simp only [↓readPut]
        exact (BitVec.ofNat_add i 1).symm
      case at5 => simp only [↓readPut]
      case at6 =>
        simp only [↓readPut, ← at_a, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
      refine back'.mono fun state back => ?_
      refine all.onward inner back fun result => ?_
      obtain ⟨zero', one', same', ms'', es'', f'', ws, coins'', new, new', new'', away''⟩ := result
      refine ⟨zero', one', fun s mem => same_trans (same s mem) (same' s mem), ms'', es'', f'',
        vs ++ ws, ?held, ?maps, ?entries, ?copies, ?apart⟩
      case held =>
        rw [creates_drop lt, show n + (j + 1) = n + 1 + j by omega, ← keep_keep]
        exact coins''
      case maps =>
        exact fun s mem => fresh_twice (new s mem)
          (fun o mem => fresh_earlier (one o mem) mid_live) now.live
      case entries =>
        exact fun s mem => fresh_twice (new' s mem)
          (fun o mem => fresh_earlier (two o mem) mid_live) now.live
      case copies =>
        intro s mem
        rcases List.mem_append.mp mem with mem | mem
        · exact fun x hit => ⟨(three s mem x hit).1, (three s mem x hit).2.1,
            back.live x (three s mem x hit).2.2.1,
            fun use => (three s mem x hit).2.2.2 (mid_live x use)⟩
        · exact fresh_earlier (new'' s mem) now.live
      case apart =>
        intro s mem x one'
        rcases List.mem_append.mp mem with mem | mem
        swap
        · exact away'' s mem x one'
        have live : ∀ y, Hits s y → G.heap.live heap' y := fun y hit => (three s mem y hit).2.2.1
        rcases List.mem_append.mp one' with one' | one'
        · rcases List.mem_append.mp one' with one' | one'
          · exact fresh_away (new x one') live
              (fun o mem' => four s mem o (List.mem_append_left _ mem')) 
          · exact fresh_away (new' x one') live
              (fun o mem' => four s mem o (List.mem_append_right _ mem'))
        · exact far'' s (List.mem_append_right _ mem) x one'
    case at11 =>
      simp only [↓readPut]
      exact read_still (start := S.start) (I := S.I) (fun x hit => by
        refine Eq.trans ?_ (still x hit)
        refine (?_ : Changes [(u 2 + 18446744073709551480#64, 136)] heap _) x
          (outside_iff.mpr fun q one other => ?_)
        · region
        · obtain rfl := List.mem_singleton.mp one
          exact skirts _ (by simp) x hit other) own .refl
    all_goals go_side

set_option maxRecDepth 65536 in
/-- The cache is at X10 and the btcutil.Tx is at X11. X12 has the height. The copies of the
scripts `ws` are inputs behind the call. -/
theorem leads_cacheAddAll {bs : List Word} {vs : List (Word × Nat)} {txs : List Tx} {tx : Tx}
    {i : Nat} (rt : Runtime G) (tokens : TokenLibrary G) (blocks : BlockLibrary G)
    (msg : MessageLibrary G) (lib : MapSliceLibrary G W D) (table : OpcodeRecords G S)
    (room : G.deep + 368 ≤ D)
    (type : Constant S btcdRV64CoinEntryTypeBase btcdRV64CoinEntryType)
    (byte : Constant S btcdRV64ByteTypeBase btcdRV64ByteType) (gl : Globals G S)
    (types : BtcdTypes S) (types' : MerkleTypes S) (code : CoinCode G.p m)
    (cache : Linked G.p BtcdCacheRV64.image m)
    (ready : Ready G S r m [(r 2 + 8#64, 24), (r 10 + 88#64, 8)]
      (ms ++ es ++ (boxCells bs ++ vs)) (D + 232)
      (idCost G tx + cacheAllCost G W tx.body.outputs.val (n + tx.body.outputs.val.length)))
    (able : ∀ s ∈ ms ++ es ++ (boxCells bs ++ vs), Able G S s)
    (far : ∀ s ∈ ms ++ es, Away s (boxCells bs ++ vs))
    (args : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 24))
    (total : Owned G.p.readable G.p.writable 8 (r 10 + 88#64, 8))
    (coins : CoinsAt G S W m (r 10 + 24#64) ms es f t n) (ids : IdsAt G S m bs vs txs)
    (one : bs[i]? = some (r 11)) (two : txs[i]? = some tx) (small : tx.strippedSize < 2 ^ 31)
    (few : tx.body.outputs.val.length < 2 ^ 31)
    (short : ∀ o ∈ tx.body.outputs.val, o.scriptPubKey.code.val.length < 2 ^ 31)
    (at_ : r 12 = BitVec.ofNat 64 height) (low : height < 2 ^ 31) :
    Leads G.p G.lib ⟨btcdRV64CacheAddAllBase, r, m⟩
      (Returned G ⟨btcdRV64CacheAddAllBase, r, m⟩
        ([(r 2 + 8#64, 24), (r 10 + 88#64, 8)] ++ (ms ++ es ++ (boxCells bs ++ vs)))
        (idCost G tx + cacheAllCost G W tx.body.outputs.val (n + tx.body.outputs.val.length))
        fun q heap => q 10 = 0#64 ∧ q 11 = 0#64 ∧ ∃ ms' es' f' vs' ws,
          CoinsAt G (S.keep heap ws) W heap (r 10 + 24#64) ms' es' f'
            (t.putAll ⟨height, decide tx.Coinbase⟩ tx.body.creates)
            (n + tx.body.outputs.val.length) ∧
          IdsAt G (S.keep heap ws) heap bs vs' txs ∧
          (∀ s ∈ ms', Fresh G m heap ms s) ∧ (∀ s ∈ es', Fresh G m heap es s) ∧
          (∀ s ∈ ws, Fresh G m heap [] s) ∧
          (∀ s ∈ ms' ++ es' ++ ws, Away s (boxCells bs ++ vs')) ∧
          (∀ s ∈ boxCells bs ++ vs', Fresh G m heap (boxCells bs ++ vs) s) ∧
          ∀ s ∈ ws, Away s (ms' ++ es')) := by
  have pool := ready.pool (l := []) (hs := ms ++ es ++ (boxCells bs ++ vs)) able
    (fun _ _ _ mem => nomatch mem) (n := 136) (by omega) rfl
  have ready' := ready.known (l := []) (hs := ms ++ es ++ (boxCells bs ++ vs))
  have box := ids.box one two
  have head := box.shown
  have head' := box.own
  have body := box.msg.shown
  have body' := box.msg.own
  have outs := box.msg.outputs
  have count := box.msg.outs.len
  simp only [BitVec.add_assoc, addLiterals] at count
  clear ready able
  obtain ⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩ := code
  go_start 136
  replace now := now.widen (hs := ms ++ es ++ (boxCells bs ++ vs))
  simp only [subLiteral, List.cons_append, List.nil_append] at pool now
  go_run 0x30
  refine leads_name (fun mid => (Now G S _ _ _ _ _ _ _ mid ∧ Pool G S _ _ _ _ mid) ∧
    (CoinsAt G S W mid (r 10 + 24#64) ms es f t n ∧ IdsAt G S mid bs vs txs) ∧
    (CoinCode G.p mid ∧ Linked G.p BtcdCacheRV64.image mid) ∧
    readLE mid (r 2 + 18446744073709551480#64) 8 = r 1 ∧ readLE mid (r 2 + 8#64) 8 = r 10 ∧
    readLE mid (r 2 + 16#64) 8 = r 11 ∧ readLE mid (r 2 + 24#64) 4 = BitVec.ofNat 64 height)
    ⟨⟨now.stores ?_, pool.stores now.able ?_⟩, ⟨coins.same lib.toCoinMapRules ?_ ?_,
      ids.same ?_⟩, ⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, cache⟩, ?_, ?_,
      ?_, ?_⟩ ?_
  case refine_10 =>
    clear now pool coins ids jumps reads sigs scripts merkle sizes sanity code cache
    intro mid ⟨⟨now, pool⟩, ⟨coins, ids⟩, ⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity,
      code⟩, cache⟩, back, saved, saved', at_⟩
    refine leads_meet_keep now pool
      (leads_cacheCoinbase (x := r 2) (v := r 10) (b := r 11) blocks gl jumps cache
        now pool (by omega) frame args box ?_ ?_ ?_ saved saved') ?_
    · simp only [↓readPut]
    · simp only [↓readPut]
    · simp only [↓readPut]
    intro q heap ⟨top, thread', flag, at11⟩ now still spares pool bytes frozen
    replace coins := coins.same lib.toCoinMapRules
      (fun s mem => bytes s (List.mem_append_left _ (List.mem_append_left _ mem)))
      fun s mem => bytes s (List.mem_append_left _ (List.mem_append_right _ mem))
    replace ids := ids.same fun s mem => bytes s (List.mem_append_right _ mem)
    clear bytes
    rv_transport frozen
    have skirts := now.skirts
    go_run
    refine leads_askId now pool.split.2 pool.split.1 (fun s one t two => (far t two s one).symm)
      ?ids rt msg types types' jumps merkle sizes (i := i) ?one two small ?stores ?link ?top ?thread
      ?deep ?sub ?use ?inner ?cheap ?spill ?next
    case ids =>
      refine ids.same (pool.split.2.same
        (w := [(r 2 + 18446744073709551480#64, 136)]) ?_ ?_) <;> go_side
    case one => simpa only [↓readPut] using one
    case next =>
      clear pool
      go_next q mid' ⟨pool, bytes, ⟨more, ids, ⟨pool', far', fresh⟩, mem⟩, shown, value⟩
      have clear := pool'.away _ (List.mem_append_right _ mem)
      go_run 0xc6
      go_copy heap
      have key : Symbolic.Bytes heap (r 2 + 18446744073709551556#64) tx.txid.bytes :=
        fun i lt => (copy i (by simpa using lt)).trans
          (value.same (Hash256.length_val _) (by region) i lt)
      go_run 0x132
      have stores : Changes [(r 2 + 18446744073709551480#64, 136)] mid'
        (Btcd.RiscV.storeLE 8 heap (r 2 + 18446744073709551600#64)
          (BitVec.ofNat 64 tx.body.outputs.val.length)) := by region
      have kept := pool.same (by region) stores
      have kept' := pool'.same (by region) stores
      obtain ⟨now, pools⟩ := now.commit (pool.join pool') (stores.mono (by simp))
      generalize at_last : Btcd.RiscV.storeLE 8 heap (r 2 + 18446744073709551600#64)
        (BitVec.ofNat 64 tx.body.outputs.val.length) = last at *
      have all := now.with_pool pools
      have inner : Covered ([(r 2 + 18446744073709551480#64, 136), (r 2 + 8#64, 24),
          (r 10 + 88#64, 8)] ++ (ms ++ es) ++ (boxCells bs ++ (vs ++ more)))
          ([(r 2 + 18446744073709551480#64, 136), (r 2 + 8#64, 24), (r 10 + 88#64, 8)] ++
            (ms ++ es ++ (boxCells bs ++ (vs ++ more)))) := fun s mem =>
        ⟨s, by rwa [List.append_assoc] at mem, .refl⟩
      have restart := all.keep (K := []) (fun _ mem => nomatch mem) inner inner
        (fun _ _ _ mem => nomatch mem)
      rw [Nat.add_sub_cancel_left] at restart all
      have still := now.world.still
      have fill := leads_cacheAddEach (body := tx.body) (u := r) (base := decide tx.Coinbase)
        (height := height) (N := n + tx.body.outputs.val.length)
        (ks := boxCells bs ++ (vs ++ more))
        (d := readLE S.start (readLE S.start (r 11) 8 + 32#64) 8)
        rt tokens table lib room type byte outs few short low link thread frame args total away
        separate0 tx.body.outputs.val.length 0 (S.keep last []) (extends_keep still)
        (Btcd.RiscV.put (Btcd.RiscV.put (Btcd.RiscV.put (Btcd.RiscV.put q 10 (q 10 + 32#64)) 7 0#64)
          6 (readLE S.start (readLE S.start (r 11) 8 + 32#64) 8)) 5
          (BitVec.ofNat 64 tx.body.outputs.val.length))
      have back' := fill last ms es f t n (by omega)
        ⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩ cache
        (by rw [List.drop_zero]; exact restart)
        (fun s mem q one => by
          rcases List.mem_append.mp one with one | one
          · exact pools.split.1.away s mem q one
          · exact (far' q one s mem).symm)
        pools.split.2.away
        ((extends_keep still).coins (coins.same lib.toCoinMapRules
          (fun s mem => same_trans (bytes s (List.mem_append_left _ mem))
            (kept s (List.mem_append_left _ mem)))
          fun s mem => same_trans (bytes s (List.mem_append_right _ mem))
            (kept s (List.mem_append_right _ mem))))
        (Nat.le_refl _) ?slots ?at7 ?at5 ?at6
      case slots =>
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        case refine_1 => simp only [↓readPut]; try exact top
        case refine_2 => simp only [↓readPut]; try exact thread.symm
        case refine_3 => rw [← at_last]; simp only [readMemory]
        case refine_4 => rw [← at_last]; simp only [readMemory]
        case refine_5 =>
          rw [← at_last]
          simp only [readMemory, decide_eq_true_eq]
          split <;> rfl
        case refine_6 => rw [← at_last]; simp only [readMemory]
        case refine_7 =>
          rw [← at_last]
          exact key.same (Hash256.length_val _) (by region)
        case refine_8 => rw [← at_last]; simp only [readMemory]
      case at7 => simp only [↓readPut]
      case at5 => simp only [↓readPut]
      case at6 => simp only [↓readPut, Nat.mul_zero, BitVec.add_zero]
      refine back'.mono fun state done => ?_
      rw [List.drop_zero] at done
      refine all.onward inner done fun result => ?_
      have after := done.still all.world ready'.stack.high fun s mem => by
        obtain ⟨u, among, part⟩ := inner s mem
        exact (all.able u among).part part
      have still' : Still S.I S.start state.mem := fun x own =>
        (after x own).trans (now.world.still x own)
      obtain ⟨zero', one', same', ms'', es'', f'', ws, coins'', new, new', new'', away''⟩ := result
      have live : ∀ u ∈ boxCells bs ++ (vs ++ more), ∀ x, Hits u x → G.heap.live last x :=
        fun u mem x hit => (pools.split.2.held u mem x hit).live
      refine ⟨zero', one', ms'', es'', f'', vs ++ more, ws, ?held, ?boxed, ?maps, ?entries,
        ?strings, ?spread, ?stored,
        fun s mem x among => away'' s mem x (List.mem_append_left _ among)⟩
      case held =>
        rw [keep_keep, List.nil_append, List.drop_zero] at coins''
        exact coins''
      case boxed =>
        exact (extends_keep still').ids (ids.same fun s mem =>
          same_trans (kept' s mem) (same' s mem))
      case maps => exact fun s mem => fresh_earlier (new s mem) now.live
      case entries => exact fun s mem => fresh_earlier (new' s mem) now.live
      case strings => exact fun s mem => fresh_earlier (new'' s mem) now.live
      case spread =>
        intro s mem u umem
        rcases List.mem_append.mp mem with mem | mem
        swap
        · exact away'' s mem u (List.mem_append_right _ umem)
        rcases List.mem_append.mp mem with mem | mem
        · exact (fresh_away (new s mem) (live u umem) fun o among =>
            far' u umem o (List.mem_append_left _ among)).symm
        · exact (fresh_away (new' s mem) (live u umem) fun o among =>
            far' u umem o (List.mem_append_right _ among)).symm
      case stored =>
        exact fun s mem x hit => ⟨(fresh s mem x hit).1, (fresh s mem x hit).2.1,
          done.live x (live s mem x hit), (fresh s mem x hit).2.2.2⟩
    all_goals go_side
  case refine_3 =>
    refine fun s mem => pool.same (w := [(r 2 + 18446744073709551480#64, 136),
      (r 2 + 8#64, 24), (r 10 + 88#64, 8)]) ?_ ?_ s
      (List.mem_append_left _ (List.mem_append_left _ mem)) <;> go_side
  case refine_4 =>
    refine fun s mem => pool.same (w := [(r 2 + 18446744073709551480#64, 136),
      (r 2 + 8#64, 24), (r 10 + 88#64, 8)]) ?_ ?_ s
      (List.mem_append_left _ (List.mem_append_right _ mem)) <;> go_side
  case refine_5 =>
    refine fun s mem => pool.same (w := [(r 2 + 18446744073709551480#64, 136),
      (r 2 + 8#64, 24), (r 10 + 88#64, 8)]) ?_ ?_ s (List.mem_append_right _ mem) <;> go_side
  all_goals first
    | (simp only [readMemory]; exact height_stored low)
    | simp only [readMemory]
    | go_side

end BtcLean.Impl.ISA.RV64.Chain
