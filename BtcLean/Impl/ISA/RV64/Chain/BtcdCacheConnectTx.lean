import BtcLean.Impl.ISA.RV64.Chain.BtcdCacheSpendAll
import BtcLean.Impl.ISA.RV64.Chain.SanityMore

/-!
  # Connecting a transaction to btcd's coin cache on RV64

  `connectTransaction` spends the inputs of a transaction with `addTxIns` and then adds its
  outputs with `addTxOuts`. It stops if a coin is missing.

  Checked claims:
  * `leads_cacheConnectTx`: what `(*utxoCache).connectTransaction` does to the cache, the spent
    coins and the ids of the transactions.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {W : CoinMapView} {r : Nat → Word} {m m' : Memory}
  {f : List (BitVec 8) → Option Word} {t : CoinTable} {n D E depth k room height : Nat}
  {sp v b h : Word} {ms es zs vs w l new : List (Word × Nat)} {bs : List Word} {txs : List Tx}
  {tx : Tx} {i : Nat} {base : OutPoint → Option Coin} {cost : Nat → Nat} {A : Activation}
  {post : State → Prop} {coins : List Coin}

/-- Connecting a transaction to a cache with at most `n` entries takes at most this much. -/
def cacheTxCost (G : Program) (W : CoinMapView) (cost : Nat → Nat) (tx : Tx) (n : Nat) : Nat :=
  cacheSpendsCost G cost tx.body.inputs.val.length (n + tx.body.inputs.val.length) +
    (idCost G tx + cacheAllCost G W tx.body.outputs.val
      (n + tx.body.inputs.val.length + tx.body.outputs.val.length))

/-- What connecting `tx` leaves behind. The cache is at `v`, and `h` is the header of the spent
coins. btcd had the table `t` with the spent coins `coins`. The table has at most `N` keys behind
the call. -/
def CacheConnected (G : Program) (S : Given) (W : CoinMapView) (base : OutPoint → Option Coin)
    (start : Memory) (v h : Word) (height : Nat) (t : CoinTable) (N room : Nat) (tx : Tx)
    (bs : List Word) (txs : List Tx) (ms es zs vs : List (Word × Nat)) (coins : List Coin)
    (q : Nat → Word) (heap : Memory) : Prop :=
  ∃ t' taken all ms' es' f' vs' ws, CoinTable.SpendRun base t (spentBy tx) t' taken all ∧
    (q 10 = 0#64 ↔ all = true) ∧
    CoinsAt G (S.keep heap ws) W heap (v + 24#64) ms' es' f'
      (if all then t'.putAll ⟨height, decide tx.Coinbase⟩ tx.body.creates else t') N ∧
    SpentAt G (S.keep heap ws) heap h zs (coins ++ taken) room ∧
    IdsAt G (S.keep heap ws) heap bs vs' txs ∧
    (∀ s ∈ ms', Fresh G start heap ms s) ∧ (∀ s ∈ es', Fresh G start heap es s) ∧
    (∀ s ∈ ws, Fresh G start heap [] s) ∧ (∀ s ∈ zs, Fresh G start heap zs s) ∧
    (∀ s ∈ boxCells bs ++ vs', Fresh G start heap (boxCells bs ++ vs) s) ∧
    (∀ s ∈ ms' ++ es' ++ ws, Away s (zs ++ (boxCells bs ++ vs'))) ∧
    (∀ s ∈ zs, Away s (boxCells bs ++ vs')) ∧ ∀ s ∈ ws, Away s (ms' ++ es')

/-- A call of `addTxIns`. The ranges `ks` stay as they are. -/
private theorem leads_callSpendIns {ks : List (Word × Nat)} (rt : Runtime G)
    (errors : ErrorLibrary G) (lib : MapSliceLibrary G W D)
    (fetch : FetchLibrary G W E base cost) (blocks : BlockLibrary G) (gl : Globals G S)
    (type : Constant S btcdRV64OutPointTypeBase btcdRV64OutPointType)
    (spentType : Constant S btcdRV64SpentOutTypeBase btcdRV64SpentOutType)
    (code : CoinCode G.p m') (cache : Linked G.p BtcdCacheRV64.image m')
    (now : Now G S A sp depth w l new k m) (pool : Pool G S A sp l (ms ++ es ++ zs) m)
    (other : Pool G S A sp l ks m) (apartK : ∀ s ∈ ms ++ es ++ zs, Away s ks)
    (far : ∀ s ∈ ms ++ es, Away s zs)
    (table : CoinsAt G S W m' (v + 24#64) ms es f t n) (box : BoxAt G S b tx)
    (few : tx.body.inputs.val.length < 2 ^ 31)
    (spent : SpentAt G S m' h zs coins (room + tx.body.inputs.val.length))
    (stores : Changes w m m') (link : (r 1).toNat % 2 = 0) (top : r 2 = sp)
    (thread : r 27 = G.thread) (at10 : r 10 = v) (at11 : r 11 = b) (at12 : r 12 = h)
    (deep : max D E + 280 ≤ depth) (sub : Covered [(sp + 8#64, 24), (v + 88#64, 8)] w)
    (use : Covered [(sp + 8#64, 24), (v + 88#64, 8)] l) (inner : Covered w l)
    (cheap : cacheSpendsCost G cost tx.body.inputs.val.length
      (n + tx.body.inputs.val.length) ≤ k)
    (args : Owned G.p.readable G.p.writable 8 (sp + 8#64, 24))
    (total : Owned G.p.readable G.p.writable 8 (v + 88#64, 8))
    (db : Shown G.p.readable 8 (v, 8)) (sep : Apart (sp + 8#64, 24) (v + 88#64, 8))
    (next : ∀ q heap, q 2 = sp → q 27 = G.thread → Now G S A sp depth w l new k m' →
      Now G S A sp depth w l new (k - cacheSpendsCost G cost tx.body.inputs.val.length
        (n + tx.body.inputs.val.length)) heap → Still S.I S.start heap →
      Spares l [(sp + 8#64, 24), (v + 88#64, 8)] m' heap →
      (∀ hs', (∀ s ∈ hs', Fresh G m' heap (ms ++ es ++ zs) s) → Pool G S A sp l hs' heap ∧
          (∀ s ∈ hs', Away s ks) ∧ ∀ s ∈ hs', Fresh G A.mem heap (ms ++ es ++ zs) s) ∧
        Pool G S A sp l ks heap ∧ (∀ s ∈ ks, Same s m heap) ∧
        CacheSpentAll G S W base m' v h t (n + tx.body.inputs.val.length) room (spentBy tx)
          ms es zs coins q heap →
      Frozen G.p m' heap → Leads G.p G.lib ⟨r 1, q, heap⟩ post) :
    Leads G.p G.lib ⟨btcdRV64CacheSpendAllBase, r, m'⟩ post := by
  subst top at10 at11 at12
  have ready := now.ready_pool pool stores link rfl thread sub use (qs := [])
    (fun _ mem => nomatch mem) deep cheap
    ⟨fun _ mem => (List.mem_singleton.mp mem) ▸ sep, fun _ mem => (nomatch mem), trivial⟩
  refine leads_renew (rs := [(r 2 + 8#64, 24), (r 10 + 88#64, 8)]) now pool other apartK
    (leads_cacheSpendAll rt errors lib fetch blocks gl type spentType code cache ready pool.able
      far args total db table box few spent) stores rfl thread sub use inner cheap
    fun q heap top thread was after still spares out frozen => ?_
  exact next q heap top thread was after still spares out frozen

/-- A call of `addTxOuts`. The ranges of the spent coins stay as they are. -/
private theorem leads_callAddOuts (rt : Runtime G) (tokens : TokenLibrary G)
    (blocks : BlockLibrary G) (msg : MessageLibrary G) (lib : MapSliceLibrary G W D)
    (table : OpcodeRecords G S) (deeper : G.deep + 368 ≤ D)
    (type : Constant S btcdRV64CoinEntryTypeBase btcdRV64CoinEntryType)
    (byte : Constant S btcdRV64ByteTypeBase btcdRV64ByteType) (gl : Globals G S)
    (types : BtcdTypes S) (types' : MerkleTypes S) (code : CoinCode G.p m')
    (cache : Linked G.p BtcdCacheRV64.image m')
    (now : Now G S A sp depth w l new k m)
    (pool : Pool G S A sp l (ms ++ es ++ (boxCells bs ++ vs)) m)
    (other : Pool G S A sp l zs m)
    (apartK : ∀ s ∈ ms ++ es ++ (boxCells bs ++ vs), Away s zs)
    (far : ∀ s ∈ ms ++ es, Away s (boxCells bs ++ vs))
    (coins' : CoinsAt G S W m' (v + 24#64) ms es f t n) (ids : IdsAt G S m' bs vs txs)
    (one : bs[i]? = some b) (two : txs[i]? = some tx) (small : tx.strippedSize < 2 ^ 31)
    (few : tx.body.outputs.val.length < 2 ^ 31)
    (short : ∀ o ∈ tx.body.outputs.val, o.scriptPubKey.code.val.length < 2 ^ 31)
    (low : height < 2 ^ 31) (stores : Changes w m m') (link : (r 1).toNat % 2 = 0)
    (top : r 2 = sp) (thread : r 27 = G.thread) (at10 : r 10 = v) (at11 : r 11 = b)
    (at12 : r 12 = BitVec.ofNat 64 height) (deep : D + 232 ≤ depth)
    (sub : Covered [(sp + 8#64, 24), (v + 88#64, 8)] w)
    (use : Covered [(sp + 8#64, 24), (v + 88#64, 8)] l) (inner : Covered w l)
    (cheap : idCost G tx + cacheAllCost G W tx.body.outputs.val
      (n + tx.body.outputs.val.length) ≤ k)
    (args : Owned G.p.readable G.p.writable 8 (sp + 8#64, 24))
    (total : Owned G.p.readable G.p.writable 8 (v + 88#64, 8))
    (sep : Apart (sp + 8#64, 24) (v + 88#64, 8))
    (next : ∀ q heap, q 2 = sp → q 27 = G.thread → Now G S A sp depth w l new k m' →
      Now G S A sp depth w l new (k - (idCost G tx + cacheAllCost G W tx.body.outputs.val
        (n + tx.body.outputs.val.length))) heap → Still S.I S.start heap →
      Spares l [(sp + 8#64, 24), (v + 88#64, 8)] m' heap →
      (∀ hs', (∀ s ∈ hs', Fresh G m' heap (ms ++ es ++ (boxCells bs ++ vs)) s) →
          Pool G S A sp l hs' heap ∧ (∀ s ∈ hs', Away s zs) ∧
            ∀ s ∈ hs', Fresh G A.mem heap (ms ++ es ++ (boxCells bs ++ vs)) s) ∧
        Pool G S A sp l zs heap ∧ (∀ s ∈ zs, Same s m heap) ∧
        (q 10 = 0#64 ∧ q 11 = 0#64 ∧ ∃ ms' es' f' vs' ws,
          CoinsAt G (S.keep heap ws) W heap (v + 24#64) ms' es' f'
            (t.putAll ⟨height, decide tx.Coinbase⟩ tx.body.creates)
            (n + tx.body.outputs.val.length) ∧
          IdsAt G (S.keep heap ws) heap bs vs' txs ∧
          (∀ s ∈ ms', Fresh G m' heap ms s) ∧ (∀ s ∈ es', Fresh G m' heap es s) ∧
          (∀ s ∈ ws, Fresh G m' heap [] s) ∧
          (∀ s ∈ ms' ++ es' ++ ws, Away s (boxCells bs ++ vs')) ∧
          (∀ s ∈ boxCells bs ++ vs', Fresh G m' heap (boxCells bs ++ vs) s) ∧
          ∀ s ∈ ws, Away s (ms' ++ es')) →
      Frozen G.p m' heap → Leads G.p G.lib ⟨r 1, q, heap⟩ post) :
    Leads G.p G.lib ⟨btcdRV64CacheAddAllBase, r, m'⟩ post := by
  subst top at10 at11
  have ready := now.ready_pool pool stores link rfl thread sub use (qs := [])
    (fun _ mem => nomatch mem) deep cheap
    ⟨fun _ mem => (List.mem_singleton.mp mem) ▸ sep, fun _ mem => (nomatch mem), trivial⟩
  refine leads_renew (rs := [(r 2 + 8#64, 24), (r 10 + 88#64, 8)]) now pool other apartK
    (leads_cacheAddAll (height := height) rt tokens blocks msg lib table deeper type byte gl
      types types' code cache ready pool.able far args total coins' ids one two small few short
      at12 low) stores rfl thread sub use inner cheap
    fun q heap top thread was after still spares out frozen => ?_
  exact next q heap top thread was after still spares out frozen

set_option maxRecDepth 65536 in
/-- The cache is at X10, the btcutil.Tx is at X11, X12 has the height and X13 is the header of
the spent coins. -/
theorem leads_cacheConnectTx (rt : Runtime G) (errors : ErrorLibrary G) (tokens : TokenLibrary G)
    (blocks : BlockLibrary G) (msg : MessageLibrary G) (lib : MapSliceLibrary G W D)
    (fetch : FetchLibrary G W E base cost) (table : OpcodeRecords G S)
    (deeper : G.deep + 368 ≤ D)
    (outType : Constant S btcdRV64OutPointTypeBase btcdRV64OutPointType)
    (spentType : Constant S btcdRV64SpentOutTypeBase btcdRV64SpentOutType)
    (type : Constant S btcdRV64CoinEntryTypeBase btcdRV64CoinEntryType)
    (byte : Constant S btcdRV64ByteTypeBase btcdRV64ByteType) (gl : Globals G S)
    (types : BtcdTypes S) (types' : MerkleTypes S) (code : CoinCode G.p m)
    (cache : Linked G.p BtcdCacheRV64.image m)
    (ready : Ready G S r m [(r 2 + 8#64, 24), (r 10 + 88#64, 8)]
      (ms ++ es ++ zs ++ (boxCells bs ++ vs)) (max D E + 312)
      (cacheTxCost G W cost tx n))
    (able : ∀ s ∈ ms ++ es ++ zs ++ (boxCells bs ++ vs), Able G S s)
    (far : ∀ s ∈ ms ++ es, Away s (zs ++ (boxCells bs ++ vs)))
    (far' : ∀ s ∈ zs, Away s (boxCells bs ++ vs))
    (args : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 24))
    (total : Owned G.p.readable G.p.writable 8 (r 10 + 88#64, 8))
    (db : Shown G.p.readable 8 (r 10, 8))
    (coins' : CoinsAt G S W m (r 10 + 24#64) ms es f t n) (ids : IdsAt G S m bs vs txs)
    (one : bs[i]? = some (r 11)) (two : txs[i]? = some tx) (small : tx.strippedSize < 2 ^ 31)
    (many : tx.body.inputs.val.length < 2 ^ 31) (few : tx.body.outputs.val.length < 2 ^ 31)
    (short : ∀ o ∈ tx.body.outputs.val, o.scriptPubKey.code.val.length < 2 ^ 31)
    (at_ : r 12 = BitVec.ofNat 64 height) (low : height < 2 ^ 31)
    (spent : SpentAt G S m (r 13) zs coins (room + tx.body.inputs.val.length)) :
    Leads G.p G.lib ⟨btcdRV64CacheConnectBase, r, m⟩
      (Returned G ⟨btcdRV64CacheConnectBase, r, m⟩
        ([(r 2 + 8#64, 24), (r 10 + 88#64, 8)] ++ (ms ++ es ++ zs ++ (boxCells bs ++ vs)))
        (cacheTxCost G W cost tx n)
        (CacheConnected G S W base m (r 10) (r 13) height t
          (n + tx.body.inputs.val.length + tx.body.outputs.val.length) room tx bs txs ms es zs vs
          coins)) := by
  have pool := ready.pool (l := []) (hs := ms ++ es ++ zs ++ (boxCells bs ++ vs)) able
    (fun _ _ _ mem => nomatch mem) (n := 32) (by omega) rfl
  have ready' := ready.known (l := []) (hs := ms ++ es ++ zs ++ (boxCells bs ++ vs))
  have apart : Apart (r 2 + 8#64, 24) (r 10 + 88#64, 8) :=
    ready'.separate.1 _ (List.mem_append_left _ List.mem_cons_self)
  clear ready able
  have box := ids.box one two
  have runtime := lib.runtime
  obtain ⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩ := code
  go_start 32
  replace now := now.widen (hs := ms ++ es ++ zs ++ (boxCells bs ++ vs))
  simp only [subLiteral, List.cons_append, List.nil_append] at pool now
  go_run
  generalize at_mid : Btcd.RiscV.storeLE 4 _ (r 2 + 24#64) (BitVec.ofNat 64 height) = mid
  have stores : Changes [(r 2 + 18446744073709551584#64, 32), (r 2 + 8#64, 24),
      (r 10 + 88#64, 8)] m mid := by
    rw [← at_mid]; region
  have kept := pool.same (by region) stores
  have codeMid : CoinCode G.p mid := by
    rw [← at_mid]; exact ⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩
  have cacheMid : Linked G.p BtcdCacheRV64.image mid := by rw [← at_mid]; exact cache
  clear jumps reads sigs scripts merkle sizes sanity code cache
  obtain ⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩ := codeMid
  have back : readLE mid (r 2 + 18446744073709551584#64) 8 = r 1 := by
    rw [← at_mid]; simp only [readMemory]
  have saved : readLE mid (r 2 + 8#64) 8 = r 10 := by rw [← at_mid]; simp only [readMemory]
  have saved' : readLE mid (r 2 + 16#64) 8 = r 11 := by rw [← at_mid]; simp only [readMemory]
  have level : BitVec.signExtend 64 (BitVec.setWidth 32 (readLE mid (r 2 + 24#64) 4)) =
      BitVec.ofNat 64 height := by
    rw [← at_mid]; simp only [readMemory]; rw [height_stored low]; exact signed_height low
  have apartFrame : Apart (r 2 + 18446744073709551584#64, 32) (r 10 + 88#64, 8) := by
    simpa only [subLiteral] using
      away (r 10 + 88#64, 8) (List.mem_cons_of_mem _ List.mem_cons_self)
  have spill : Owned G.p.readable G.p.writable 8 (r 2 + 18446744073709551592#64, 24) := by
    region
  have sep : Apart (r 2 + 18446744073709551592#64, 24) (r 10 + 88#64, 8) :=
    apart_parts apartFrame (by region) .refl
  refine leads_callSpendIns (v := r 10) (b := r 11) (h := r 13) (n := n) (f := f) (t := t)
    (coins := coins) (room := room) (ms := ms) (es := es) (zs := zs) (ks := boxCells bs ++ vs)
    (tx := tx) (m' := mid) rt errors lib fetch blocks gl outType spentType ?code ?cache now
    pool.split.1 pool.split.2 ?apartK ?far ?table box many ?spent stores ?link ?top ?thread ?at10
    ?at11 ?at12 ?deep ?sub ?use ?inner ?cheap ?args total db ?sep ?next
  case args => simpa only [↓readPut, BitVec.add_assoc, addLiterals] using spill
  case sep => simpa only [↓readPut, BitVec.add_assoc, addLiterals] using sep
  case code => exact ⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩
  case cache => exact cacheMid
  case apartK =>
    intro s mem
    rcases List.mem_append.mp mem with mem | mem
    · exact fun q one => far s mem q (List.mem_append_right _ one)
    · exact far' s mem
  case far => exact fun s mem q one => far s mem q (List.mem_append_left _ one)
  case table =>
    exact coins'.same lib.toCoinMapRules
      (fun s mem => kept s (by simp [mem])) fun s mem => kept s (by simp [mem])
  case spent => exact spent.same fun s mem => kept s (by simp [mem])
  case cheap => exact Nat.le_add_right _ _
  case next =>
    intro q₀ heap₀ t₀ th₀ was₀
    have mid_live := was₀.live
    have mid_world := was₀.world
    have mid_held := was₀.held
    revert q₀ heap₀ t₀ th₀ was₀
    go_next q' heap' ⟨renew, other, same, out⟩
    obtain ⟨t', taken, all, ms', es', f', ws, run, iff, table', spent', fr_ms, fr_es, fr_ws, fr_zs,
      away_zs, ws_away⟩ := out
    have ⟨pool', away_ks, _⟩ := renew (ms' ++ es' ++ zs ++ ws) fun s mem => by
      rcases List.mem_append.mp mem with mem | mem
      · rcases List.mem_append.mp mem with mem | mem
        · rcases List.mem_append.mp mem with mem | mem
          · exact (fr_ms s mem).more (by simp)
          · exact (fr_es s mem).more (by simp)
        · exact (fr_zs s mem).more (by simp)
      · exact (fr_ws s mem).more (by simp)
    have still' := now.world.still
    have ids' : IdsAt G (S.keep heap' ws) heap' bs vs txs :=
      (extends_keep still).ids (ids.same same)
    have keep (s r' : Word × Nat)
        (mem : r' ∈ [(r 2 + 18446744073709551584#64, 32), (r 2 + 8#64, 24), (r 10 + 88#64, 8)])
        (part : Part s r') (one : Apart s (r 2 + 18446744073709551592#64, 24))
        (two : Apart r' (r 10 + 88#64, 8)) : Same s mid heap' := fun x hit =>
      spares r' mem x (part x hit) (outside_iff.mpr fun q among other => by
        rcases List.mem_cons.mp among with rfl | among
        · exact one x hit (by simpa only [BitVec.add_assoc, addLiterals] using other)
        · obtain rfl := List.mem_singleton.mp among
          exact two x (part x hit) other)
    have apartArgs : Apart (r 2 + 8#64, 24) (r 10 + 88#64, 8) := apart
    have back' : readLE heap' (r 2 + 18446744073709551584#64) 8 = r 1 :=
      ((keep (r 2 + 18446744073709551584#64, 8) _ List.mem_cons_self (by region) (by region)
        apartFrame).read (by region)).trans back
    have cacheSlot : readLE heap' (r 2 + 8#64) 8 = r 10 :=
      ((keep (r 2 + 8#64, 8) (r 2 + 8#64, 24) (by simp) (by region) (by region)
        apartArgs).read (by region)).trans saved
    have txSlot : readLE heap' (r 2 + 16#64) 8 = r 11 :=
      ((keep (r 2 + 16#64, 8) (r 2 + 8#64, 24) (by simp) (by region) (by region)
        apartArgs).read (by region)).trans saved'
    have levelSlot : BitVec.signExtend 64 (BitVec.setWidth 32 (readLE heap' (r 2 + 24#64) 4)) =
        BitVec.ofNat 64 height := by
      rw [(keep (r 2 + 24#64, 4) (r 2 + 8#64, 24) (by simp) (by region) (by region)
        apartArgs).read (by region)]
      exact level
    have zsApart : ∀ s ∈ zs, Away s (boxCells bs ++ vs) := fun s mem =>
      away_ks s (List.mem_append_left _ (List.mem_append_right _ mem))
    cases all with
    | false =>
      have failed : q' 10 ≠ 0#64 := fun h => Bool.false_ne_true (iff.mp h)
      go_run
      rw [ite_eq_right failed]
      go_run
      refine now.back (fun _ _ => rfl) (by with_reducible assumption) rfl
        (by simp only [↓readPut]) (by simp only [↓readPut, readKnown]) ?_
      intro made
      refine ⟨t', taken, false, ms', es', f', vs, ws, run, by simp only [↓readPut]; simp [failed],
        ?held, spent', ids',
        fun s h => fresh_before (fr_ms s h) mid_live,
        fun s h => fresh_before (fr_es s h) mid_live,
        fun s h => fresh_before (fr_ws s h) mid_live,
        fun s h => fresh_before (fr_zs s h) mid_live, ?boxes, ?apart1, zsApart, ws_away⟩
      case held => exact table'.grow lib.toCoinMapRules (by omega)
      case boxes => exact other.fresh _
      case apart1 =>
        intro s mem q one
        have among : s ∈ ms' ++ es' ++ zs ++ ws := by
          rcases List.mem_append.mp mem with mem | mem
          · exact List.mem_append_left _ (List.mem_append_left _ mem)
          · exact List.mem_append_right _ mem
        rcases List.mem_append.mp one with one | one
        · exact away_zs s mem q one
        · exact away_ks s among q one
    | true =>
      have zero : q' 10 = 0#64 := iff.mpr rfl
      go_run
      rw [level]
      have lasting : ∀ s ∈ ws, Lasting G heap' s := fun s h =>
        (fr_ws s h).lasting mid_world (fun _ mem => nomatch mem)
      have all0 := (now.with_pool pool').with_pool other
      have first_live := now.live
      have inner : Covered ([(r 2 + 18446744073709551584#64, 32), (r 2 + 8#64, 24),
          (r 10 + 88#64, 8)] ++ (ms' ++ es' ++ (boxCells bs ++ vs) ++ zs))
          ([(r 2 + 18446744073709551584#64, 32), (r 2 + 8#64, 24), (r 10 + 88#64, 8)] ++
            (ms' ++ es' ++ zs ++ ws) ++ (boxCells bs ++ vs)) := fun s mem => by
        refine ⟨s, ?_, .refl⟩
        rcases List.mem_append.mp mem with mem | mem
        · exact List.mem_append_left _ (List.mem_append_left _ mem)
        rcases List.mem_append.mp mem with mem | mem
        swap
        · exact List.mem_append_left _ (List.mem_append_right _
            (List.mem_append_left _ (List.mem_append_right _ mem)))
        rcases List.mem_append.mp mem with mem | mem
        · exact List.mem_append_left _ (List.mem_append_right _
            (List.mem_append_left _ (List.mem_append_left _ mem)))
        · exact List.mem_append_right _ mem
      have clear : ∀ s ∈ [(r 2 + 18446744073709551584#64, 32), (r 2 + 8#64, 24),
          (r 10 + 88#64, 8)] ++ (ms' ++ es' ++ (boxCells bs ++ vs) ++ zs), Away s ws :=
        fun s mem v' one => by
          rcases List.mem_append.mp mem with mem | mem
          · exact fresh_apart (fr_ws v' one)
              (fun x hit => (mid_held s mem x hit).live) away_nil
          have inMaps : s ∈ ms' ++ es' → Apart s v' := fun h => (ws_away v' one s h).symm
          rcases List.mem_append.mp mem with mem | mem
          swap
          · exact (away_zs v' (List.mem_append_right _ one) s mem).symm
          rcases List.mem_append.mp mem with mem | mem
          · exact inMaps mem
          · exact (away_ks v' (List.mem_append_right _ one) s mem).symm
      have onward := all0.keep (K := ws) lasting inner inner clear
      have both := onward.pool (hs := ms' ++ es' ++ (boxCells bs ++ vs) ++ zs)
        (w := [(r 2 + 18446744073709551584#64, 32), (r 2 + 8#64, 24), (r 10 + 88#64, 8)])
        fun s mem q one => by
          have pooled : s ∈ ms' ++ es' ++ zs ++ ws ∨ s ∈ boxCells bs ++ vs := by
            rcases List.mem_append.mp mem with mem | mem
            swap
            · exact .inl (List.mem_append_left _ (List.mem_append_right _ mem))
            rcases List.mem_append.mp mem with mem | mem
            · exact .inl (List.mem_append_left _ (List.mem_append_left _ mem))
            · exact .inr mem
          rcases pooled with h | h
          · exact pool'.away s h q one
          · exact other.away s h q one
      have ext : Extends S (S.keep heap' ws) := extends_keep still
      refine leads_callAddOuts (v := r 10) (b := r 11) (height := height) (tx := tx)
        (ms := ms') (es := es') (vs := vs) (bs := bs) (txs := txs) (zs := zs) (f := f')
        (t := t') (n := n + tx.body.inputs.val.length) (i := i) (m' := heap')
        (sp := r 2 + 18446744073709551584#64) (S := S.keep heap' ws) rt tokens blocks msg lib
        (OpcodeRecords.more table ext) deeper (ext.constant type) (ext.constant byte)
        ?gl ?types ?merkle ?code2 ?cache2 onward.drop_pool both.split.1 both.split.2 ?apartK2
        ?far2 table' ids' one two small few short low ?stores2 ?link2 ?top2 ?thread2 ?at102 ?at112
        ?at122 ?deep2 ?sub2 ?use2 ?inner2 ?cheap2 ?args2 total ?sep2 ?next2
      case gl =>
        exact ⟨ext.constant gl.ruleError, ext.constant gl.limits, gl.limitsShown,
          ext.constant gl.scripts, gl.scriptsShown, ext.text gl.zeroHash⟩
      case types =>
        exact ⟨ext.constant types.bigInt, ext.constant types.word, ext.constant types.limb,
          ext.constant types.ruleError, ext.constant types.hash, ext.constant types.time,
          ext.constant types.int64, ext.constant types.blockNode⟩
      case merkle =>
        exact ⟨ext.constant types'.branches, ext.constant types'.byte, ext.constant types'.bool,
          ext.constant types'.txPointer, ext.constant types'.txBox⟩
      case code2 => exact ⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩
      case cache2 => exact cacheMid
      case apartK2 =>
        intro s mem q one
        rcases List.mem_append.mp mem with mem | mem
        · exact away_zs s (List.mem_append_left _ mem) q one
        · exact (zsApart q one s mem).symm
      case far2 =>
        intro s mem
        refine away_ks s ?_
        exact List.mem_append_left _ (List.mem_append_left _ mem)
      case cheap2 => rw [cacheTxCost, Nat.add_sub_cancel_left]
      case args2 => simpa only [BitVec.add_assoc, addLiterals] using spill
      case sep2 => simpa only [BitVec.add_assoc, addLiterals] using sep
      case next2 =>
        intro q₁ heap₁ t₁ th₁ was₁
        revert q₁ heap₁ t₁ th₁ was₁
        go_next q'' heap'' ⟨renew2, -, same2, zero, -, ms'', es'', f'', vs', ws', coins2, ids2,
          fr_ms2, fr_es2, fr_ws2, away2, fr_boxes, ws2_away⟩
        have still2 := now.world.still
        have ⟨_, away_zs2, _⟩ := renew2 (ms'' ++ es'' ++ ws' ++ (boxCells bs ++ vs'))
          fun s mem => by
            rcases List.mem_append.mp mem with mem | mem
            · rcases List.mem_append.mp mem with mem | mem
              · rcases List.mem_append.mp mem with mem | mem
                · exact (fr_ms2 s mem).more (by simp)
                · exact (fr_es2 s mem).more (by simp)
              · exact (fr_ws2 s mem).more (by simp)
            · exact (fr_boxes s mem).more (by simp)
        go_run
        refine Leads.mono (now.back (pc := btcdRV64CacheConnectBase)
          (out := fun q heap => q 10 = 0#64 ∧ heap = heap'')
          (fun _ _ => rfl) (by with_reducible assumption) rfl (by simp only [↓readPut])
          (by simp only [↓readPut, readKnown]) ?_) fun state back => ?_
        · intro _
          exact ⟨by simp only [↓readPut], rfl⟩
        refine all0.onward inner back fun _ => ?_
        obtain ⟨zero', at_heap⟩ := back.out
        have alive := back.live
        rw [at_heap] at alive ⊢
        refine ⟨t', taken, true, ms'', es'', f'', vs', ws ++ ws', run, by simp [zero'], ?held2,
          ?spent2, ?ids2,
          fun s h => fresh_after (fr_ms2 s h) (fun o h => fresh_before (fr_ms o h) mid_live)
            first_live,
          fun s h => fresh_after (fr_es2 s h) (fun o h => fresh_before (fr_es o h) mid_live)
            first_live,
          ?copies, ?zsFresh, fun s h => fresh_before (fr_boxes s h) first_live, ?apart2, ?zsBoxes,
          ?apartMaps⟩
        case held2 =>
          rw [keep_keep] at coins2
          exact coins2
        case spent2 =>
          rw [← keep_keep]
          exact (extends_keep still2).spentAt (spent'.same same2)
        case ids2 =>
          rw [← keep_keep]
          exact ids2
        case copies =>
          intro s mem
          rcases List.mem_append.mp mem with mem | mem
          · exact fun x hit => ⟨(fr_ws s mem x hit).1, (fr_ws s mem x hit).2.1,
              alive x (fr_ws s mem x hit).2.2.1,
              fun use => (fr_ws s mem x hit).2.2.2 (mid_live x use)⟩
          · exact fresh_before (fr_ws2 s mem) first_live
        case zsFresh =>
          exact fun s mem x hit => ⟨(fr_zs s mem x hit).1, (fr_zs s mem x hit).2.1,
            alive x (fr_zs s mem x hit).2.2.1,
            fun use => (fr_zs s mem x hit).2.2.2 (mid_live x use)⟩
        case zsBoxes =>
          exact fun s mem q one => fresh_apart (fr_boxes q one)
            (fun x hit => (fr_zs s mem x hit).2.2.1) (zsApart s mem)
        case apart2 =>
          intro s mem q one
          have old (h : s ∈ ws) : Apart s q := by
            rcases List.mem_append.mp one with one | one
            · exact away_zs s (List.mem_append_right _ h) q one
            · exact fresh_apart (fr_boxes q one) (fun x hit => (fr_ws s h x hit).2.2.1)
                (away_ks s (List.mem_append_right _ h))
          have made (h : s ∈ ms'' ++ es'' ++ ws') : Apart s q := by
            rcases List.mem_append.mp one with one | one
            · exact away_zs2 s (List.mem_append_left _ h) q one
            · exact away2 s h q one
          rcases List.mem_append.mp mem with mem | mem
          · exact made (List.mem_append_left _ mem)
          rcases List.mem_append.mp mem with mem | mem
          · exact old mem
          · exact made (List.mem_append_right _ mem)
        case apartMaps =>
          intro s mem
          rcases List.mem_append.mp mem with mem | mem
          swap
          · exact ws2_away s mem
          intro q one
          have live : ∀ x, Hits s x → G.heap.live heap' x := fun x hit =>
            (fr_ws s mem x hit).2.2.1
          rcases List.mem_append.mp one with one | one
          · exact fresh_apart (fr_ms2 q one) live
              fun o h => ws_away s mem o (List.mem_append_left _ h)
          · exact fresh_apart (fr_es2 q one) live
              fun o h => ws_away s mem o (List.mem_append_right _ h)
      all_goals go_side
  all_goals go_side

end BtcLean.Impl.ISA.RV64.Chain
