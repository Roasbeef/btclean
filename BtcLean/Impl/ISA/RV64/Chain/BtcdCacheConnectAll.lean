import BtcLean.Impl.ISA.BlockRules.ConnectRun
import BtcLean.Impl.ISA.RV64.Chain.BtcdBlockTransactions
import BtcLean.Impl.ISA.RV64.Chain.BtcdCacheConnectTx
import BtcLean.Impl.ISA.RV64.Chain.BtcdConnectEach

/-!
  # Connecting a block to btcd's coin cache on RV64

  `(*utxoCache).connectTransactions` calls `connectTransaction` for each transaction of the
  block. It stops at the first error.

  Checked claims:
  * `leads_cacheConnectEach`: the loop connects the transactions one by one.
  * `leads_cacheConnectAll`: what `(*utxoCache).connectTransactions` does to the cache, the
    spent coins and the ids of the transactions.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S S₀ : Given} {W : CoinMapView} {r u : Nat → Word} {m m' : Memory}
  {f : List (BitVec 8) → Option Word} {t : CoinTable} {n D E depth k room height : Nat}
  {sp v b h d : Word} {ms es zs vs w l new : List (Word × Nat)} {bs : List Word}
  {txs rest : List Tx} {tx : Tx} {i : Nat} {base : OutPoint → Option Coin} {cost : Nat → Nat}
  {A : Activation} {post : State → Prop} {coins : List Coin}

/-- The table has at most this many keys behind the transactions, if it had at most `n`. -/
def cacheTxsSize : List Tx → Nat → Nat
  | [], n => n
  | tx :: txs, n => cacheTxsSize txs (n + tx.body.inputs.val.length + tx.body.outputs.val.length)

/-- Connecting the transactions to a cache with at most `n` entries takes at most this much. -/
def cacheTxsCost (G : Program) (W : CoinMapView) (cost : Nat → Nat) : List Tx → Nat → Nat
  | [], _ => 0
  | tx :: txs, n => cacheTxCost G W cost tx n +
      cacheTxsCost G W cost txs (n + tx.body.inputs.val.length + tx.body.outputs.val.length)

theorem le_cacheTxsSize (l : List Tx) (n : Nat) : n ≤ cacheTxsSize l n := by
  induction l generalizing n with
  | nil => exact le_rfl
  | cons tx txs ih => exact le_trans (by omega) (ih _)

/-- What connecting the transactions `rest` leaves behind. The cache is at `v`, and `h` is the
header of the spent coins. btcd had the table `t` with the spent coins `coins`. The table has at
most `N` keys behind the call. -/
def CacheConnectedAll (G : Program) (S : Given) (W : CoinMapView) (base : OutPoint → Option Coin)
    (start : Memory) (v h : Word) (height : Nat) (t : CoinTable) (N room : Nat) (rest : List Tx)
    (bs : List Word) (txs : List Tx) (ms es zs vs : List (Word × Nat)) (coins : List Coin)
    (q : Nat → Word) (heap : Memory) : Prop :=
  ∃ t' taken all ms' es' f' vs' ws, CoinTable.ConnectRun base height t rest t' taken all ∧
    (q 10 = 0#64 ↔ all = true) ∧
    CoinsAt G (S.keep heap ws) W heap (v + 24#64) ms' es' f' t' N ∧
    SpentAt G (S.keep heap ws) heap h zs (coins ++ taken) room ∧
    IdsAt G (S.keep heap ws) heap bs vs' txs ∧
    (∀ s ∈ ms', Fresh G start heap ms s) ∧ (∀ s ∈ es', Fresh G start heap es s) ∧
    (∀ s ∈ ws, Fresh G start heap [] s) ∧ (∀ s ∈ zs, Fresh G start heap zs s) ∧
    (∀ s ∈ boxCells bs ++ vs', Fresh G start heap (boxCells bs ++ vs) s) ∧
    (∀ s ∈ ms' ++ es' ++ ws, Away s (zs ++ (boxCells bs ++ vs'))) ∧
    (∀ s ∈ zs, Away s (boxCells bs ++ vs')) ∧ ∀ s ∈ ws, Away s (ms' ++ es')

/-- A call of `connectTransaction`. The new ranges replace the old ones. -/
private theorem leads_callConnectTx (rt : Runtime G) (errors : ErrorLibrary G)
    (tokens : TokenLibrary G) (blocks : BlockLibrary G) (msg : MessageLibrary G)
    (lib : MapSliceLibrary G W D) (fetch : FetchLibrary G W E base cost)
    (table : OpcodeRecords G S) (deeper : G.deep + 368 ≤ D)
    (outType : Constant S btcdRV64OutPointTypeBase btcdRV64OutPointType)
    (spentType : Constant S btcdRV64SpentOutTypeBase btcdRV64SpentOutType)
    (type : Constant S btcdRV64CoinEntryTypeBase btcdRV64CoinEntryType)
    (byte : Constant S btcdRV64ByteTypeBase btcdRV64ByteType) (gl : Globals G S)
    (types : BtcdTypes S) (types' : MerkleTypes S) (code : CoinCode G.p m')
    (cache : Linked G.p BtcdCacheRV64.image m')
    (now : Now G S A sp depth w l new k m)
    (pool : Pool G S A sp l (ms ++ es ++ zs ++ (boxCells bs ++ vs)) m)
    (far : ∀ s ∈ ms ++ es, Away s (zs ++ (boxCells bs ++ vs)))
    (far' : ∀ s ∈ zs, Away s (boxCells bs ++ vs))
    (coins' : CoinsAt G S W m' (v + 24#64) ms es f t n) (ids : IdsAt G S m' bs vs txs)
    (one : bs[i]? = some b) (two : txs[i]? = some tx) (small : Bounded tx)
    (low : height < 2 ^ 31)
    (spent : SpentAt G S m' h zs coins (room + (spentBy tx).length))
    (stores : Changes w m m') (link : (r 1).toNat % 2 = 0) (top : r 2 = sp)
    (thread : r 27 = G.thread) (at10 : r 10 = v) (at11 : r 11 = b)
    (at12 : r 12 = BitVec.ofNat 64 height) (at13 : r 13 = h) (deep : max D E + 312 ≤ depth)
    (sub : Covered [(sp + 8#64, 24), (v + 88#64, 8)] w)
    (use : Covered [(sp + 8#64, 24), (v + 88#64, 8)] l) (inner : Covered w l)
    (cheap : cacheTxCost G W cost tx n ≤ k)
    (args : Owned G.p.readable G.p.writable 8 (sp + 8#64, 24))
    (total : Owned G.p.readable G.p.writable 8 (v + 88#64, 8))
    (db : Shown G.p.readable 8 (v, 8)) (sep : Apart (sp + 8#64, 24) (v + 88#64, 8))
    (next : ∀ q heap, q 2 = sp → q 27 = G.thread → Now G S A sp depth w l new k m' →
      Now G S A sp depth w l new (k - cacheTxCost G W cost tx n) heap → Still S.I S.start heap →
      Spares l [(sp + 8#64, 24), (v + 88#64, 8)] m' heap →
      (∀ hs', (∀ s ∈ hs', Fresh G m' heap (ms ++ es ++ zs ++ (boxCells bs ++ vs)) s) →
          Pool G S A sp l hs' heap ∧
            ∀ s ∈ hs', Fresh G A.mem heap (ms ++ es ++ zs ++ (boxCells bs ++ vs)) s) ∧
        CacheConnected G S W base m' v h height t
          (n + tx.body.inputs.val.length + tx.body.outputs.val.length) room tx bs txs ms es zs vs
          coins q heap →
      Frozen G.p m' heap → Leads G.p G.lib ⟨r 1, q, heap⟩ post) :
    Leads G.p G.lib ⟨btcdRV64CacheConnectBase, r, m'⟩ post := by
  subst top at10 at11 at13
  have ready := now.ready_pool pool stores link rfl thread sub use (qs := [])
    (fun _ mem => nomatch mem) deep cheap
    ⟨fun _ mem => (List.mem_singleton.mp mem) ▸ sep, fun _ mem => (nomatch mem), trivial⟩
  have none_ : Pool G S A (r 2) l [] m :=
    ⟨fun _ mem => (nomatch mem), fun _ mem => (nomatch mem), fun _ mem => (nomatch mem),
      fun _ mem => (nomatch mem)⟩
  refine leads_renew (rs := [(r 2 + 8#64, 24), (r 10 + 88#64, 8)]) now pool none_
    (fun _ _ => fun _ mem => nomatch mem)
    (leads_cacheConnectTx (height := height) rt errors tokens blocks msg lib fetch table deeper
      outType spentType type byte gl types types' code cache ready pool.able far far' args total db
      coins' ids one two small.1 small.2.1 small.2.2.1 small.2.2.2 at12 low spent)
    stores rfl thread sub use inner cheap
    fun q heap top thread was after still spares out frozen => ?_
  obtain ⟨renew, -, -, out⟩ := out
  exact next q heap top thread was after still spares
    ⟨fun hs' fresh => have ⟨pool, _, new⟩ := renew hs' fresh; ⟨pool, new⟩, out⟩ frozen

/-- What the loop of `connectTransactions` keeps on its stack. -/
structure CacheConnectSlots (u : Nat → Word) (len : Nat) (m : Memory) : Prop where
  /-- The return address. -/
  back : readLE m (u 2 + 18446744073709551552#64) 8 = u 1
  /-- The number of transactions. -/
  count : readLE m (u 2 + 18446744073709551600#64) 8 = BitVec.ofNat 64 len
  /-- The cache. -/
  cache : readLE m (u 2 + 8#64) 8 = u 10
  /-- The block. -/
  block : readLE m (u 2 + 16#64) 8 = u 11
  /-- The header of the spent coins. -/
  header : readLE m (u 2 + 24#64) 8 = u 12

/-- The ranges that `connectTransactions` writes and relies on, apart from the coins, the spent
coins and the ids. The caller has the stack pointer `x`, and the cache is at `v`. -/
abbrev cacheConnectHolds (x v : Word) : List (Word × Nat) :=
  [(x + 18446744073709551552#64, 64), (x + 8#64, 24), (v + 88#64, 8)]

set_option maxRecDepth 65536 in
/-- The loop connects the transactions from the number `i` on. -/
theorem leads_cacheConnectEach (rt : Runtime G) (errors : ErrorLibrary G)
    (tokens : TokenLibrary G) (blocks : BlockLibrary G) (msg : MessageLibrary G)
    (lib : MapSliceLibrary G W D) (fetch : FetchLibrary G W E base cost)
    (table : OpcodeRecords G S₀) (deeper : G.deep + 368 ≤ D)
    (outType : Constant S₀ btcdRV64OutPointTypeBase btcdRV64OutPointType)
    (spentType : Constant S₀ btcdRV64SpentOutTypeBase btcdRV64SpentOutType)
    (type : Constant S₀ btcdRV64CoinEntryTypeBase btcdRV64CoinEntryType)
    (byte : Constant S₀ btcdRV64ByteTypeBase btcdRV64ByteType) (gl : Globals G S₀)
    (types : BtcdTypes S₀) (types' : MerkleTypes S₀) (rows : Pointers G S₀ (BoxAt G S₀) d txs)
    (at_bs : ∀ i < txs.length, bs[i]? = some (S₀.data (d + BitVec.ofNat 64 (8 * i))))
    (small : ∀ tx ∈ txs, Bounded tx) (few : txs.length < 2 ^ 31) (low : height < 2 ^ 31)
    (db : Shown G.p.readable 8 (u 10, 8)) (block : Shown G.p.readable 8 (u 11, 104))
    (link : (u 1).toNat % 2 = 0) (thread : u 27 = G.thread)
    (frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551552#64, 64))
    (args : Owned G.p.readable G.p.writable 8 (u 2 + 8#64, 24))
    (total : Owned G.p.readable G.p.writable 8 (u 10 + 88#64, 8))
    (away : Away (u 2 + 18446744073709551552#64, 64) [(u 2 + 8#64, 24), (u 10 + 88#64, 8)])
    (apart : Away (u 2 + 8#64, 24) [(u 10 + 88#64, 8)]) (j : Nat) :
    ∀ (i : Nat) (S : Given) (_ : Extends S₀ S) (q : Nat → Word) (heap : Memory)
      (ms es vs : List (Word × Nat)) (f : List (BitVec 8) → Option Word) (t : CoinTable) (n : Nat)
      (coins : List Coin),
      i + j = txs.length → CoinCode G.p heap → Linked G.p BtcdCacheRV64.image heap →
      Now G S ⟨u 2, cacheConnectHolds (u 2) (u 10) ++ (ms ++ es ++ zs ++ (boxCells bs ++ vs)),
          cacheTxsCost G W cost (txs.drop i) n, heap⟩
        (u 2 + 18446744073709551552#64) (max D E + 312)
        (cacheConnectHolds (u 2) (u 10) ++ (ms ++ es ++ zs ++ (boxCells bs ++ vs)))
        (cacheConnectHolds (u 2) (u 10) ++ (ms ++ es ++ zs ++ (boxCells bs ++ vs))) []
        (cacheTxsCost G W cost (txs.drop i) n) heap →
      (∀ s ∈ ms ++ es ++ zs ++ (boxCells bs ++ vs), Away s (cacheConnectHolds (u 2) (u 10))) →
      (∀ s ∈ ms ++ es, Away s (zs ++ (boxCells bs ++ vs))) →
      (∀ s ∈ zs, Away s (boxCells bs ++ vs)) →
      CoinsAt G S W heap (u 10 + 24#64) ms es f t n → IdsAt G S heap bs vs txs →
      SpentAt G S heap (u 12) zs coins (room + ((txs.drop i).flatMap spentBy).length) →
      Held G (u 2) heap (u 11 + 64#64, 4) →
      readLE heap (u 11 + 64#64) 4 = BitVec.ofNat 64 height →
      (∀ s ∈ cacheConnectHolds (u 2) (u 10) ++ (ms ++ es ++ zs ++ (boxCells bs ++ vs)),
        Apart s (u 11 + 64#64, 4)) →
      CacheConnectSlots u txs.length heap →
      q 2 = u 2 + 18446744073709551552#64 → q 27 = G.thread → q 5 = BitVec.ofNat 64 i →
      q 10 = d + BitVec.ofNat 64 (8 * i) → q 11 = BitVec.ofNat 64 txs.length →
      Leads G.p G.lib ⟨0x2f0a9e#64, q, heap⟩
        (Returned G ⟨btcdRV64CacheConnectAllBase, u, heap⟩
          (cacheConnectHolds (u 2) (u 10) ++ (ms ++ es ++ zs ++ (boxCells bs ++ vs)))
          (cacheTxsCost G W cost (txs.drop i) n)
          (CacheConnectedAll G S W base heap (u 10) (u 12) height t
            (cacheTxsSize (txs.drop i) n) room (txs.drop i) bs txs ms es zs vs coins)) := by
  induction j with
  | zero =>
    intro i S ext q heap ms es vs f t n coins eq code cache now far maps spentApart table' ids
      spent _ _ _ ⟨back, count, saved, savedBlock, header⟩ top thread' at5 at10 at11
    obtain rfl : i = txs.length := by omega
    delta cacheConnectHolds at *
    obtain ⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩ := code
    go_run
    rw [ite_eq_left (le_refl _)]
    go_run
    refine now.back (fun _ _ => rfl) (by with_reducible assumption) rfl
      (by simp only [↓readPut]) (by simp only [↓readPut, readKnown]) ?_
    intro made
    have held (s : Word × Nat) (mem : s ∈ ms ++ es ++ zs ++ (boxCells bs ++ vs)) :
        Fresh G heap heap (ms ++ es ++ zs ++ (boxCells bs ++ vs)) s := fun x hit => by
      have among : s ∈ [(u 2 + 18446744073709551552#64, 64), (u 2 + 8#64, 24),
          (u 10 + 88#64, 8)] ++ (ms ++ es ++ zs ++ (boxCells bs ++ vs)) :=
        List.mem_append_right _ mem
      exact ⟨(now.able s among x hit).1, (now.able s among x hit).2.1,
        (now.held s among x hit).live, fun _ => ⟨s, mem, hit⟩⟩
    have part (l : List (Word × Nat))
        (sub : ∀ s ∈ l, s ∈ ms ++ es ++ zs ++ (boxCells bs ++ vs)) (s : Word × Nat)
        (mem : s ∈ l) : Fresh G heap heap l s := fun x hit =>
      have h := held s (sub s mem) x hit
      ⟨h.1, h.2.1, h.2.2.1, fun _ => ⟨s, mem, hit⟩⟩
    rw [List.drop_length]
    refine ⟨t, [], true, ms, es, f, vs, [], .done t, by simp only [↓readPut], ?held, ?spent,
      (extends_keep now.world.still).ids ids,
      part ms (fun s h => by simp [h]), part es (fun s h => by simp [h]),
      fun _ mem => (nomatch mem), part zs (fun s h => by simp [h]),
      part (boxCells bs ++ vs) (fun s h => List.mem_append_right _ h), ?apart1, spentApart,
      fun _ mem => nomatch mem⟩
    case held => exact (extends_keep now.world.still).coins table'
    case spent =>
      rw [List.append_nil]
      exact (extends_keep now.world.still).spentAt (spent.fewer (by omega))
    case apart1 =>
      intro s mem
      rw [List.append_nil] at mem
      exact maps s mem
  | succ j ih =>
    intro i S ext q heap ms es vs f t n coins eq code cache now far maps spentApart table' ids
      spent word value clear₀ ⟨back, count, saved, savedBlock, header⟩ top thread' at5 at10 at11
    delta cacheConnectHolds at *
    have code' := code
    obtain ⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, coinsCode⟩ := code
    have lt : i < txs.length := by omega
    have still := now.world.still
    have skirts := now.skirts
    have rows' := ext.pointers (fun _ _ h => ext.box h) rows
    obtain ⟨shown, own, box⟩ := rows'.at_ lt
    have at_b : bs[i]? = some (S.data (d + BitVec.ofNat 64 (8 * i))) := by
      obtain ⟨-, own₀, -⟩ := rows.at_ lt
      rw [ext.data own₀]
      exact at_bs i lt
    have step : txs.drop i = txs[i] :: txs.drop (i + 1) := List.drop_eq_getElem_cons lt
    go_run
    rw [ite_eq_right (by rw [toInt_small (by omega), toInt_small (by omega)]; omega)]
    generalize at_a : d + BitVec.ofNat 64 (8 * i) = a at *
    go_run
    have stores : Changes [(u 2 + 18446744073709551552#64, 64)] heap
        (Btcd.RiscV.storeLE 8 (Btcd.RiscV.storeLE 8 heap (u 2 + 18446744073709551592#64)
          (BitVec.ofNat 64 i)) (u 2 + 18446744073709551608#64) a) := by region
    have pool := now.pool far
    have kept := pool.same (by region) stores
    generalize at_mid : Btcd.RiscV.storeLE 8 (Btcd.RiscV.storeLE 8 heap
      (u 2 + 18446744073709551592#64) (BitVec.ofNat 64 i))
      (u 2 + 18446744073709551608#64) a = mid at *
    have sameMid : Still S.I S.start mid := (now.stores (stores.mono (by simp))).world.still
    have index : readLE mid (u 2 + 18446744073709551592#64) 8 = BitVec.ofNat 64 i := by
      rw [← at_mid]; simp only [readMemory]
    have pointer : readLE mid (u 2 + 18446744073709551608#64) 8 = a := by
      rw [← at_mid]; simp only [readMemory]
    have level' : BitVec.signExtend 64 (BitVec.setWidth 32 (readLE mid (u 11 + 64#64) 4)) =
        BitVec.ofNat 64 height := by
      have : readLE mid (u 11 + 64#64) 4 = readLE heap (u 11 + 64#64) 4 :=
        read_agree fun x hit => stores x (outside_iff.mpr fun q one other => by
          obtain rfl := List.mem_singleton.mp one
          exact clear₀ _ (List.mem_append_left _ List.mem_cons_self) x other hit)
      rw [this, value]
      exact signed_height low
    have loaded : readLE mid a 8 = S.data a := read_still sameMid own (by region)
    have keep₀ (s r' : Word × Nat)
        (mem : r' ∈ [(u 2 + 18446744073709551552#64, 64), (u 2 + 8#64, 24),
          (u 10 + 88#64, 8)]) (part : Part s r')
        (one : Apart s (u 2 + 18446744073709551592#64, 8))
        (two : Apart s (u 2 + 18446744073709551608#64, 8)) : Same s heap mid := fun x hit => by
      rw [← at_mid]
      exact (show Changes [(u 2 + 18446744073709551592#64, 8),
        (u 2 + 18446744073709551608#64, 8)] heap _ by region) x
        (outside_iff.mpr fun q among other => by
          rcases List.mem_cons.mp among with rfl | among
          · exact one x hit other
          · obtain rfl := List.mem_singleton.mp among
            exact two x hit other)
    have apartFrame : Apart (u 2 + 18446744073709551552#64, 64) (u 10 + 88#64, 8) :=
      away _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have spill : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551560#64, 24) := by
      region
    have sep : Apart (u 2 + 18446744073709551560#64, 24) (u 10 + 88#64, 8) :=
      apart_parts apartFrame (by region) .refl
    have split : ((txs.drop i).flatMap spentBy).length =
        ((txs.drop (i + 1)).flatMap spentBy).length + (spentBy txs[i]).length := by
      rw [step, List.flatMap_cons, List.length_append, Nat.add_comm]
    have budget : cacheTxsCost G W cost (txs.drop i) n = cacheTxCost G W cost txs[i] n +
        cacheTxsCost G W cost (txs.drop (i + 1)) (n + txs[i].body.inputs.val.length +
          txs[i].body.outputs.val.length) := by
      rw [step]; rfl
    have now₀ := now.drop_pool
    refine leads_callConnectTx (v := u 10) (b := S.data a) (h := u 12) (n := n) (f := f)
      (t := t) (coins := coins) (room := room + ((txs.drop (i + 1)).flatMap spentBy).length)
      (ms := ms) (es := es) (zs := zs) (vs := vs) (bs := bs) (txs := txs) (tx := txs[i])
      (height := height) (m' := mid) (i := i) rt errors tokens blocks msg lib fetch
      (OpcodeRecords.more table ext) deeper (ext.constant outType) (ext.constant spentType)
      (ext.constant type) (ext.constant byte) ?gl ?types ?merkle
      ⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, coinsCode⟩ cache now₀ pool
      maps spentApart ?table ?ids at_b (List.getElem?_eq_getElem lt)
      (small _ (List.getElem_mem lt)) low ?spent ?stores ?link ?top ?thread ?at10 ?at11 ?at12
      ?at13 le_rfl ?sub ?use ?inner ?cheap ?args total db ?sep ?next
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
    case table =>
      exact table'.same lib.toCoinMapRules
        (fun s mem => kept s (by simp [mem])) fun s mem => kept s (by simp [mem])
    case ids => exact ids.same fun s mem => kept s (List.mem_append_right _ mem)
    case spent =>
      rw [split, ← Nat.add_assoc] at spent
      exact spent.same fun s mem => kept s (by simp [mem])
    case cheap => rw [budget]; exact Nat.le_add_right _ _
    case args => simpa only [BitVec.add_assoc, addLiterals] using spill
    case sep => simpa only [BitVec.add_assoc, addLiterals] using sep
    case next =>
      intro q₀ heap₀ t₀ th₀ was₀
      have mid_live := was₀.live
      have mid_world := was₀.world
      have mid_held := was₀.held
      revert q₀ heap₀ t₀ th₀ was₀
      go_next q' heap' ⟨renew, out⟩
      obtain ⟨t₁, taken, all, ms', es', f', vs', ws, run, iff, table₁, spent₁, ids₁, fr_ms, fr_es,
        fr_ws, fr_zs, fr_boxes, away₁, zsBoxes, ws_away⟩ := out
      have ⟨pool', _⟩ := renew (ms' ++ es' ++ zs ++ (boxCells bs ++ vs') ++ ws) fun s mem => by
        have inner (l : List (Word × Nat)) (h : l ⊆ ms ++ es ++ zs) :
            l ⊆ ms ++ es ++ zs ++ (boxCells bs ++ vs) :=
          List.subset_append_of_subset_left _ h
        rcases List.mem_append.mp mem with mem | mem
        swap
        · exact (fr_ws s mem).more (List.nil_subset _)
        rcases List.mem_append.mp mem with mem | mem
        swap
        · exact (fr_boxes s mem).more (List.subset_append_right _ _)
        rcases List.mem_append.mp mem with mem | mem
        swap
        · exact (fr_zs s mem).more (inner _ (List.subset_append_right _ _))
        rcases List.mem_append.mp mem with mem | mem
        · exact (fr_ms s mem).more (inner _
            (List.subset_append_of_subset_left _ (List.subset_append_left _ _)))
        · exact (fr_es s mem).more (inner _
            (List.subset_append_of_subset_left _ (List.subset_append_right _ _)))
      have keep (s r' : Word × Nat)
          (mem : r' ∈ [(u 2 + 18446744073709551552#64, 64), (u 2 + 8#64, 24),
            (u 10 + 88#64, 8)]) (part : Part s r')
          (one : Apart s (u 2 + 18446744073709551560#64, 24))
          (two : Apart r' (u 10 + 88#64, 8)) : Same s mid heap' := fun x hit =>
        spares r' mem x (part x hit) (outside_iff.mpr fun q among other => by
          rcases List.mem_cons.mp among with rfl | among
          · exact one x hit (by simpa only [BitVec.add_assoc, addLiterals] using other)
          · obtain rfl := List.mem_singleton.mp among
            exact two x (part x hit) other)
      have apartArgs : Apart (u 2 + 8#64, 24) (u 10 + 88#64, 8) := apart _ List.mem_cons_self
      have midBack : readLE mid (u 2 + 18446744073709551552#64) 8 = u 1 :=
        ((keep₀ (u 2 + 18446744073709551552#64, 8) _ List.mem_cons_self (by region) (by region)
          (by region)).read (by region)).trans back
      have back' : readLE heap' (u 2 + 18446744073709551552#64) 8 = u 1 :=
        ((keep (u 2 + 18446744073709551552#64, 8) _ List.mem_cons_self (by region) (by region)
          apartFrame).read (by region)).trans midBack
      have count' : readLE heap' (u 2 + 18446744073709551600#64) 8 =
          BitVec.ofNat 64 txs.length :=
        ((keep (u 2 + 18446744073709551600#64, 8) _ List.mem_cons_self (by region) (by region)
          apartFrame).read (by region)).trans
          (((keep₀ (u 2 + 18446744073709551600#64, 8) _ List.mem_cons_self (by region)
            (by region) (by region)).read (by region)).trans count)
      have args' (x : Word) (part : Part (x, 8) (u 2 + 8#64, 24))
          (one : Apart (x, 8) (u 2 + 18446744073709551560#64, 24))
          (two : Apart (x, 8) (u 2 + 18446744073709551592#64, 8))
          (three : Apart (x, 8) (u 2 + 18446744073709551608#64, 8)) :
          readLE heap' x 8 = readLE heap x 8 :=
        ((keep (x, 8) (u 2 + 8#64, 24) (by simp) part one apartArgs).read (by region)).trans
          ((keep₀ (x, 8) (u 2 + 8#64, 24) (by simp) part two three).read (by region))
      have cacheSlot : readLE heap' (u 2 + 8#64) 8 = u 10 :=
        (args' _ (by region) (by region) (by region) (by region)).trans saved
      have blockSlot : readLE heap' (u 2 + 16#64) 8 = u 11 :=
        (args' _ (by region) (by region) (by region) (by region)).trans savedBlock
      have headerSlot : readLE heap' (u 2 + 24#64) 8 = u 12 :=
        (args' _ (by region) (by region) (by region) (by region)).trans header
      have indexSlot : readLE heap' (u 2 + 18446744073709551592#64) 8 = BitVec.ofNat 64 i :=
        ((keep (u 2 + 18446744073709551592#64, 8) _ List.mem_cons_self (by region) (by region)
          apartFrame).read (by region)).trans index
      have pointerSlot : readLE heap' (u 2 + 18446744073709551608#64) 8 = a :=
        ((keep (u 2 + 18446744073709551608#64, 8) _ List.mem_cons_self (by region) (by region)
          apartFrame).read (by region)).trans pointer
      cases all with
      | false =>
        have failed : q' 10 ≠ 0#64 := fun h => Bool.false_ne_true (iff.mp h)
        go_run
        rw [ite_eq_right failed]
        go_run
        refine now.back (fun _ _ => rfl) (by with_reducible assumption) rfl
          (by simp only [↓readPut]) (by simp only [↓readPut, readKnown]) ?_
        intro made
        refine ⟨t₁, taken, false, ms', es', f', vs', ws, ?run,
          by simp only [↓readPut]; simp [failed],
          ?held, spent₁.fewer (by omega), ids₁,
          fun s h => fresh_before (fr_ms s h) mid_live,
          fun s h => fresh_before (fr_es s h) mid_live,
          fun s h => fresh_before (fr_ws s h) mid_live,
          fun s h => fresh_before (fr_zs s h) mid_live,
          fun s h => fresh_before (fr_boxes s h) mid_live, away₁, zsBoxes, ws_away⟩
        case run => rw [step]; exact .missing run
        case held =>
          refine table₁.grow lib.toCoinMapRules ?_
          rw [step]
          exact le_cacheTxsSize _ _
      | true =>
        have zero : q' 10 = 0#64 := iff.mpr rfl
        go_run 0x46
        have midCount : readLE mid (u 2 + 18446744073709551600#64) 8 =
            BitVec.ofNat 64 txs.length :=
          ((keep₀ (u 2 + 18446744073709551600#64, 8) _ List.mem_cons_self (by region)
            (by region) (by region)).read (by region)).trans count
        have moved : a + 8#64 = d + BitVec.ofNat 64 (8 * (i + 1)) := by
          rw [← at_a, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
        have lasting : ∀ s ∈ ws, Lasting G heap' s := fun s h =>
          (fr_ws s h).lasting mid_world (fun _ mem => nomatch mem)
        have first_live := now.live
        have done_live := now.live
        have after := now.less
          (w' := [(u 2 + 18446744073709551552#64, 64), (u 2 + 8#64, 24), (u 10 + 88#64, 8)])
          (l' := [(u 2 + 18446744073709551552#64, 64), (u 2 + 8#64, 24), (u 10 + 88#64, 8)])
          (n' := []) (d := max D E + 312)
          (k' := cacheTxsCost G W cost (txs.drop (i + 1)) (n + txs[i].body.inputs.val.length +
            txs[i].body.outputs.val.length))
          (fun s mem => ⟨s, mem, .refl⟩) (fun s mem => ⟨s, mem, .refl⟩) (fun _ mem => nomatch mem)
          le_rfl (by rw [budget]; omega)
        have all0 := after.with_pool pool'
        have inner : Covered ([(u 2 + 18446744073709551552#64, 64), (u 2 + 8#64, 24),
            (u 10 + 88#64, 8)] ++ (ms' ++ es' ++ zs ++ (boxCells bs ++ vs')))
            ([(u 2 + 18446744073709551552#64, 64), (u 2 + 8#64, 24), (u 10 + 88#64, 8)] ++
              (ms' ++ es' ++ zs ++ (boxCells bs ++ vs') ++ ws)) := fun s mem =>
          ⟨s, (List.mem_append.mp mem).elim (List.mem_append_left _)
            (fun mem => List.mem_append_right _ (List.mem_append_left _ mem)), .refl⟩
        have clear : ∀ s ∈ [(u 2 + 18446744073709551552#64, 64), (u 2 + 8#64, 24),
            (u 10 + 88#64, 8)] ++ (ms' ++ es' ++ zs ++ (boxCells bs ++ vs')), Away s ws :=
          fun s mem v' one => by
            rcases List.mem_append.mp mem with mem | mem
            · exact fresh_apart (fr_ws v' one)
                (fun x hit => (mid_held s mem x hit).live) away_nil
            rcases List.mem_append.mp mem with mem | mem
            swap
            · exact (away₁ v' (List.mem_append_right _ one) s (List.mem_append_right _ mem)).symm
            rcases List.mem_append.mp mem with mem | mem
            · exact (ws_away v' one s mem).symm
            · exact (away₁ v' (List.mem_append_right _ one) s (List.mem_append_left _ mem)).symm
        have onward := all0.keep (K := ws) lasting inner inner clear
        have word' : Held G (u 2) heap' (u 11 + 64#64, 4) := word.grown done_live
        have value' : readLE heap' (u 11 + 64#64) 4 = BitVec.ofNat 64 height :=
          (read_agree fun x hit => now.kept x (word x hit) (outside_iff.mpr fun q one other =>
            clear₀ q one x other hit)).trans value
        have clear' : ∀ s ∈ [(u 2 + 18446744073709551552#64, 64), (u 2 + 8#64, 24),
            (u 10 + 88#64, 8)] ++ (ms' ++ es' ++ zs ++ (boxCells bs ++ vs')),
            Apart s (u 11 + 64#64, 4) := by
          have live x (hit : Hits (u 11 + 64#64, 4) x) : G.heap.live mid x :=
            mid_live x (word x hit).live
          have old (s : Word × Nat)
              (mem : s ∈ ms ++ es ++ zs ++ (boxCells bs ++ vs)) :
              Apart s (u 11 + 64#64, 4) := clear₀ s (List.mem_append_right _ mem)
          have made (s : Word × Nat) (l : List (Word × Nat)) (new : Fresh G mid heap' l s)
              (sub : l ⊆ ms ++ es ++ zs ++ (boxCells bs ++ vs)) :
              Apart s (u 11 + 64#64, 4) :=
            (fresh_apart new live fun o h x one two => old o (sub h) x two one).symm
          have inner (l : List (Word × Nat)) (h : l ⊆ ms ++ es ++ zs) :
              l ⊆ ms ++ es ++ zs ++ (boxCells bs ++ vs) :=
            List.subset_append_of_subset_left _ h
          intro s mem
          rcases List.mem_append.mp mem with mem | mem
          · exact clear₀ s (List.mem_append_left _ mem)
          rcases List.mem_append.mp mem with mem | mem
          swap
          · exact made s _ (fr_boxes s mem) (List.subset_append_right _ _)
          rcases List.mem_append.mp mem with mem | mem
          swap
          · exact made s _ (fr_zs s mem) (inner _ (List.subset_append_right _ _))
          rcases List.mem_append.mp mem with mem | mem
          · exact made s _ (fr_ms s mem) (inner _
              (List.subset_append_of_subset_left _ (List.subset_append_left _ _)))
          · exact made s _ (fr_es s mem) (inner _
              (List.subset_append_of_subset_left _ (List.subset_append_right _ _)))
        have ext' : Extends S (S.keep heap' ws) := extends_keep still
        refine Leads.mono (ih (i + 1) (S.keep heap' ws) (ext.trans ext') _ heap' ms' es' vs' f'
          (t₁.putAll ⟨height, decide txs[i].Coinbase⟩ txs[i].body.creates)
          (n + txs[i].body.inputs.val.length + txs[i].body.outputs.val.length) (coins ++ taken)
          (by omega) ⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, coinsCode⟩ cache onward
          (fun s mem => pool'.away s (List.mem_append_left _ mem))
          (fun s mem => away₁ s (List.mem_append_left _ mem)) zsBoxes table₁ ids₁ spent₁
          word' value' clear' ⟨back', count', cacheSlot, blockSlot, headerSlot⟩
          ?r2 ?r27 ?r5 ?r10 ?r11)
          fun state done => ?_
        case r2 => simp only [↓readPut]
        case r27 => simp only [↓readPut]
        case r5 => simp only [↓readPut]; exact (BitVec.ofNat_add i 1).symm
        case r10 => simp only [↓readPut]; exact moved
        case r11 => simp only [↓readPut]; exact midCount
        refine all0.onward inner done fun result => ?_
        obtain ⟨t'', taken', all', ms'', es'', f'', vs'', ws', run', iff', held, spent'', ids'',
          new_ms, new_es, new_ws, new_zs, new_boxes, away'', zsBoxes'', ws_away''⟩ := result
        have alive := done.live
        have live : ∀ s ∈ ws, ∀ x, Hits s x → G.heap.live heap' x := fun s h x hit =>
          (fr_ws s h x hit).2.2.1
        refine ⟨t'', taken ++ taken', all', ms'', es'', f'', vs'', ws ++ ws', ?run, iff', ?held2,
          ?spent2, ?ids2,
          fun s h => fresh_after (new_ms s h) (fun o h => fresh_before (fr_ms o h) mid_live)
            first_live,
          fun s h => fresh_after (new_es s h) (fun o h => fresh_before (fr_es o h) mid_live)
            first_live,
          ?copies,
          fun s h => fresh_after (new_zs s h) (fun o h => fresh_before (fr_zs o h) mid_live)
            first_live,
          fun s h => fresh_after (new_boxes s h)
            (fun o h => fresh_before (fr_boxes o h) mid_live) first_live,
          ?apart2, zsBoxes'', ?apartMaps⟩
        case run =>
          rw [step]
          exact .next run run'
        case held2 =>
          rw [← keep_keep, step]
          exact held
        case spent2 =>
          rw [← keep_keep, ← List.append_assoc]
          exact spent''
        case ids2 =>
          rw [← keep_keep]
          exact ids''
        case copies =>
          intro s mem
          rcases List.mem_append.mp mem with mem | mem
          · exact fun x hit => ⟨(fr_ws s mem x hit).1, (fr_ws s mem x hit).2.1,
              alive x (fr_ws s mem x hit).2.2.1,
              fun use => (fr_ws s mem x hit).2.2.2 (mid_live x use)⟩
          · exact fresh_before (new_ws s mem) first_live
        case apart2 =>
          intro s mem q one
          have old (h : s ∈ ws) : Apart s q := by
            rcases List.mem_append.mp one with one | one
            · exact away₁ s (List.mem_append_right _ h) q (List.mem_append_left _ one)
            · exact fresh_apart (new_boxes q one) (live s h)
                (fun o at_ => away₁ s (List.mem_append_right _ h) o (List.mem_append_right _ at_))
          rcases List.mem_append.mp mem with mem | mem
          · exact away'' s (List.mem_append_left _ mem) q one
          rcases List.mem_append.mp mem with mem | mem
          · exact old mem
          · exact away'' s (List.mem_append_right _ mem) q one
        case apartMaps =>
          intro s mem
          rcases List.mem_append.mp mem with mem | mem
          swap
          · exact ws_away'' s mem
          intro q one
          rcases List.mem_append.mp one with one | one
          · exact fresh_apart (new_ms q one) (live s mem)
              fun o h => ws_away s mem o (List.mem_append_left _ h)
          · exact fresh_apart (new_es q one) (live s mem)
              fun o h => ws_away s mem o (List.mem_append_right _ h)
    all_goals go_side

set_option maxRecDepth 65536 in
/-- The cache is at X10, the btcutil.Block is at X11 and X12 is the header of the spent coins.
The function reads the height of the block from memory, so the caller may have set it. -/
theorem leads_cacheConnectAll {B : BtcLean.Block} (rt : Runtime G) (errors : ErrorLibrary G)
    (tokens : TokenLibrary G) (blocks : BlockLibrary G) (msg : MessageLibrary G)
    (lib : MapSliceLibrary G W D) (fetch : FetchLibrary G W E base cost)
    (table : OpcodeRecords G S) (deeper : G.deep + 368 ≤ D)
    (outType : Constant S btcdRV64OutPointTypeBase btcdRV64OutPointType)
    (spentType : Constant S btcdRV64SpentOutTypeBase btcdRV64SpentOutType)
    (type : Constant S btcdRV64CoinEntryTypeBase btcdRV64CoinEntryType)
    (byte : Constant S btcdRV64ByteTypeBase btcdRV64ByteType) (gl : Globals G S)
    (types : BtcdTypes S) (types' : MerkleTypes S) (code : CoinCode G.p m)
    (cache : Linked G.p BtcdCacheRV64.image m)
    (ready : Ready G S r m [(r 2 + 8#64, 24), (r 10 + 88#64, 8)]
      ((r 11 + 64#64, 4) :: (ms ++ es ++ zs ++ (boxCells bs ++ vs))) (max D E + 376)
      (cacheTxsCost G W cost B.txs.val n))
    (able : ∀ s ∈ ms ++ es ++ zs ++ (boxCells bs ++ vs), Able G S s)
    (far : ∀ s ∈ ms ++ es, Away s (zs ++ (boxCells bs ++ vs)))
    (far' : ∀ s ∈ zs, Away s (boxCells bs ++ vs))
    (args : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 24))
    (total : Owned G.p.readable G.p.writable 8 (r 10 + 88#64, 8))
    (db : Shown G.p.readable 8 (r 10, 8))
    (block : BlockBoxAt G S (r 11) B)
    (word : ∀ s ∈ ms ++ es ++ zs ++ (boxCells bs ++ vs), Apart s (r 11 + 64#64, 4))
    (value : readLE m (r 11 + 64#64) 4 = BitVec.ofNat 64 height) (low : height < 2 ^ 31)
    (coins' : CoinsAt G S W m (r 10 + 24#64) ms es f t n)
    (ids : IdsAt G S m bs vs B.txs.val)
    (at_bs : ∀ i < B.txs.val.length,
      bs[i]? = some (S.data (S.data (r 11 + 72#64) + BitVec.ofNat 64 (8 * i))))
    (small : ∀ tx ∈ B.txs.val, Bounded tx) (few : B.txs.val.length < 2 ^ 31)
    (spent : SpentAt G S m (r 12) zs coins (room + (B.txs.val.flatMap spentBy).length)) :
    Leads G.p G.lib ⟨btcdRV64CacheConnectAllBase, r, m⟩
      (Returned G ⟨btcdRV64CacheConnectAllBase, r, m⟩
        ([(r 2 + 8#64, 24), (r 10 + 88#64, 8)] ++ (ms ++ es ++ zs ++ (boxCells bs ++ vs)))
        (cacheTxsCost G W cost B.txs.val n)
        (CacheConnectedAll G S W base m (r 10) (r 12) height t (cacheTxsSize B.txs.val n) room
          B.txs.val bs B.txs.val ms es zs vs coins)) := by
  have pool := ready.pool (l := [(r 11 + 64#64, 4)]) (hs := ms ++ es ++ zs ++ (boxCells bs ++ vs))
    able (fun s mem q one => by
      obtain rfl := List.mem_singleton.mp one
      exact word s mem) (n := 64) (by omega) rfl
  have heldWord := ready.shown _ (List.mem_cons_self ..)
  have framed := ready.frame (n := 64) (by omega)
  have ready' := ready.known (l := [(r 11 + 64#64, 4)])
    (hs := ms ++ es ++ zs ++ (boxCells bs ++ vs))
  have apart : Away (r 2 + 8#64, 24) [(r 10 + 88#64, 8)] := fun q one =>
    ready'.separate.1 q (List.mem_append_left _ one)
  clear ready able
  have shown := block.shown
  have rows := block.txs
  have runtime := lib.runtime
  obtain ⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩ := code
  go_start 64
  replace now := now.widen (hs := ms ++ es ++ zs ++ (boxCells bs ++ vs))
  simp only [subLiteral, List.cons_append, List.nil_append] at pool now
  go_run
  go_keep pool leads_blockTransactions (b := B) with q heap ⟨list, count, -⟩
  have slots : CacheConnectSlots r B.txs.val.length (Btcd.RiscV.storeLE 8 heap
      (r 2 + 18446744073709551600#64) (BitVec.ofNat 64 B.txs.val.length)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [readMemory]
  go_run 0x46
  have stores : Changes [(r 2 + 18446744073709551552#64, 64)] heap (Btcd.RiscV.storeLE 8 heap
      (r 2 + 18446744073709551600#64) (BitVec.ofNat 64 B.txs.val.length)) := by region
  replace now := now.stores (stores.mono (by simp))
  have same := pool.same (by region) stores
  replace same := fun s mem => same_trans (bytes s mem) (same s mem)
  replace pool := pool.stores now.able (stores.mono (by simp))
  generalize at_last : Btcd.RiscV.storeLE 8 heap (r 2 + 18446744073709551600#64)
    (BitVec.ofNat 64 B.txs.val.length) = last at *
  have all := now.with_pool pool
  have inner : Covered ([(r 2 + 18446744073709551552#64, 64), (r 2 + 8#64, 24),
      (r 10 + 88#64, 8)] ++ (ms ++ es ++ zs ++ (boxCells bs ++ vs)))
      ([(r 2 + 18446744073709551552#64, 64), (r 2 + 8#64, 24), (r 10 + 88#64, 8)] ++
        (ms ++ es ++ zs ++ (boxCells bs ++ vs))) := fun s mem => ⟨s, mem, .refl⟩
  have use : Covered ([(r 2 + 18446744073709551552#64, 64), (r 2 + 8#64, 24),
      (r 10 + 88#64, 8)] ++ (ms ++ es ++ zs ++ (boxCells bs ++ vs)))
      ([(r 2 + 18446744073709551552#64, 64), (r 2 + 8#64, 24), (r 10 + 88#64, 8),
        (r 11 + 64#64, 4)] ++ (ms ++ es ++ zs ++ (boxCells bs ++ vs))) := fun s mem => by
    refine ⟨s, ?_, .refl⟩
    rcases List.mem_append.mp mem with mem | mem
    · exact List.mem_append_left _ (List.mem_append_left [(r 11 + 64#64, 4)] mem)
    · exact List.mem_append_right _ mem
  have restart := all.keep (K := []) (fun _ mem => nomatch mem) inner use
    (fun _ _ _ mem => nomatch mem)
  have wordFrame : Apart (r 2 + 18446744073709551552#64, 64) (r 11 + 64#64, 4) :=
      fun x one two => by
    refine framed (r 11 + 64#64, 4) (List.mem_append_right _ (List.mem_append_left _
      List.mem_cons_self)) x ?_ two
    simpa only [subLiteral] using one
  have wordApart : ∀ s ∈ [(r 2 + 8#64, 24), (r 10 + 88#64, 8)] ++
      (ms ++ es ++ zs ++ (boxCells bs ++ vs)), Apart s (r 11 + 64#64, 4) := fun s mem => by
    rcases List.mem_append.mp mem with mem | mem
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact ready'.separate.1 _ (List.mem_append_right _ List.mem_cons_self)
      obtain rfl := List.mem_singleton.mp mem
      exact ready'.separate.2.1 _ (List.mem_append_right _ List.mem_cons_self)
    · exact word s mem
  have value' : readLE last (r 11 + 64#64) 4 = BitVec.ofNat 64 height :=
    (read_agree fun x hit => now.kept x (heldWord x hit) (outside_iff.mpr fun q one other =>
      wordApart q one x other hit)).trans value
  have clear : ∀ s ∈ cacheConnectHolds (r 2) (r 10) ++ (ms ++ es ++ zs ++ (boxCells bs ++ vs)),
      Apart s (r 11 + 64#64, 4) := fun s mem => by
    rcases List.mem_append.mp mem with mem | mem
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact wordFrame
      · exact wordApart s (List.mem_append_left _ mem)
    · exact word s mem
  have still' := now.world.still
  have away0 : Away (r 2 + 18446744073709551552#64, 64)
      [(r 2 + 8#64, 24), (r 10 + 88#64, 8)] := fun q one => by
    simpa only [subLiteral] using away q (List.mem_append_left _ one)
  have fill := leads_cacheConnectEach (u := r) (d := S.data (r 11 + 72#64)) (S₀ := S) (W := W)
    (base := base) (room := room) (zs := zs) (bs := bs) (txs := B.txs.val) (height := height) rt
    errors tokens blocks msg lib fetch table deeper outType spentType type byte gl types types'
    rows at_bs small few low db shown link thread frame args total away0 apart
    B.txs.val.length 0 (S.keep last []) (extends_keep still')
  refine Leads.mono (fill _ last ms es vs f t n coins (by omega)
    ⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩ cache restart
    (fun s mem q one => pool.away s mem q (List.mem_append_left [(r 11 + 64#64, 4)] one)) far far'
    ((extends_keep still').coins (coins'.same lib.toCoinMapRules
      (fun s mem => same s (by simp [mem])) fun s mem => same s (by simp [mem])))
    ((extends_keep still').ids (ids.same fun s mem => same s (List.mem_append_right _ mem)))
    ((extends_keep still').spentAt (spent.same fun s mem => same s (by simp [mem])))
    (heldWord.grown now.live) value' clear ?slots ?q2 ?q27 ?q5 ?q10 ?q11) fun state done => ?_
  case slots => exact slots
  case q2 => simp only [↓readPut]
  case q27 => simp only [↓readPut]
  case q5 => simp only [↓readPut]
  case q10 => simp only [↓readPut, Nat.mul_zero, BitVec.add_zero]
  case q11 => simp only [↓readPut]
  rw [List.drop_zero] at done
  refine all.onward inner done fun result => ?_
  obtain ⟨t', taken, ok, ms', es', f', vs', ws, run, iff, held, spent', ids', new, new', new'',
    fzs, fboxes, aw, zb, ww⟩ := result
  rw [keep_keep, List.nil_append] at held spent' ids'
  exact ⟨t', taken, ok, ms', es', f', vs', ws, run, iff, held, spent', ids',
    fun s h => fresh_before (new s h) now.live, fun s h => fresh_before (new' s h) now.live,
    fun s h => fresh_before (new'' s h) now.live, fun s h => fresh_before (fzs s h) now.live,
    fun s h => fresh_before (fboxes s h) now.live, aw, zb, ww⟩

end BtcLean.Impl.ISA.RV64.Chain
