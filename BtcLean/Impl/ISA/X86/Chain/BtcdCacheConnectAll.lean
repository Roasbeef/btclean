import BtcLean.Impl.ISA.RV64.Chain.BtcdCacheConnectAll
import BtcLean.Impl.ISA.X86.Chain.BtcdBlockTransactions
import BtcLean.Impl.ISA.X86.Chain.BtcdCacheConnectTx

/-!
  # Connecting a block to btcd's coin cache on x86-64

  `(*utxoCache).connectTransactions` calls `connectTransaction` for each transaction of the
  block. It stops at the first error.

  Checked claims:
  * `leads_cacheConnectEach`: the loop connects the transactions one by one.
  * `leads_cacheConnectAll`: what `(*utxoCache).connectTransactions` does to the cache, the
    spent coins and the ids of the transactions.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64.Go (Able Activation BlockBoxAt BoxAt CoinMapView CoinsAt Constant
  Extends Fresh Given Held IdsAt Lasting Now Pointers Pool SpentAt World boxCells extends_keep
  keep_keep same_trans)
open BtcLean.Impl.ISA.RV64.Chain (Bounded cacheTxsSize fresh_after fresh_apart fresh_before
  le_cacheTxsSize)
open BtcLean.Impl.ISA.RV64.Wide (Keeps Frozen)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S S₀ : Given} {W : CoinMapView} {r u : Nat → Word} {m m' : Memory}
  {f : List (BitVec 8) → Option Word} {t : CoinTable} {n D E depth k room height : Nat}
  {sp v b h d : Word} {ms es zs vs w l new : List (Word × Nat)} {bs : List Word}
  {txs rest : List Tx} {tx : Tx} {i : Nat} {base : OutPoint → Option Coin} {cost : Nat → Nat}
  {A : Activation} {post : State → Prop} {coins : List Coin} {g g₀ : Flags} {fs : Word}

/-- Connecting the transactions to a cache with at most `n` entries takes at most this much. -/
def cacheTxsCost (G : Program) (W : CoinMapView) (cost : Nat → Nat) : List Tx → Nat → Nat
  | [], _ => 0
  | tx :: txs, n => cacheTxCost G W cost tx n +
      cacheTxsCost G W cost txs (n + tx.body.inputs.val.length + tx.body.outputs.val.length)

/-- What connecting the transactions `rest` leaves behind. The cache is at `v`, and `h` is the
header of the spent coins. btcd had the table `t` with the spent coins `coins`. The table has at
most `N` keys behind the call. -/
def CacheConnectedAll (G : Program) (S : Given) (W : CoinMapView) (base : OutPoint → Option Coin)
    (start : Memory) (v h : Word) (height : Nat) (t : CoinTable) (N room : Nat) (rest : List Tx)
    (bs : List Word) (txs : List Tx) (ms es zs vs : List (Word × Nat)) (coins : List Coin)
    (q : Nat → Word) (heap : Memory) : Prop :=
  ∃ t' taken all ms' es' f' vs' ws, CoinTable.ConnectRun base height t rest t' taken all ∧
    (q 0 = 0#64 ↔ all = true) ∧
    CoinsAt G.base (S.keep heap ws) W heap (v + 24#64) ms' es' f' t' N ∧
    SpentAt G.base (S.keep heap ws) heap h zs (coins ++ taken) room ∧
    IdsAt G.base (S.keep heap ws) heap bs vs' txs ∧
    (∀ s ∈ ms', Fresh G.base start heap ms s) ∧ (∀ s ∈ es', Fresh G.base start heap es s) ∧
    (∀ s ∈ ws, Fresh G.base start heap [] s) ∧ (∀ s ∈ zs, Fresh G.base start heap zs s) ∧
    (∀ s ∈ boxCells bs ++ vs', Fresh G.base start heap (boxCells bs ++ vs) s) ∧
    (∀ s ∈ ms' ++ es' ++ ws, Away s (zs ++ (boxCells bs ++ vs'))) ∧
    (∀ s ∈ zs, Away s (boxCells bs ++ vs')) ∧ ∀ s ∈ ws, Away s (ms' ++ es')

/-- The ranges that `connectTransactions` writes, apart from the coins, the spent coins and the
ids. The caller has the stack pointer `x`, and the cache is at `v`. -/
abbrev cacheConnectWrites (x v : Word) : List (Word × Nat) :=
  [(x + 18446744073709551544#64, 72), (x + 8#64, 24), (v + 88#64, 8)]

/-- The ranges that it relies on: also the return address. -/
abbrev cacheConnectHolds (x v : Word) : List (Word × Nat) :=
  [(x + 18446744073709551544#64, 72), (x + 8#64, 24), (v + 88#64, 8), (x, 8)]

/-- A call of `connectTransaction`. The new ranges replace the old ones. -/
private theorem leads_callConnectTx (rt : Runtime G) (errors : ErrorLibrary G)
    (tokens : TokenLibrary G) (blocks : BlockLibrary G) (msg : MessageLibrary G)
    (lib : MapSliceLibrary G W D) (fetch : FetchLibrary G W E base cost)
    (table : OpcodeRecords G S) (deeper : G.deep + 400 ≤ D)
    (outType : Constant S btcdAMD64OutPointTypeBase btcdAMD64OutPointType)
    (spentType : Constant S btcdAMD64SpentOutTypeBase btcdAMD64SpentOutType)
    (type : Constant S btcdAMD64CoinEntryTypeBase btcdAMD64CoinEntryType)
    (byte : Constant S btcdAMD64ByteTypeBase btcdAMD64ByteType) (gl : Globals G S)
    (types : BtcdTypes S) (types' : MerkleTypes S) (code : CoinCode G m')
    (cache : Linked G.p BtcdCacheAMD64.image m')
    (now : Now G.base S A sp depth w l new k m)
    (pool : Pool G.base S A sp l (ms ++ es ++ zs ++ (boxCells bs ++ vs)) m)
    (far : ∀ s ∈ ms ++ es, Away s (zs ++ (boxCells bs ++ vs)))
    (far' : ∀ s ∈ zs, Away s (boxCells bs ++ vs))
    (coins' : CoinsAt G.base S W m' (v + 24#64) ms es f t n) (ids : IdsAt G.base S m' bs vs txs)
    (one : bs[i]? = some b) (two : txs[i]? = some tx) (small : Bounded tx)
    (low : height < 2 ^ 31)
    (spent : SpentAt G.base S m' h zs coins (room + (spentBy tx).length))
    (stores : Changes w m m') (link : Canonical (readLE m' sp 8)) (high : sp.toNat + 8 ≤ G.top)
    (clear : Away (sp, 8) [(sp + 8#64, 24), (v + 88#64, 8)]) (forward : Forward r)
    (low_zero : r 46 = 0#64) (high_zero : r 47 = 0#64) (top : r 4 = sp) (thread : r 14 = G.thread)
    (at0 : r 0 = v) (at3 : r 3 = b) (at1 : r 1 = BitVec.ofNat 64 height) (at7 : r 7 = h)
    (deep : max D E + 328 ≤ depth) (sub : Covered [(sp + 8#64, 24), (v + 88#64, 8)] w)
    (use : Covered [(sp + 8#64, 24), (v + 88#64, 8)] l) (inner : Covered w l)
    (own' : Covered [(sp, 8)] l) (cheap : cacheTxCost G W cost tx n ≤ k)
    (args : Owned (reads G.p) (writes G.p) 8 (sp + 8#64, 24))
    (total : Owned (reads G.p) (writes G.p) 8 (v + 88#64, 8))
    (db : Shown (reads G.p) 8 (v, 8)) (off : Away (sp + 8#64, 24) [(v + 88#64, 8)])
    (next : ∀ q g' heap, q 4 = r 4 + 8#64 → Keeps savedGo q r → Forward q →
      Now G.base S A sp depth w l new k m' →
      Now G.base S A sp depth w l new (k - cacheTxCost G W cost tx n) heap →
      Still S.I S.start heap → Spares l [(sp + 8#64, 24), (v + 88#64, 8)] m' heap →
      (∀ hs', (∀ s ∈ hs', Fresh G.base m' heap (ms ++ es ++ zs ++ (boxCells bs ++ vs)) s) →
          Pool G.base S A sp l hs' heap ∧
            ∀ s ∈ hs', Fresh G.base A.mem heap (ms ++ es ++ zs ++ (boxCells bs ++ vs)) s) ∧
        (∀ x, G.heap.live A.mem x → G.heap.live m' x) ∧ World G.base S m' ∧
        CacheConnected G S W base m' v h height t
          (n + tx.body.inputs.val.length + tx.body.outputs.val.length) room tx bs txs ms es zs vs
          coins q heap →
      Frozen (user G.p) m' heap → Leads G.p G.lib ⟨readLE m' (r 4) 8, q, g', heap, fs⟩ post) :
    Leads G.p G.lib ⟨btcdAMD64CacheConnectBase, r, g, m', fs⟩ post := by
  subst top at0 at3 at7
  have ready := ready_pool now (qs := []) pool stores link high clear forward low_zero high_zero
    rfl thread sub use (fun _ mem => nomatch mem) deep cheap
    ⟨by simpa using off, away_nil, trivial⟩
  have wide : Covered [(r 4, 8)] l := own'
  have none_ : Pool G.base S A (r 4) l [] m :=
    ⟨fun _ mem => (nomatch mem), fun _ mem => (nomatch mem), fun _ mem => (nomatch mem),
      fun _ mem => (nomatch mem)⟩
  refine leads_renew (rs := [(r 4 + 8#64, 24), (r 0 + 88#64, 8)]) now pool none_
    (fun _ _ => fun _ mem => nomatch mem)
    (leads_cacheConnectTx (height := height) rt errors tokens blocks msg lib fetch table deeper
      outType spentType type byte gl types types' code cache ready pool.able (pool.less wide).away
      far far' args total db coins' ids one two small.1 small.2.1 small.2.2.1 small.2.2.2 at1 low
      spent)
    stores rfl sub use inner cheap
    fun q g heap top same forward was after still spares result frozen => ?_
  obtain ⟨renew, -, -, out⟩ := result
  exact next q g heap top same forward was after still spares
    ⟨fun hs' fresh => have ⟨pool, _, new⟩ := renew hs' fresh; ⟨pool, new⟩, was.live, was.world,
      out⟩ frozen

/-- What the loop of `connectTransactions` keeps on its stack. -/
structure CacheConnectSlots (u : Nat → Word) (len : Nat) (d : Word) (m : Memory) : Prop where
  /-- The cache. -/
  cache : readLE m (u 4 + 8#64) 8 = u 0
  /-- The block. -/
  block : readLE m (u 4 + 16#64) 8 = u 3
  /-- The header of the spent coins. -/
  header : readLE m (u 4 + 24#64) 8 = u 1
  /-- The transactions. -/
  data : readLE m (u 4 + 18446744073709551600#64) 8 = d
  /-- The number of transactions. -/
  count : readLE m (u 4 + 18446744073709551592#64) 8 = BitVec.ofNat 64 len

set_option maxRecDepth 65536 in
/-- The loop connects the transactions from the number `i` on. -/
theorem leads_cacheConnectEach (rt : Runtime G) (errors : ErrorLibrary G)
    (tokens : TokenLibrary G) (blocks : BlockLibrary G) (msg : MessageLibrary G)
    (lib : MapSliceLibrary G W D) (fetch : FetchLibrary G W E base cost)
    (table : OpcodeRecords G S₀) (deeper : G.deep + 400 ≤ D)
    (outType : Constant S₀ btcdAMD64OutPointTypeBase btcdAMD64OutPointType)
    (spentType : Constant S₀ btcdAMD64SpentOutTypeBase btcdAMD64SpentOutType)
    (type : Constant S₀ btcdAMD64CoinEntryTypeBase btcdAMD64CoinEntryType)
    (byte : Constant S₀ btcdAMD64ByteTypeBase btcdAMD64ByteType) (gl : Globals G S₀)
    (types : BtcdTypes S₀) (types' : MerkleTypes S₀)
    (rows : Pointers G.base S₀ (BoxAt G.base S₀) d txs)
    (at_bs : ∀ i < txs.length, bs[i]? = some (S₀.data (d + BitVec.ofNat 64 (8 * i))))
    (small : ∀ tx ∈ txs, Bounded tx) (few : txs.length < 2 ^ 31) (low : height < 2 ^ 31)
    (db : Shown (reads G.p) 8 (u 0, 8)) (block : Shown (reads G.p) 8 (u 3, 104))
    {start : Memory} {cost₀ : Nat}
    (ready : Ready G S₀ u start [(u 4 + 8#64, 24), (u 0 + 88#64, 8)] [] (max D E + 400) cost₀)
    (stack : Owned (reads G.p) (writes G.p) 8 (u 4 + 18446744073709551544#64, 72))
    (args : Owned (reads G.p) (writes G.p) 8 (u 4 + 8#64, 24))
    (total : Owned (reads G.p) (writes G.p) 8 (u 0 + 88#64, 8))
    (sides : Away (u 4 + 18446744073709551544#64, 72) [(u 4 + 8#64, 24), (u 0 + 88#64, 8)])
    (offs : Away (u 4 + 8#64, 24) [(u 0 + 88#64, 8)]) (j : Nat) :
    ∀ (i : Nat) (S : Given) (_ : Extends S₀ S) (q : Nat → Word) (g : Flags) (heap : Memory)
      (ms es vs : List (Word × Nat)) (f : List (BitVec 8) → Option Word) (t : CoinTable) (n : Nat)
      (coins : List Coin),
      i + j = txs.length → CoinCode G heap → Linked G.p BtcdCacheAMD64.image heap →
      Midway G 64 u heap q heap →
      Now G.base S ⟨u 4, cacheConnectWrites (u 4) (u 0) ++
          (ms ++ es ++ zs ++ (boxCells bs ++ vs)), cacheTxsCost G W cost (txs.drop i) n, heap⟩
        (u 4 + 18446744073709551544#64) (max D E + 328)
        (cacheConnectWrites (u 4) (u 0) ++ (ms ++ es ++ zs ++ (boxCells bs ++ vs)))
        (cacheConnectHolds (u 4) (u 0) ++ (ms ++ es ++ zs ++ (boxCells bs ++ vs))) []
        (cacheTxsCost G W cost (txs.drop i) n) heap →
      (∀ s ∈ ms ++ es ++ zs ++ (boxCells bs ++ vs), Away s (cacheConnectHolds (u 4) (u 0))) →
      (∀ s ∈ ms ++ es, Away s (zs ++ (boxCells bs ++ vs))) →
      (∀ s ∈ zs, Away s (boxCells bs ++ vs)) →
      CoinsAt G.base S W heap (u 0 + 24#64) ms es f t n → IdsAt G.base S heap bs vs txs →
      SpentAt G.base S heap (u 1) zs coins (room + ((txs.drop i).flatMap spentBy).length) →
      Held G.base (u 4) heap (u 3 + 64#64, 4) →
      readLE heap (u 3 + 64#64) 4 = BitVec.ofNat 64 height →
      (∀ s ∈ cacheConnectWrites (u 4) (u 0) ++ (ms ++ es ++ zs ++ (boxCells bs ++ vs)),
        Apart s (u 3 + 64#64, 4)) →
      CacheConnectSlots u txs.length d heap →
      q 0 = d → q 1 = BitVec.ofNat 64 i → q 3 = BitVec.ofNat 64 txs.length →
      Canonical (readLE heap (u 4) 8) →
      Leads G.p G.lib ⟨0x7bdfa5#64, q, g, heap, fs⟩
        (Returned G ⟨btcdAMD64CacheConnectAllBase, u, g₀, heap, fs⟩
          (cacheConnectWrites (u 4) (u 0) ++ (ms ++ es ++ zs ++ (boxCells bs ++ vs)))
          (cacheTxsCost G W cost (txs.drop i) n)
          (CacheConnectedAll G S W base heap (u 0) (u 1) height t
            (cacheTxsSize (txs.drop i) n) room (txs.drop i) bs txs ms es zs vs coins)) := by
  induction j with
  | zero =>
    intro i S ext q g heap ms es vs f t n coins eq code cache mid now far maps spentApart table'
      ids spent _ _ _ ⟨cached, savedBlock, header, data, count⟩ at0 at1 at3 linked
    obtain rfl : i = txs.length := by omega
    delta cacheConnectWrites cacheConnectHolds at *
    xgo_resume 64
    xgo_run
    rw [ite_eq_left (le_refl _)]
    xgo_run
    have full := now
    replace now := now.less (w' := []) (l' := []) (n' := []) (d := max D E + 328)
      (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h) le_rfl le_rfl
    xgo_return
    have held (s : Word × Nat) (mem : s ∈ ms ++ es ++ zs ++ (boxCells bs ++ vs)) :
        Fresh G.base heap heap (ms ++ es ++ zs ++ (boxCells bs ++ vs)) s := fun x hit => by
      have among : s ∈ [(u 4 + 18446744073709551544#64, 72), (u 4 + 8#64, 24),
          (u 0 + 88#64, 8)] ++ (ms ++ es ++ zs ++ (boxCells bs ++ vs)) :=
        List.mem_append_right _ mem
      have among' : s ∈ [(u 4 + 18446744073709551544#64, 72), (u 4 + 8#64, 24),
          (u 0 + 88#64, 8), (u 4, 8)] ++ (ms ++ es ++ zs ++ (boxCells bs ++ vs)) :=
        List.mem_append_right _ mem
      exact ⟨(full.able s among x hit).1, (full.able s among x hit).2.1,
        (full.held s among' x hit).live, fun _ => ⟨s, mem, hit⟩⟩
    have part (l : List (Word × Nat))
        (sub : ∀ s ∈ l, s ∈ ms ++ es ++ zs ++ (boxCells bs ++ vs)) (s : Word × Nat)
        (mem : s ∈ l) : Fresh G.base heap heap l s := fun x hit =>
      have h := held s (sub s mem) x hit
      ⟨h.1, h.2.1, h.2.2.1, fun _ => ⟨s, mem, hit⟩⟩
    rw [List.drop_length]
    refine ⟨t, [], true, ms, es, f, vs, [], .done t, by simp only [↓readPut], ?held, ?spent,
      (extends_keep full.world.still).ids ids,
      part ms (fun s h => by simp [h]), part es (fun s h => by simp [h]),
      fun _ mem => (nomatch mem), part zs (fun s h => by simp [h]),
      part (boxCells bs ++ vs) (fun s h => List.mem_append_right _ h), ?apart1, spentApart,
      fun _ mem => nomatch mem⟩
    case held => exact (extends_keep full.world.still).coins table'
    case spent =>
      rw [List.append_nil]
      exact (extends_keep full.world.still).spentAt (spent.fewer (by omega))
    case apart1 =>
      intro s mem
      rw [List.append_nil] at mem
      exact maps s mem
  | succ j ih =>
    intro i S ext q g heap ms es vs f t n coins eq code cache mid now far maps spentApart table'
      ids spent word value clear₀ ⟨cached, savedBlock, header, data, count⟩ at0 at1 at3
      linked
    delta cacheConnectWrites cacheConnectHolds at *
    have code' := code
    obtain ⟨sigs, scripts, merkle, sizes, coinImage⟩ := code
    have lt : i < txs.length := by omega
    have rows' := ext.pointers (fun _ _ h => ext.box h) rows
    obtain ⟨shown, own, box⟩ := rows'.at_ lt
    replace shown : Shown (reads G.p) 8 _ := shown
    have at_b : bs[i]? = some (S.data (d + BitVec.ofNat 64 (8 * i))) := by
      obtain ⟨-, own₀, -⟩ := rows.at_ lt
      rw [ext.data own₀]
      exact at_bs i lt
    have step : txs.drop i = txs[i] :: txs.drop (i + 1) := List.drop_eq_getElem_cons lt
    have now₁ := now.drop_pool
    have pool := now.pool far
    xgo_resume 64
    xgo_run
    rw [ite_eq_right (by rw [toInt_small (by omega), toInt_small (by omega)]; omega)]
    xgo_run
    simp only [index_eight]
    generalize at_a : d + BitVec.ofNat 64 (8 * i) = a at *
    have still := now.world.still
    have stores : Changes [(u 4 + 18446744073709551544#64, 72)] heap
        (Btcd.RiscV.storeLE 8 (Btcd.RiscV.storeLE 8 heap (u 4 + 18446744073709551584#64)
          (BitVec.ofNat 64 i)) (u 4 + 18446744073709551544#64) 8118218#64) := by region
    have first : Changes [(u 4 + 18446744073709551544#64, 72)] heap
        (Btcd.RiscV.storeLE 8 heap (u 4 + 18446744073709551584#64) (BitVec.ofNat 64 i)) := by
      region
    have kept := pool.same (by region) stores
    have loaded : readLE (Btcd.RiscV.storeLE 8 heap (u 4 + 18446744073709551584#64)
        (BitVec.ofNat 64 i)) a 8 = S.data a :=
      read_still (now.stores (first.mono (by simp))).world.still own (by region)
    have wordKept : readLE (Btcd.RiscV.storeLE 8 heap (u 4 + 18446744073709551584#64)
        (BitVec.ofNat 64 i)) (u 3 + 64#64) 4 = BitVec.ofNat 64 height :=
      (read_agree fun x hit => first x (outside_iff.mpr fun q one other => by
        obtain rfl := List.mem_singleton.mp one
        exact clear₀ _ (List.mem_append_left _ List.mem_cons_self) x other hit)).trans value
    generalize at_mid : Btcd.RiscV.storeLE 8 (Btcd.RiscV.storeLE 8 heap
      (u 4 + 18446744073709551584#64) (BitVec.ofNat 64 i))
      (u 4 + 18446744073709551544#64) 8118218#64 = mid at *
    have link' : readLE mid (u 4 + 18446744073709551544#64) 8 = 8118218#64 := by
      rw [← at_mid]; simp only [readMemory]
    have index : readLE mid (u 4 + 18446744073709551584#64) 8 = BitVec.ofNat 64 i := by
      rw [← at_mid]; simp only [readMemory]
    have keep₀ (s r' : Word × Nat)
        (mem : r' ∈ [(u 4 + 18446744073709551544#64, 72), (u 4 + 8#64, 24),
          (u 0 + 88#64, 8), (u 4, 8)]) (part : Part s r')
        (one : Apart s (u 4 + 18446744073709551584#64, 8))
        (two : Apart s (u 4 + 18446744073709551544#64, 8)) : Same s heap mid := fun x hit => by
      rw [← at_mid]
      exact (show Changes [(u 4 + 18446744073709551584#64, 8),
        (u 4 + 18446744073709551544#64, 8)] heap _ by region) x
        (outside_iff.mpr fun q among other => by
          rcases List.mem_cons.mp among with rfl | among
          · exact one x hit other
          · obtain rfl := List.mem_singleton.mp among
            exact two x hit other)
    have apartFrame : Apart (u 4 + 18446744073709551544#64, 72) (u 0 + 88#64, 8) :=
      sides _ (.tail _ (.head _))
    have spill : Owned (reads G.p) (writes G.p) 8 (u 4 + 18446744073709551552#64, 24) := by
      region
    have sep : Apart (u 4 + 18446744073709551552#64, 24) (u 0 + 88#64, 8) :=
      apart_parts apartFrame (by region) .refl
    have split : ((txs.drop i).flatMap spentBy).length =
        ((txs.drop (i + 1)).flatMap spentBy).length + (spentBy txs[i]).length := by
      rw [step, List.flatMap_cons, List.length_append, Nat.add_comm]
    have budget : cacheTxsCost G W cost (txs.drop i) n = cacheTxCost G W cost txs[i] n +
        cacheTxsCost G W cost (txs.drop (i + 1)) (n + txs[i].body.inputs.val.length +
          txs[i].body.outputs.val.length) := by
      rw [step]; rfl
    refine leads_callConnectTx (v := u 0) (b := S.data a) (h := u 1) (n := n) (f := f)
      (t := t) (coins := coins) (room := room + ((txs.drop (i + 1)).flatMap spentBy).length)
      (ms := ms) (es := es) (zs := zs) (vs := vs) (bs := bs) (txs := txs) (tx := txs[i])
      (height := height) (m' := mid) (i := i) (sp := u 4 + 18446744073709551544#64) rt errors
      tokens blocks msg lib fetch (OpcodeRecords.more table ext) deeper (ext.constant outType)
      (ext.constant spentType) (ext.constant type) (ext.constant byte) ?gl ?types ?merkle
      ⟨sigs, scripts, merkle, sizes, coinImage⟩ cache now₁ pool
      maps spentApart ?table ?ids at_b (List.getElem?_eq_getElem lt)
      (small _ (List.getElem_mem lt)) low ?spent ?stores ?link ?high ?clear ?forward ?low_zero
      ?high_zero ?top ?thread ?at0 ?at3 ?at1 ?at7 le_rfl ?sub ?use ?inner ?own' ?cheap ?args
      total db ?off ?next
    case gl =>
      exact ⟨ext.constant gl.ruleError, fun x h => ext.sub x (gl.numbers x h),
        gl.numbersShown, fun x h => ext.sub x (gl.limits x h), gl.limitsShown,
        ext.text gl.zeroHash⟩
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
    case link => rw [link']; unfold Canonical; decide
    case cheap => rw [budget]; exact Nat.le_add_right _ _
    case args => simpa only [BitVec.add_assoc, addLiterals] using spill
    case off =>
      simp only [BitVec.add_assoc, addLiterals]
      intro q one
      obtain rfl := List.mem_singleton.mp one
      exact sep
    case at3 => simp only [↓readPut]; exact loaded
    case at1 => simp only [↓readPut]; exact wordKept
    case next =>
      clear pool
      xgo_next q' heap' ⟨renew, mid_live, mid_world, out⟩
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
          (mem : r' ∈ [(u 4 + 18446744073709551544#64, 72), (u 4 + 8#64, 24),
            (u 0 + 88#64, 8), (u 4, 8)]) (part : Part s r')
          (one : Apart s (u 4 + 18446744073709551552#64, 24))
          (two : Apart r' (u 0 + 88#64, 8)) : Same s mid heap' := fun x hit =>
        spares r' mem x (part x hit) (outside_iff.mpr fun q among other => by
          rcases List.mem_cons.mp among with rfl | among
          · exact one x hit (by simpa only [BitVec.add_assoc, addLiterals] using other)
          · obtain rfl := List.mem_singleton.mp among
            exact two x (part x hit) other)
      have apartArgs : Apart (u 4 + 8#64, 24) (u 0 + 88#64, 8) := offs _ (.head _)
      have apartLink : Apart (u 4, 8) (u 0 + 88#64, 8) := clear _ (.tail _ (.head _))
      have back_link : readLE heap' (u 4) 8 = readLE heap (u 4) 8 :=
        ((keep (u 4, 8) (u 4, 8) (by simp) .refl (by region) apartLink).read (by region)).trans
          ((keep₀ (u 4, 8) (u 4, 8) (by simp) .refl (by region) (by region)).read (by region))
      have savedMid : readLE mid (u 4 + 18446744073709551608#64) 8 = u 5 :=
        ((keep₀ (u 4 + 18446744073709551608#64, 8) _ (.head _) (by region) (by region)
          (by region)).read (by region)).trans saved
      have dataMid : readLE mid (u 4 + 18446744073709551600#64) 8 = d :=
        ((keep₀ (u 4 + 18446744073709551600#64, 8) _ (.head _) (by region) (by region)
          (by region)).read (by region)).trans data
      have countMid : readLE mid (u 4 + 18446744073709551592#64) 8 =
          BitVec.ofNat 64 txs.length :=
        ((keep₀ (u 4 + 18446744073709551592#64, 8) _ (.head _) (by region) (by region)
          (by region)).read (by region)).trans count
      have saved' : readLE heap' (u 4 + 18446744073709551608#64) 8 = u 5 :=
        ((keep (u 4 + 18446744073709551608#64, 8) _ (.head _) (by region) (by region)
          apartFrame).read (by region)).trans savedMid
      have args' (x : Word) (part : Part (x, 8) (u 4 + 8#64, 24))
          (one : Apart (x, 8) (u 4 + 18446744073709551552#64, 24))
          (two : Apart (x, 8) (u 4 + 18446744073709551584#64, 8))
          (three : Apart (x, 8) (u 4 + 18446744073709551544#64, 8)) :
          readLE heap' x 8 = readLE heap x 8 :=
        ((keep (x, 8) (u 4 + 8#64, 24) (by simp) part one apartArgs).read (by region)).trans
          ((keep₀ (x, 8) (u 4 + 8#64, 24) (by simp) part two three).read (by region))
      have cacheSlot : readLE heap' (u 4 + 8#64) 8 = u 0 :=
        (args' _ (by region) (by region) (by region) (by region)).trans cached
      have blockSlot : readLE heap' (u 4 + 16#64) 8 = u 3 :=
        (args' _ (by region) (by region) (by region) (by region)).trans savedBlock
      have headerSlot : readLE heap' (u 4 + 24#64) 8 = u 1 :=
        (args' _ (by region) (by region) (by region) (by region)).trans header
      have indexSlot : readLE heap' (u 4 + 18446744073709551584#64) 8 = BitVec.ofNat 64 i :=
        ((keep (u 4 + 18446744073709551584#64, 8) _ (.head _) (by region) (by region)
          apartFrame).read (by region)).trans index
      have dataSlot : readLE heap' (u 4 + 18446744073709551600#64) 8 = d :=
        ((keep (u 4 + 18446744073709551600#64, 8) _ (.head _) (by region) (by region)
          apartFrame).read (by region)).trans dataMid
      have countSlot : readLE heap' (u 4 + 18446744073709551592#64) 8 =
          BitVec.ofNat 64 txs.length :=
        ((keep (u 4 + 18446744073709551592#64, 8) _ (.head _) (by region) (by region)
          apartFrame).read (by region)).trans countMid
      cases all with
      | false =>
        have failed : q' 0 ≠ 0#64 := fun h => Bool.false_ne_true (iff.mp h)
        xgo_run
        rw [ite_eq_right failed]
        xgo_run
        have full := now
        replace now := now.less (w' := []) (l' := []) (n' := []) (d := max D E + 328)
          (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h) le_rfl le_rfl
        xgo_return
        refine ⟨t₁, taken, false, ms', es', f', vs', ws, ?run,
          by simp only [↓readPut]; simp [failed], ?held, spent₁.fewer (by omega), ids₁,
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
        have zero : q' 0 = 0#64 := iff.mpr rfl
        xgo_run 69
        have lasting : ∀ s ∈ ws, Lasting G.base heap' s := fun s h =>
          (fr_ws s h).lasting mid_world (fun _ mem => nomatch mem)
        have first_live := now.live
        have after := now.less
          (w' := [(u 4 + 18446744073709551544#64, 72), (u 4 + 8#64, 24), (u 0 + 88#64, 8)])
          (l' := [(u 4 + 18446744073709551544#64, 72), (u 4 + 8#64, 24), (u 0 + 88#64, 8),
            (u 4, 8)])
          (n' := []) (d := max D E + 328)
          (k' := cacheTxsCost G W cost (txs.drop (i + 1)) (n + txs[i].body.inputs.val.length +
            txs[i].body.outputs.val.length))
          (fun s mem => ⟨s, mem, .refl⟩) (fun s mem => ⟨s, mem, .refl⟩) (fun _ mem => nomatch mem)
          le_rfl (by rw [budget]; omega)
        have all0 := after.with_pool pool'
        have wider : ∀ s ∈ ms' ++ es' ++ zs ++ (boxCells bs ++ vs'),
            s ∈ ms' ++ es' ++ zs ++ (boxCells bs ++ vs') ++ ws := fun s mem =>
          List.mem_append_left _ mem
        have inner : Covered ([(u 4 + 18446744073709551544#64, 72), (u 4 + 8#64, 24),
            (u 0 + 88#64, 8)] ++ (ms' ++ es' ++ zs ++ (boxCells bs ++ vs')))
            ([(u 4 + 18446744073709551544#64, 72), (u 4 + 8#64, 24), (u 0 + 88#64, 8)] ++
              (ms' ++ es' ++ zs ++ (boxCells bs ++ vs') ++ ws)) := fun s mem =>
          ⟨s, (List.mem_append.mp mem).elim (List.mem_append_left _)
            (fun mem => List.mem_append_right _ (wider s mem)), .refl⟩
        have inner' : Covered ([(u 4 + 18446744073709551544#64, 72), (u 4 + 8#64, 24),
            (u 0 + 88#64, 8), (u 4, 8)] ++ (ms' ++ es' ++ zs ++ (boxCells bs ++ vs')))
            ([(u 4 + 18446744073709551544#64, 72), (u 4 + 8#64, 24), (u 0 + 88#64, 8),
              (u 4, 8)] ++ (ms' ++ es' ++ zs ++ (boxCells bs ++ vs') ++ ws)) := fun s mem =>
          ⟨s, (List.mem_append.mp mem).elim (List.mem_append_left _)
            (fun mem => List.mem_append_right _ (wider s mem)), .refl⟩
        have apart_new : ∀ s ∈ [(u 4 + 18446744073709551544#64, 72), (u 4 + 8#64, 24),
            (u 0 + 88#64, 8)] ++ (ms' ++ es' ++ zs ++ (boxCells bs ++ vs')), Away s ws :=
          fun s mem v' one => by
            rcases List.mem_append.mp mem with mem | mem
            · have held : s ∈ [(u 4 + 18446744073709551544#64, 72), (u 4 + 8#64, 24),
                  (u 0 + 88#64, 8), (u 4, 8)] := List.mem_append_left [(u 4, 8)] mem
              exact fresh_apart (fr_ws v' one)
                (fun x hit => mid_live x (now₁.held s held x hit).live) away_nil
            rcases List.mem_append.mp mem with mem | mem
            swap
            · exact (away₁ v' (List.mem_append_right _ one) s (List.mem_append_right _ mem)).symm
            rcases List.mem_append.mp mem with mem | mem
            · exact (ws_away v' one s mem).symm
            · exact (away₁ v' (List.mem_append_right _ one) s (List.mem_append_left _ mem)).symm
        have onward := all0.keep (K := ws) lasting inner inner' apart_new
        have word' : Held G.base (u 4) heap' (u 3 + 64#64, 4) := word.grown first_live
        have value' : readLE heap' (u 3 + 64#64) 4 = BitVec.ofNat 64 height :=
          (read_agree fun x hit => now.kept x (word x hit) (outside_iff.mpr fun q one other =>
            clear₀ q one x other hit)).trans value
        have clear' : ∀ s ∈ [(u 4 + 18446744073709551544#64, 72), (u 4 + 8#64, 24),
            (u 0 + 88#64, 8)] ++ (ms' ++ es' ++ zs ++ (boxCells bs ++ vs')),
            Apart s (u 3 + 64#64, 4) := by
          have live x (hit : Hits (u 3 + 64#64, 4) x) : G.heap.live mid x :=
            mid_live x (word x hit).live
          have old (s : Word × Nat)
              (mem : s ∈ ms ++ es ++ zs ++ (boxCells bs ++ vs)) :
              Apart s (u 3 + 64#64, 4) := clear₀ s (List.mem_append_right _ mem)
          have made (s : Word × Nat) (l : List (Word × Nat)) (new : Fresh G.base mid heap' l s)
              (sub : l ⊆ ms ++ es ++ zs ++ (boxCells bs ++ vs)) :
              Apart s (u 3 + 64#64, 4) :=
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
        have still' := now.world.still
        have ext' : Extends S (S.keep heap' ws) := extends_keep still'
        refine (ih (i + 1) (S.keep heap' ws) (ext.trans ext') _ _ heap' ms' es' vs' f'
          (t₁.putAll ⟨height, decide txs[i].Coinbase⟩ txs[i].body.creates)
          (n + txs[i].body.inputs.val.length + txs[i].body.outputs.val.length) (coins ++ taken)
          (by omega) ⟨sigs, scripts, merkle, sizes, coinImage⟩ cache ?at_mid onward
          (fun s mem => pool'.away s (List.mem_append_left _ mem))
          (fun s mem => away₁ s (List.mem_append_left _ mem)) zsBoxes table₁ ids₁ spent₁
          word' value' clear' ⟨cacheSlot, blockSlot, headerSlot, dataSlot, countSlot⟩
          ?r0 ?r1 ?r3 (back_link ▸ linked)).mono fun state done => ?_
        case at_mid => xgo_midway
        case r0 => simp only [↓readPut]
        case r1 => simp only [↓readPut]; exact (BitVec.ofNat_add i 1).symm
        case r3 => simp only [↓readPut]
        refine leave_onward all0 inner back_link done fun result => ?_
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
          fun s h => fresh_after (new_boxes s h) (fun o h => fresh_before (fr_boxes o h) mid_live)
            first_live,
          ?apart2, zsBoxes'', ?apartMaps⟩
        case run =>
          rw [step]
          exact .next run run'
        case held2 =>
          rw [show cacheTxsSize (txs.drop i) n = cacheTxsSize (txs.drop (i + 1))
            (n + txs[i].body.inputs.val.length + txs[i].body.outputs.val.length) by
              rw [step]; rfl, ← keep_keep]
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
          rcases List.mem_append.mp mem with mem | mem
          · exact away'' s (List.mem_append_left _ mem) q one
          rcases List.mem_append.mp mem with mem | mem
          swap
          · exact away'' s (List.mem_append_right _ mem) q one
          rcases List.mem_append.mp one with one | one
          · exact fresh_apart (new_zs q one) (live s mem) fun o h =>
              away₁ s (List.mem_append_right _ mem) o (List.mem_append_left _ h)
          · exact fresh_apart (new_boxes q one) (live s mem) fun o h =>
              away₁ s (List.mem_append_right _ mem) o (List.mem_append_right _ h)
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
    all_goals xgo_side

set_option maxRecDepth 65536 in
/-- The cache is at RAX, the btcutil.Block is at RBX and RCX is the header of the spent coins. -/
theorem leads_cacheConnectAll {B : BtcLean.Block} (rt : Runtime G) (errors : ErrorLibrary G)
    (tokens : TokenLibrary G) (blocks : BlockLibrary G) (msg : MessageLibrary G)
    (lib : MapSliceLibrary G W D) (fetch : FetchLibrary G W E base cost)
    (table : OpcodeRecords G S) (deeper : G.deep + 400 ≤ D)
    (outType : Constant S btcdAMD64OutPointTypeBase btcdAMD64OutPointType)
    (spentType : Constant S btcdAMD64SpentOutTypeBase btcdAMD64SpentOutType)
    (type : Constant S btcdAMD64CoinEntryTypeBase btcdAMD64CoinEntryType)
    (byte : Constant S btcdAMD64ByteTypeBase btcdAMD64ByteType) (gl : Globals G S)
    (types : BtcdTypes S) (types' : MerkleTypes S) (code : CoinCode G m)
    (cache : Linked G.p BtcdCacheAMD64.image m)
    (ready : Ready G S r m [(r 4 + 8#64, 24), (r 0 + 88#64, 8)]
      ((r 3 + 64#64, 4) :: (ms ++ es ++ zs ++ (boxCells bs ++ vs))) (max D E + 400)
      (cacheTxsCost G W cost B.txs.val n))
    (able : ∀ s ∈ ms ++ es ++ zs ++ (boxCells bs ++ vs), Able G.base S s)
    (beside : ∀ s ∈ ms ++ es ++ zs ++ (boxCells bs ++ vs), Away s [(r 4, 8)])
    (far : ∀ s ∈ ms ++ es, Away s (zs ++ (boxCells bs ++ vs)))
    (far' : ∀ s ∈ zs, Away s (boxCells bs ++ vs))
    (args : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 24))
    (total : Owned (reads G.p) (writes G.p) 8 (r 0 + 88#64, 8))
    (db : Shown (reads G.p) 8 (r 0, 8))
    (block : BlockBoxAt G S (r 3) B)
    (word : ∀ s ∈ ms ++ es ++ zs ++ (boxCells bs ++ vs), Apart s (r 3 + 64#64, 4))
    (value : readLE m (r 3 + 64#64) 4 = BitVec.ofNat 64 height) (low : height < 2 ^ 31)
    (coins' : CoinsAt G.base S W m (r 0 + 24#64) ms es f t n)
    (ids : IdsAt G.base S m bs vs B.txs.val)
    (at_bs : ∀ i < B.txs.val.length,
      bs[i]? = some (S.data (S.data (r 3 + 72#64) + BitVec.ofNat 64 (8 * i))))
    (small : ∀ tx ∈ B.txs.val, Bounded tx) (few : B.txs.val.length < 2 ^ 31)
    (spent : SpentAt G.base S m (r 1) zs coins (room + (B.txs.val.flatMap spentBy).length)) :
    Leads G.p G.lib ⟨btcdAMD64CacheConnectAllBase, r, g, m, fs⟩
      (Returned G ⟨btcdAMD64CacheConnectAllBase, r, g, m, fs⟩
        ([(r 4 + 8#64, 24), (r 0 + 88#64, 8)] ++ (ms ++ es ++ zs ++ (boxCells bs ++ vs)))
        (cacheTxsCost G W cost B.txs.val n)
        (CacheConnectedAll G S W base m (r 0) (r 1) height t (cacheTxsSize B.txs.val n) room
          B.txs.val bs B.txs.val ms es zs vs coins)) := by
  have pool := ready.pool (l := [(r 3 + 64#64, 4)]) (hs := ms ++ es ++ zs ++ (boxCells bs ++ vs))
    able (fun s mem q one => by
      rcases List.mem_cons.mp one with rfl | one
      · exact beside s mem _ (List.mem_singleton_self _)
      · obtain rfl := List.mem_singleton.mp one
        exact word s mem) (n := 72) (by omega) rfl
  have heldWord := ready.shown _ (List.mem_cons_self ..)
  have framed := ready.frame (n := 72) (by omega)
  have ready' := ready.known (l := [(r 3 + 64#64, 4)])
    (hs := ms ++ es ++ zs ++ (boxCells bs ++ vs))
  have offs : Away (r 4 + 8#64, 24) [(r 0 + 88#64, 8)] := fun q one =>
    ready'.separate.1 q (List.mem_append_left _ one)
  clear ready able beside
  have shown : Shown (reads G.p) 8 _ := block.shown
  have rows := block.txs
  have runtime := lib.runtime
  obtain ⟨sigs, scripts, merkle, sizes, coinImage⟩ := code
  xgo_start 64
  replace now := now.widen (hs := ms ++ es ++ zs ++ (boxCells bs ++ vs))
  simp only [subLiteral, List.cons_append, List.nil_append] at pool now
  xgo_run
  xgo_keep pool leads_blockTransactions (b := B) with q heap ⟨list, count, -⟩
  xgo_run 69
  have stores : Changes [(r 4 + 18446744073709551544#64, 72)] heap (Btcd.RiscV.storeLE 8
      (Btcd.RiscV.storeLE 8 heap (r 4 + 18446744073709551600#64) (S.data (r 3 + 72#64)))
      (r 4 + 18446744073709551592#64) (BitVec.ofNat 64 B.txs.val.length)) := by region
  have slots : CacheConnectSlots r B.txs.val.length (S.data (r 3 + 72#64)) (Btcd.RiscV.storeLE 8
      (Btcd.RiscV.storeLE 8 heap (r 4 + 18446744073709551600#64) (S.data (r 3 + 72#64)))
      (r 4 + 18446744073709551592#64) (BitVec.ofNat 64 B.txs.val.length)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [readMemory]
  replace now := now.stores (stores.mono (by simp))
  have same := pool.same (by region) stores
  replace same := fun s mem => same_trans (bytes s mem) (same s mem)
  replace pool := pool.stores now.able (stores.mono (by simp))
  generalize at_last : Btcd.RiscV.storeLE 8 (Btcd.RiscV.storeLE 8 heap
    (r 4 + 18446744073709551600#64) (S.data (r 3 + 72#64)))
    (r 4 + 18446744073709551592#64) (BitVec.ofNat 64 B.txs.val.length) = last at *
  have all := now.with_pool pool
  have inner : Covered (cacheConnectWrites (r 4) (r 0) ++ (ms ++ es ++ zs ++ (boxCells bs ++ vs)))
      (cacheConnectWrites (r 4) (r 0) ++ (ms ++ es ++ zs ++ (boxCells bs ++ vs))) :=
    fun s mem => ⟨s, mem, .refl⟩
  have use : Covered (cacheConnectHolds (r 4) (r 0) ++ (ms ++ es ++ zs ++ (boxCells bs ++ vs)))
      ([(r 4 + 18446744073709551544#64, 72), (r 4 + 8#64, 24), (r 0 + 88#64, 8), (r 4, 8),
        (r 3 + 64#64, 4)] ++ (ms ++ es ++ zs ++ (boxCells bs ++ vs))) := fun s mem => by
    refine ⟨s, ?_, .refl⟩
    rcases List.mem_append.mp mem with mem | mem
    · exact List.mem_append_left _ (List.mem_append_left [(r 3 + 64#64, 4)] mem)
    · exact List.mem_append_right _ mem
  have restart := all.keep (K := []) (fun _ mem => nomatch mem) inner use
    (fun _ _ _ mem => nomatch mem)
  have wordFrame : Apart (r 4 + 18446744073709551544#64, 72) (r 3 + 64#64, 4) :=
      fun x one two => by
    refine framed (r 3 + 64#64, 4) (List.mem_append_right _ (.tail _ (.head _))) x ?_ two
    simpa only [subLiteral] using one
  have wordApart : ∀ s ∈ [(r 4 + 8#64, 24), (r 0 + 88#64, 8)] ++
      (ms ++ es ++ zs ++ (boxCells bs ++ vs)), Apart s (r 3 + 64#64, 4) := fun s mem => by
    rcases List.mem_append.mp mem with mem | mem
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact ready'.separate.1 _ (List.mem_append_right _ List.mem_cons_self)
      obtain rfl := List.mem_singleton.mp mem
      exact ready'.separate.2.1 _ (List.mem_append_right _ List.mem_cons_self)
    · exact word s mem
  have clear' : ∀ s ∈ cacheConnectWrites (r 4) (r 0) ++ (ms ++ es ++ zs ++ (boxCells bs ++ vs)),
      Apart s (r 3 + 64#64, 4) := fun s mem => by
    rcases List.mem_append.mp mem with mem | mem
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact wordFrame
      · exact wordApart s (List.mem_append_left _ mem)
    · exact word s mem
  have value' : readLE last (r 3 + 64#64) 4 = BitVec.ofNat 64 height :=
    (read_agree fun x hit => now.kept x (heldWord x hit) (outside_iff.mpr fun q one other =>
      wordApart q one x other hit)).trans value
  have back' : readLE last (r 4) 8 = readLE m (r 4) 8 := by
    simp only [← at_last, readMemory]
  have saved5 : readLE last (r 4 + 18446744073709551608#64) 8 = r 5 := by
    simp only [← at_last, readMemory]
  have still' := now.world.still
  have fill := leads_cacheConnectEach (u := r) (d := S.data (r 3 + 72#64)) (S₀ := S) (W := W)
    (base := base) (room := room) (zs := zs) (bs := bs) (txs := B.txs.val) (height := height)
    (g₀ := g) (start := m) (fs := fs) rt errors tokens blocks msg lib fetch table deeper outType
    spentType
    type byte gl types types' rows at_bs small few low db shown
    (ready'.known (l := []) (hs := [(r 3 + 64#64, 4)])) frame args total
    (fun v mem => away v (List.mem_append_left [(r 4, 8), (r 3 + 64#64, 4)] mem)) offs
    B.txs.val.length 0 (S.keep last []) (extends_keep still')
  refine Leads.mono (fill _ _ last ms es vs f t n coins (by omega)
    ⟨sigs, scripts, merkle, sizes, coinImage⟩ cache ?at_mid restart
    (fun s mem q one => pool.away s mem q (List.mem_append_left [(r 3 + 64#64, 4)] one)) far far'
    ((extends_keep still').coins (coins'.same lib.toCoinMapRules
      (fun s mem => same s (by simp [mem])) fun s mem => same s (by simp [mem])))
    ((extends_keep still').ids (ids.same fun s mem => same s (List.mem_append_right _ mem)))
    ((extends_keep still').spentAt (spent.same fun s mem => same s (by simp [mem])))
    (heldWord.grown now.live) value' clear' ?slots ?r0 ?r1 ?r3 ?linked) fun state done => ?_
  case at_mid => xgo_midway
  case slots => exact slots
  case r0 => simp only [↓readPut]
  case r1 => simp only [↓readPut]
  case r3 => simp only [↓readPut]
  case linked => rw [back']; exact ready'.link
  rw [List.drop_zero] at done
  refine leave_onward all inner back' done fun result => ?_
  obtain ⟨t', taken, ok, ms', es', f', vs', ws, run, iff, held, spent', ids', new, new', new'',
    fzs, fboxes, aw, zb, ww⟩ := result
  rw [keep_keep, List.nil_append] at held spent' ids'
  exact ⟨t', taken, ok, ms', es', f', vs', ws, run, iff, held, spent', ids',
    fun s h => fresh_before (new s h) now.live, fun s h => fresh_before (new' s h) now.live,
    fun s h => fresh_before (new'' s h) now.live, fun s h => fresh_before (fzs s h) now.live,
    fun s h => fresh_before (fboxes s h) now.live, aw, zb, ww⟩

end BtcLean.Impl.ISA.X86.Chain
