import BtcLean.Impl.ISA.RV64.Chain.BtcdCacheConnectTx
import BtcLean.Impl.ISA.X86.Chain.BtcdCacheSpendAll
import BtcLean.Impl.ISA.X86.Chain.CoinCode

/-!
  # Connecting a transaction to btcd's coin cache on x86-64

  `connectTransaction` spends the inputs of a transaction with `addTxIns` and then adds its
  outputs with `addTxOuts`. It stops if a coin is missing.

  Checked claims:
  * `leads_cacheConnectTx`: what `(*utxoCache).connectTransaction` does to the cache, the spent
    coins and the ids of the transactions.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64.Go (Able Activation BoxAt CoinMapView CoinsAt Constant Extends Fresh
  Given IdsAt Lasting Now Pool SpentAt World boxCells extends_keep keep_keep)
open BtcLean.Impl.ISA.RV64.Chain (fresh_after fresh_apart fresh_before height_stored)
open BtcLean.Impl.ISA.RV64.Wide (Keeps Frozen)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {W : CoinMapView} {r : Nat → Word} {m m' : Memory}
  {f : List (BitVec 8) → Option Word} {t : CoinTable} {n D E depth k room height : Nat}
  {sp v b h : Word} {ms es zs vs w l new : List (Word × Nat)} {bs : List Word} {txs : List Tx}
  {tx : Tx} {i : Nat} {base : OutPoint → Option Coin} {cost : Nat → Nat} {A : Activation}
  {post : State → Prop} {coins : List Coin} {g : Flags} {fs : Word}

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
    (q 0 = 0#64 ↔ all = true) ∧
    CoinsAt G.base (S.keep heap ws) W heap (v + 24#64) ms' es' f'
      (if all then t'.putAll ⟨height, decide tx.Coinbase⟩ tx.body.creates else t') N ∧
    SpentAt G.base (S.keep heap ws) heap h zs (coins ++ taken) room ∧
    IdsAt G.base (S.keep heap ws) heap bs vs' txs ∧
    (∀ s ∈ ms', Fresh G.base start heap ms s) ∧ (∀ s ∈ es', Fresh G.base start heap es s) ∧
    (∀ s ∈ ws, Fresh G.base start heap [] s) ∧ (∀ s ∈ zs, Fresh G.base start heap zs s) ∧
    (∀ s ∈ boxCells bs ++ vs', Fresh G.base start heap (boxCells bs ++ vs) s) ∧
    (∀ s ∈ ms' ++ es' ++ ws, Away s (zs ++ (boxCells bs ++ vs'))) ∧
    (∀ s ∈ zs, Away s (boxCells bs ++ vs')) ∧ ∀ s ∈ ws, Away s (ms' ++ es')

/-- The second pool has the same ranges in another order. -/
private theorem mem_regroup {α : Type} (frames : List α) {a b c d w : List α} {x : α}
    (mem : x ∈ frames ++ (a ++ b ++ c ++ d)) : x ∈ frames ++ (a ++ b ++ d ++ w) ++ c := by
  simp only [List.mem_append] at mem ⊢
  tauto

/-- A range of the second pool is in one of the pools after the first call. -/
private theorem mem_pooled {α : Type} {a b c d w : List α} {x : α} (mem : x ∈ a ++ b ++ c ++ d) :
    x ∈ a ++ b ++ d ++ w ∨ x ∈ c := by
  simp only [List.mem_append] at mem ⊢
  tauto

/-- A call of `addTxIns`. The ranges `ks` stay as they are. -/
private theorem leads_callSpendIns {ks : List (Word × Nat)} (rt : Runtime G)
    (errors : ErrorLibrary G) (lib : MapSliceLibrary G W D)
    (fetch : FetchLibrary G W E base cost) (blocks : BlockLibrary G) (gl : Globals G S)
    (type : Constant S btcdAMD64OutPointTypeBase btcdAMD64OutPointType)
    (spentType : Constant S btcdAMD64SpentOutTypeBase btcdAMD64SpentOutType)
    (cache : Linked G.p BtcdCacheAMD64.image m')
    (now : Now G.base S A sp depth w l new k m)
    (pool : Pool G.base S A sp l (ms ++ es ++ zs) m)
    (other : Pool G.base S A sp l ks m) (apartK : ∀ s ∈ ms ++ es ++ zs, Away s ks)
    (far : ∀ s ∈ ms ++ es, Away s zs)
    (table : CoinsAt G.base S W m' (v + 24#64) ms es f t n) (box : BoxAt G.base S b tx)
    (few : tx.body.inputs.val.length < 2 ^ 31)
    (spent : SpentAt G.base S m' h zs coins (room + (spentBy tx).length))
    (stores : Changes w m m') (link : Canonical (readLE m' sp 8)) (high : sp.toNat + 8 ≤ G.top)
    (clear : Away (sp, 8) [(sp + 8#64, 24), (v + 88#64, 8)]) (forward : Forward r)
    (low_zero : r 46 = 0#64) (high_zero : r 47 = 0#64) (top : r 4 = sp) (thread : r 14 = G.thread)
    (at0 : r 0 = v) (at3 : r 3 = b) (at1 : r 1 = h) (deep : max D E + 288 ≤ depth)
    (sub : Covered [(sp + 8#64, 24), (v + 88#64, 8)] w)
    (use : Covered [(sp + 8#64, 24), (v + 88#64, 8)] l) (inner : Covered w l)
    (own' : Covered [(sp, 8)] l)
    (cheap : cacheSpendsCost G cost tx.body.inputs.val.length
      (n + tx.body.inputs.val.length) ≤ k)
    (args : Owned (reads G.p) (writes G.p) 8 (sp + 8#64, 24))
    (total : Owned (reads G.p) (writes G.p) 8 (v + 88#64, 8))
    (db : Shown (reads G.p) 8 (v, 8)) (off : Away (sp + 8#64, 24) [(v + 88#64, 8)])
    (next : ∀ q g' heap, q 4 = r 4 + 8#64 → Keeps savedGo q r → Forward q →
      Now G.base S A sp depth w l new k m' →
      Now G.base S A sp depth w l new (k - cacheSpendsCost G cost tx.body.inputs.val.length
        (n + tx.body.inputs.val.length)) heap → Still S.I S.start heap →
      Spares l [(sp + 8#64, 24), (v + 88#64, 8)] m' heap →
      (∀ hs', (∀ s ∈ hs', Fresh G.base m' heap (ms ++ es ++ zs) s) → Pool G.base S A sp l hs' heap ∧
          (∀ s ∈ hs', Away s ks) ∧ ∀ s ∈ hs', Fresh G.base A.mem heap (ms ++ es ++ zs) s) ∧
        Pool G.base S A sp l ks heap ∧ (∀ s ∈ ks, Same s m heap) ∧
        (∀ x, G.heap.live A.mem x → G.heap.live m' x) ∧ World G.base S m' ∧
        CacheSpentAll G S W base m' v h t (n + tx.body.inputs.val.length) room
          (if tx.Coinbase then [] else tx.body.spends) ms es zs coins q heap →
      Frozen (user G.p) m' heap → Leads G.p G.lib ⟨readLE m' (r 4) 8, q, g', heap, fs⟩ post) :
    Leads G.p G.lib ⟨btcdAMD64CacheSpendAllBase, r, g, m', fs⟩ post := by
  subst top at0 at3 at1
  have ready := ready_pool now (qs := []) pool stores link high clear forward low_zero high_zero
    rfl thread sub use (fun _ mem => nomatch mem) deep cheap
    ⟨by simpa using off, away_nil, trivial⟩
  have wide : Covered [(r 4, 8)] l := own'
  refine leads_renew (rs := [(r 4 + 8#64, 24), (r 0 + 88#64, 8)]) now pool other apartK
    (leads_cacheSpendAll rt errors lib fetch blocks gl type spentType cache ready pool.able
      (pool.less wide).away far args total db table box few spent)
    stores rfl sub use inner cheap
    fun q g heap top same forward was after still spares result frozen => ?_
  obtain ⟨renew, others, bytes, out⟩ := result
  exact next q g heap top same forward was after still spares
    ⟨renew, others, bytes, was.live, was.world, out⟩ frozen

/-- A call of `addTxOuts`. The ranges of the spent coins stay as they are. -/
private theorem leads_callAddOuts (rt : Runtime G) (tokens : TokenLibrary G)
    (blocks : BlockLibrary G) (msg : MessageLibrary G) (lib : MapSliceLibrary G W D)
    (table : OpcodeRecords G S) (deeper : G.deep + 400 ≤ D)
    (type : Constant S btcdAMD64CoinEntryTypeBase btcdAMD64CoinEntryType)
    (byte : Constant S btcdAMD64ByteTypeBase btcdAMD64ByteType) (gl : Globals G S)
    (types : BtcdTypes S) (types' : MerkleTypes S) (code : CoinCode G m')
    (cache : Linked G.p BtcdCacheAMD64.image m')
    (now : Now G.base S A sp depth w l new k m)
    (pool : Pool G.base S A sp l (ms ++ es ++ (boxCells bs ++ vs)) m)
    (other : Pool G.base S A sp l zs m)
    (apartK : ∀ s ∈ ms ++ es ++ (boxCells bs ++ vs), Away s zs)
    (far : ∀ s ∈ ms ++ es, Away s (boxCells bs ++ vs))
    (coins' : CoinsAt G.base S W m' (v + 24#64) ms es f t n) (ids : IdsAt G.base S m' bs vs txs)
    (one : bs[i]? = some b) (two : txs[i]? = some tx) (small : tx.strippedSize < 2 ^ 31)
    (few : tx.body.outputs.val.length < 2 ^ 31)
    (short : ∀ o ∈ tx.body.outputs.val, o.scriptPubKey.code.val.length < 2 ^ 31)
    (low : height < 2 ^ 31) (stores : Changes w m m') (link : Canonical (readLE m' sp 8))
    (high : sp.toNat + 8 ≤ G.top)
    (clear : Away (sp, 8) [(sp + 8#64, 24), (v + 88#64, 8)]) (forward : Forward r)
    (low_zero : r 46 = 0#64) (high_zero : r 47 = 0#64) (top : r 4 = sp) (thread : r 14 = G.thread)
    (at0 : r 0 = v) (at3 : r 3 = b) (at1 : r 1 = BitVec.ofNat 64 height)
    (deep : D + 240 ≤ depth) (sub : Covered [(sp + 8#64, 24), (v + 88#64, 8)] w)
    (use : Covered [(sp + 8#64, 24), (v + 88#64, 8)] l) (inner : Covered w l)
    (own' : Covered [(sp, 8)] l)
    (cheap : idCost G tx + cacheAllCost G W tx.body.outputs.val
      (n + tx.body.outputs.val.length) ≤ k)
    (args : Owned (reads G.p) (writes G.p) 8 (sp + 8#64, 24))
    (total : Owned (reads G.p) (writes G.p) 8 (v + 88#64, 8))
    (off : Away (sp + 8#64, 24) [(v + 88#64, 8)])
    (next : ∀ q g' heap, q 4 = r 4 + 8#64 → Keeps savedGo q r → Forward q →
      Now G.base S A sp depth w l new k m' →
      Now G.base S A sp depth w l new (k - (idCost G tx + cacheAllCost G W tx.body.outputs.val
        (n + tx.body.outputs.val.length))) heap → Still S.I S.start heap →
      Spares l [(sp + 8#64, 24), (v + 88#64, 8)] m' heap →
      (∀ hs', (∀ s ∈ hs', Fresh G.base m' heap (ms ++ es ++ (boxCells bs ++ vs)) s) →
          Pool G.base S A sp l hs' heap ∧ (∀ s ∈ hs', Away s zs) ∧
            ∀ s ∈ hs', Fresh G.base A.mem heap (ms ++ es ++ (boxCells bs ++ vs)) s) ∧
        Pool G.base S A sp l zs heap ∧ (∀ s ∈ zs, Same s m heap) ∧
        (∀ x, G.heap.live A.mem x → G.heap.live m' x) ∧ World G.base S m' ∧
        (q 0 = 0#64 ∧ q 3 = 0#64 ∧ ∃ ms' es' f' vs' ws,
          CoinsAt G.base (S.keep heap ws) W heap (v + 24#64) ms' es' f'
            (t.putAll ⟨height, decide tx.Coinbase⟩ tx.body.creates)
            (n + tx.body.outputs.val.length) ∧
          IdsAt G.base (S.keep heap ws) heap bs vs' txs ∧
          (∀ s ∈ ms', Fresh G.base m' heap ms s) ∧ (∀ s ∈ es', Fresh G.base m' heap es s) ∧
          (∀ s ∈ ws, Fresh G.base m' heap [] s) ∧
          (∀ s ∈ ms' ++ es' ++ ws, Away s (boxCells bs ++ vs')) ∧
          (∀ s ∈ boxCells bs ++ vs', Fresh G.base m' heap (boxCells bs ++ vs) s) ∧
          ∀ s ∈ ws, Away s (ms' ++ es')) →
      Frozen (user G.p) m' heap → Leads G.p G.lib ⟨readLE m' (r 4) 8, q, g', heap, fs⟩ post) :
    Leads G.p G.lib ⟨btcdAMD64CacheAddAllBase, r, g, m', fs⟩ post := by
  subst top at0 at3
  have ready := ready_pool now (qs := []) pool stores link high clear forward low_zero high_zero
    rfl thread sub use (fun _ mem => nomatch mem) deep cheap
    ⟨by simpa using off, away_nil, trivial⟩
  have wide : Covered [(r 4, 8)] l := own'
  refine leads_renew (rs := [(r 4 + 8#64, 24), (r 0 + 88#64, 8)]) now pool other apartK
    (leads_cacheAddAll (height := height) rt tokens blocks msg lib table deeper type byte gl
      types types' code.sigs code.scripts code.merkle code.sizes cache ready pool.able
      (pool.less wide).away far args total coins' ids one two small few short at1 low)
    stores rfl sub use inner cheap
    fun q g heap top same forward was after still spares result frozen => ?_
  obtain ⟨renew, others, bytes, out⟩ := result
  exact next q g heap top same forward was after still spares
    ⟨renew, others, bytes, was.live, was.world, out⟩ frozen

set_option maxRecDepth 65536 in
/-- The cache is at RAX, the btcutil.Tx is at RBX, ECX has the height and RDI is the header of
the spent coins. -/
theorem leads_cacheConnectTx (rt : Runtime G) (errors : ErrorLibrary G) (tokens : TokenLibrary G)
    (blocks : BlockLibrary G) (msg : MessageLibrary G) (lib : MapSliceLibrary G W D)
    (fetch : FetchLibrary G W E base cost) (table : OpcodeRecords G S)
    (deeper : G.deep + 400 ≤ D)
    (outType : Constant S btcdAMD64OutPointTypeBase btcdAMD64OutPointType)
    (spentType : Constant S btcdAMD64SpentOutTypeBase btcdAMD64SpentOutType)
    (type : Constant S btcdAMD64CoinEntryTypeBase btcdAMD64CoinEntryType)
    (byte : Constant S btcdAMD64ByteTypeBase btcdAMD64ByteType) (gl : Globals G S)
    (types : BtcdTypes S) (types' : MerkleTypes S) (code : CoinCode G m)
    (cache : Linked G.p BtcdCacheAMD64.image m)
    (ready : Ready G S r m [(r 4 + 8#64, 24), (r 0 + 88#64, 8)]
      (ms ++ es ++ zs ++ (boxCells bs ++ vs)) (max D E + 328) (cacheTxCost G W cost tx n))
    (able : ∀ s ∈ ms ++ es ++ zs ++ (boxCells bs ++ vs), Able G.base S s)
    (beside : ∀ s ∈ ms ++ es ++ zs ++ (boxCells bs ++ vs), Away s [(r 4, 8)])
    (far : ∀ s ∈ ms ++ es, Away s (zs ++ (boxCells bs ++ vs)))
    (far' : ∀ s ∈ zs, Away s (boxCells bs ++ vs))
    (args : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 24))
    (total : Owned (reads G.p) (writes G.p) 8 (r 0 + 88#64, 8))
    (db : Shown (reads G.p) 8 (r 0, 8))
    (coins' : CoinsAt G.base S W m (r 0 + 24#64) ms es f t n) (ids : IdsAt G.base S m bs vs txs)
    (one : bs[i]? = some (r 3)) (two : txs[i]? = some tx) (small : tx.strippedSize < 2 ^ 31)
    (many : tx.body.inputs.val.length < 2 ^ 31) (few : tx.body.outputs.val.length < 2 ^ 31)
    (short : ∀ o ∈ tx.body.outputs.val, o.scriptPubKey.code.val.length < 2 ^ 31)
    (at_ : r 1 = BitVec.ofNat 64 height) (low : height < 2 ^ 31)
    (spent : SpentAt G.base S m (r 7) zs coins (room + (spentBy tx).length)) :
    Leads G.p G.lib ⟨btcdAMD64CacheConnectBase, r, g, m, fs⟩
      (Returned G ⟨btcdAMD64CacheConnectBase, r, g, m, fs⟩
        ([(r 4 + 8#64, 24), (r 0 + 88#64, 8)] ++ (ms ++ es ++ zs ++ (boxCells bs ++ vs)))
        (cacheTxCost G W cost tx n)
        (CacheConnected G S W base m (r 0) (r 7) height t
          (n + tx.body.inputs.val.length + tx.body.outputs.val.length) room tx bs txs ms es zs vs
          coins)) := by
  have pool := ready.pool (l := []) (hs := ms ++ es ++ zs ++ (boxCells bs ++ vs)) able beside
    (n := 40) (by omega) rfl
  have ready' := ready.known (l := []) (hs := ms ++ es ++ zs ++ (boxCells bs ++ vs))
  have apart : Apart (r 4 + 8#64, 24) (r 0 + 88#64, 8) :=
    ready'.separate.1 _ (List.mem_append_left _ List.mem_cons_self)
  clear ready able beside
  have box := ids.box one two
  have runtime := lib.runtime
  obtain ⟨sigs, scripts, merkle, sizes, coinImage⟩ := code
  xgo_start 32
  replace now := now.widen (hs := ms ++ es ++ zs ++ (boxCells bs ++ vs))
  simp only [subLiteral, List.cons_append, List.nil_append] at pool now
  xgo_run
  generalize at_mid : Btcd.RiscV.storeLE 8 _ (r 4 + 18446744073709551576#64) 8118021#64 = mid
    at *
  have stores : Changes [(r 4 + 18446744073709551576#64, 40), (r 4 + 8#64, 24),
      (r 0 + 88#64, 8)] m mid := by
    rw [← at_mid]; region
  have kept := pool.same (by region) stores
  have link' : readLE mid (r 4 + 18446744073709551576#64) 8 = 8118021#64 := by
    rw [← at_mid]; simp only [readMemory]
  have saved5 : readLE mid (r 4 + 18446744073709551608#64) 8 = r 5 := by
    rw [← at_mid]; simp only [readMemory]
  have back : readLE mid (r 4) 8 = readLE m (r 4) 8 := by
    rw [← at_mid]; simp only [readMemory]
  have saved : readLE mid (r 4 + 8#64) 8 = r 0 := by rw [← at_mid]; simp only [readMemory]
  have saved' : readLE mid (r 4 + 16#64) 8 = r 3 := by rw [← at_mid]; simp only [readMemory]
  have level : readLE mid (r 4 + 24#64) 4 = BitVec.ofNat 64 height := by
    rw [← at_mid]
    simp only [readMemory]
    have stored := height_stored low
    simp only [BitVec.ushiftRight_zero] at stored ⊢
    rw [stored, stored]
  have apartFrame : Apart (r 4 + 18446744073709551576#64, 40) (r 0 + 88#64, 8) :=
    away _ (.tail _ (.head _))
  have spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 18446744073709551584#64, 24) := by
    region
  have sep : Apart (r 4 + 18446744073709551584#64, 24) (r 0 + 88#64, 8) :=
    apart_parts apartFrame (by region) .refl
  have code' : CoinCode G mid := ⟨sigs, scripts, merkle, sizes, coinImage⟩
  have now₁ := now
  refine leads_callSpendIns (v := r 0) (b := r 3) (h := r 7) (n := n) (f := f) (t := t)
    (coins := coins) (room := room) (ms := ms) (es := es) (zs := zs) (ks := boxCells bs ++ vs)
    (tx := tx) (m' := mid) (sp := r 4 + 18446744073709551576#64) rt errors lib fetch blocks gl
    outType spentType cache now pool.split.1 pool.split.2 ?apartK ?far ?table box many ?spent
    stores ?link below ?clear ?forward ?low_zero ?high_zero ?top ?thread ?at0 ?at3 ?at1 ?deep
    ?sub ?use ?inner ?own' ?cheap ?args total db ?off ?next
  case args => simpa only [BitVec.add_assoc, addLiterals] using spill
  case off =>
    simp only [BitVec.add_assoc, addLiterals]
    intro q one
    obtain rfl := List.mem_singleton.mp one
    exact sep
  case link => rw [link']; unfold Canonical; decide
  case forward =>
    change (_ : Word).getLsbD 0 = false
    simp only [↓readPut]
    exact forward
  case low_zero => simp only [↓readPut]
  case high_zero => simp only [↓readPut]
  case top => simp only [↓readPut]
  case thread => simp only [↓readPut]
  case at0 => simp only [↓readPut]
  case at3 => simp only [↓readPut]
  case at1 => simp only [↓readPut]
  case deep => exact le_rfl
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
    clear pool spent
    xgo_next q' heap' ⟨renew, other, same, mid_live, mid_world, out⟩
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
    have ids' : IdsAt G.base (S.keep heap' ws) heap' bs vs txs :=
      (extends_keep still).ids (ids.same same)
    have keep (s r' : Word × Nat)
        (mem : r' ∈ [(r 4 + 18446744073709551576#64, 40), (r 4 + 8#64, 24), (r 0 + 88#64, 8),
          (r 4, 8)])
        (part : Part s r') (one : Apart s (r 4 + 18446744073709551584#64, 24))
        (two : Apart r' (r 0 + 88#64, 8)) : Same s mid heap' := fun x hit =>
      spares r' mem x (part x hit) (outside_iff.mpr fun q among other => by
        rcases List.mem_cons.mp among with rfl | among
        · exact one x hit (by simpa only [BitVec.add_assoc, addLiterals] using other)
        · obtain rfl := List.mem_singleton.mp among
          exact two x (part x hit) other)
    have apartLink : Apart (r 4, 8) (r 0 + 88#64, 8) := clear _ (.tail _ (.head _))
    have back' : readLE heap' (r 4) 8 = readLE m (r 4) 8 :=
      ((keep (r 4, 8) (r 4, 8) (by simp) .refl (by region) apartLink).read (by region)).trans back
    have saved5' : readLE heap' (r 4 + 18446744073709551608#64) 8 = r 5 :=
      ((keep (r 4 + 18446744073709551608#64, 8) _ (.head _) (by region) (by region)
        apartFrame).read (by region)).trans saved5
    have cacheSlot : readLE heap' (r 4 + 8#64) 8 = r 0 :=
      ((keep (r 4 + 8#64, 8) (r 4 + 8#64, 24) (by simp) (by region) (by region)
        apart).read (by region)).trans saved
    have txSlot : readLE heap' (r 4 + 16#64) 8 = r 3 :=
      ((keep (r 4 + 16#64, 8) (r 4 + 8#64, 24) (by simp) (by region) (by region)
        apart).read (by region)).trans saved'
    have levelSlot : readLE heap' (r 4 + 24#64) 4 = BitVec.ofNat 64 height :=
      ((keep (r 4 + 24#64, 4) (r 4 + 8#64, 24) (by simp) (by region) (by region)
        apart).read (by region)).trans level
    have zsApart : ∀ s ∈ zs, Away s (boxCells bs ++ vs) := fun s mem =>
      away_ks s (List.mem_append_left _ (List.mem_append_right _ mem))
    cases all with
    | false =>
      have failed : q' 0 ≠ 0#64 := fun h => Bool.false_ne_true (iff.mp h)
      xgo_run
      rw [ite_eq_right failed]
      xgo_run
      have full := now
      replace now := now.less (w' := []) (l' := []) (n' := []) (d := max D E + 288)
        (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h) le_rfl le_rfl
      xgo_return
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
          simp only [List.mem_append] at mem ⊢
          tauto
        rcases List.mem_append.mp one with one | one
        · exact away_zs s mem q one
        · exact away_ks s among q one
    | true =>
      have zero : q' 0 = 0#64 := iff.mpr rfl
      have lasting : ∀ s ∈ ws, Lasting G.base heap' s := fun s h =>
        (fr_ws s h).lasting mid_world (fun _ mem => nomatch mem)
      have budget : cacheTxCost G W cost tx n - cacheSpendsCost G cost
          tx.body.inputs.val.length (n + tx.body.inputs.val.length) =
          idCost G tx + cacheAllCost G W tx.body.outputs.val
            (n + tx.body.inputs.val.length + tx.body.outputs.val.length) :=
        Nat.add_sub_cancel_left _ _
      rw [budget] at now
      have all0 := (now.with_pool pool').with_pool other
      have first_live := now.live
      have inner : Covered ([(r 4 + 18446744073709551576#64, 40), (r 4 + 8#64, 24),
          (r 0 + 88#64, 8)] ++ (ms' ++ es' ++ (boxCells bs ++ vs) ++ zs))
          ([(r 4 + 18446744073709551576#64, 40), (r 4 + 8#64, 24), (r 0 + 88#64, 8)] ++
            (ms' ++ es' ++ zs ++ ws) ++ (boxCells bs ++ vs)) := fun s mem =>
        ⟨s, mem_regroup _ mem, .refl⟩
      have inner' : Covered ([(r 4 + 18446744073709551576#64, 40), (r 4 + 8#64, 24),
          (r 0 + 88#64, 8), (r 4, 8)] ++ (ms' ++ es' ++ (boxCells bs ++ vs) ++ zs))
          ([(r 4 + 18446744073709551576#64, 40), (r 4 + 8#64, 24), (r 0 + 88#64, 8), (r 4, 8)] ++
            (ms' ++ es' ++ zs ++ ws) ++ (boxCells bs ++ vs)) := fun s mem =>
        ⟨s, mem_regroup _ mem, .refl⟩
      have apart_new : ∀ s ∈ [(r 4 + 18446744073709551576#64, 40), (r 4 + 8#64, 24),
          (r 0 + 88#64, 8)] ++ (ms' ++ es' ++ (boxCells bs ++ vs) ++ zs), Away s ws :=
        fun s mem v' one => by
          rcases List.mem_append.mp mem with mem | mem
          · have held : s ∈ [(r 4 + 18446744073709551576#64, 40), (r 4 + 8#64, 24),
                (r 0 + 88#64, 8), (r 4, 8)] := List.mem_append_left [(r 4, 8)] mem
            exact fresh_apart (fr_ws v' one)
              (fun x hit => mid_live x (now₁.held s held x hit).live) away_nil
          have inMaps : s ∈ ms' ++ es' → Apart s v' := fun h => (ws_away v' one s h).symm
          rcases List.mem_append.mp mem with mem | mem
          swap
          · exact (away_zs v' (List.mem_append_right _ one) s mem).symm
          rcases List.mem_append.mp mem with mem | mem
          · exact inMaps mem
          · exact (away_ks v' (List.mem_append_right _ one) s mem).symm
      have onward := all0.keep (K := ws) lasting inner inner' apart_new
      have both := onward.pool (hs := ms' ++ es' ++ (boxCells bs ++ vs) ++ zs)
        (w := [(r 4 + 18446744073709551576#64, 40), (r 4 + 8#64, 24), (r 0 + 88#64, 8)])
        fun s mem q one => by
          rcases mem_pooled (w := ws) mem with h | h
          · exact pool'.away s h q one
          · exact other.away s h q one
      have ext : Extends S (S.keep heap' ws) := extends_keep still
      refine Leads.mono (?body : Leads G.p G.lib _
        (Returned G ⟨btcdAMD64CacheConnectBase, r, g, heap', fs⟩
          ([(r 4 + 18446744073709551576#64, 40), (r 4 + 8#64, 24), (r 0 + 88#64, 8)] ++
            (ms' ++ es' ++ (boxCells bs ++ vs) ++ zs))
          (idCost G tx + cacheAllCost G W tx.body.outputs.val
            (n + tx.body.inputs.val.length + tx.body.outputs.val.length))
          fun q last => q 0 = 0#64 ∧ ∃ ms'' es'' f'' vs' ws',
            CoinsAt G.base ((S.keep heap' ws).keep last ws') W last (r 0 + 24#64) ms'' es'' f''
              (t'.putAll ⟨height, decide tx.Coinbase⟩ tx.body.creates)
              (n + tx.body.inputs.val.length + tx.body.outputs.val.length) ∧
            IdsAt G.base ((S.keep heap' ws).keep last ws') last bs vs' txs ∧
            (∀ s ∈ ms'', Fresh G.base heap' last ms' s) ∧
            (∀ s ∈ es'', Fresh G.base heap' last es' s) ∧
            (∀ s ∈ ws', Fresh G.base heap' last [] s) ∧
            (∀ s ∈ ms'' ++ es'' ++ ws', Away s (boxCells bs ++ vs')) ∧
            (∀ s ∈ boxCells bs ++ vs', Fresh G.base heap' last (boxCells bs ++ vs) s) ∧
            (∀ s ∈ ws', Away s (ms'' ++ es'')) ∧
            (∀ s ∈ ms'' ++ es'' ++ ws' ++ (boxCells bs ++ vs'), Away s zs) ∧
            (∀ s ∈ zs, Same s heap' last) ∧
            Still (S.keep heap' ws).I (S.keep heap' ws).start last))
        fun state done => leave_onward all0 inner back' done fun result => ?result
      case result =>
        obtain ⟨zero', ms'', es'', f'', vs', ws', coins2, ids2, fr_ms2, fr_es2, fr_ws2, away2,
          fr_boxes, ws2_away, away_zs2, same2, still2⟩ := result
        have alive := done.live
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
      case body =>
        xgo_run
        generalize at_mid2 : Btcd.RiscV.storeLE 8 heap' (r 4 + 18446744073709551576#64)
          8118053#64 = mid2 at *
        have stores2 : Changes [(r 4 + 18446744073709551576#64, 40), (r 4 + 8#64, 24),
            (r 0 + 88#64, 8)] heap' mid2 := by
          rw [← at_mid2]; region
        have kept2 := both.split.1.same (by region) stores2
        have link2 : readLE mid2 (r 4 + 18446744073709551576#64) 8 = 8118053#64 := by
          rw [← at_mid2]; simp only [readMemory]
        refine leads_callAddOuts (v := r 0) (b := r 3) (height := height) (tx := tx)
          (ms := ms') (es := es') (vs := vs) (bs := bs) (txs := txs) (zs := zs) (f := f')
          (t := t') (n := n + tx.body.inputs.val.length) (i := i) (m' := mid2)
          (sp := r 4 + 18446744073709551576#64) (S := S.keep heap' ws) rt tokens blocks msg lib
          (OpcodeRecords.more table ext) deeper (ext.constant type) (ext.constant byte)
          ?gl ?types ?merkle ?code2 cache onward.drop_pool both.split.1 both.split.2 ?apartK2
          ?far2 ?table2 ?ids2 one two small few short low stores2 ?link2 below ?clear2
          ?forward2 ?low_zero2 ?high_zero2 ?top2 ?thread2 ?at02 ?at32 ?at12 ?deep2 ?sub2 ?use2
          ?inner2 ?own2 ?cheap2 ?args2 total ?off2 ?next2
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
        case code2 => exact ⟨sigs, scripts, merkle, sizes, coinImage⟩
        case apartK2 =>
          intro s mem q one
          rcases List.mem_append.mp mem with mem | mem
          · exact away_zs s (List.mem_append_left _ mem) q one
          · exact (zsApart q one s mem).symm
        case far2 =>
          exact fun s mem => away_ks s (List.mem_append_left _ (List.mem_append_left _ mem))
        case table2 =>
          exact table'.same lib.toCoinMapRules
            (fun s mem => kept2 s (by simp [mem])) fun s mem => kept2 s (by simp [mem])
        case ids2 => exact ids'.same fun s mem => kept2 s (by simp [mem])
        case link2 => rw [link2]; unfold Canonical; decide
        case clear2 => region
        case forward2 =>
          change (_ : Word).getLsbD 0 = false
          simp only [↓readPut]
          assumption
        case low_zero2 =>
          exact (‹Keeps savedGo q' _› 46 (by decide)).trans (by simp only [↓readPut])
        case high_zero2 =>
          exact (‹Keeps savedGo q' _› 47 (by decide)).trans (by simp only [↓readPut])
        case top2 => simp only [↓readPut]
        case thread2 =>
          exact (‹Keeps savedGo q' _› 14 (by decide)).trans (by simp only [↓readPut])
        case at02 => simp only [↓readPut]
        case at32 => simp only [↓readPut]
        case at12 =>
          simp only [↓readPut]
          have stored := height_stored low
          simp only [BitVec.ushiftRight_zero] at stored
          exact stored
        case deep2 => omega
        case cheap2 => exact le_rfl
        case args2 => simpa only [BitVec.add_assoc, addLiterals] using spill
        case off2 =>
          simp only [BitVec.add_assoc, addLiterals]
          intro q one
          obtain rfl := List.mem_singleton.mp one
          exact sep
        case next2 =>
          clear kept2
          xgo_next q'' heap'' ⟨renew2, -, same2, mid_live2, -, zero2, -, ms'', es'', f'', vs', ws',
            coins2, ids2, fr_ms2, fr_es2, fr_ws2, away2, fr_boxes, ws2_away⟩
          have ⟨_, away_zs2, _⟩ := renew2 (ms'' ++ es'' ++ ws' ++ (boxCells bs ++ vs'))
            fun s mem => by
              rcases List.mem_append.mp mem with mem | mem
              · rcases List.mem_append.mp mem with mem | mem
                · rcases List.mem_append.mp mem with mem | mem
                  · exact (fr_ms2 s mem).more (by simp)
                  · exact (fr_es2 s mem).more (by simp)
                · exact (fr_ws2 s mem).more (by simp)
              · exact (fr_boxes s mem).more (by simp)
          have keep2 (s r' : Word × Nat)
              (mem : r' ∈ [(r 4 + 18446744073709551576#64, 40), (r 4 + 8#64, 24),
                (r 0 + 88#64, 8), (r 4, 8)])
              (part : Part s r') (one : Apart s (r 4 + 18446744073709551584#64, 24))
              (two : Apart r' (r 0 + 88#64, 8)) : Same s mid2 heap'' := fun x hit =>
            spares r' mem x (part x hit) (outside_iff.mpr fun q among other => by
              rcases List.mem_cons.mp among with rfl | among
              · exact one x hit (by simpa only [BitVec.add_assoc, addLiterals] using other)
              · obtain rfl := List.mem_singleton.mp among
                exact two x (part x hit) other)
          have back'' : readLE heap'' (r 4) 8 = readLE heap' (r 4) 8 :=
            ((keep2 (r 4, 8) (r 4, 8) (by simp) .refl (by region) apartLink).read
              (by region)).trans (by rw [← at_mid2]; simp only [readMemory])
          have saved5mid : readLE mid2 (r 4 + 18446744073709551608#64) 8 = r 5 := by
            rw [← at_mid2]; simp only [readMemory]
          have saved5'' : readLE heap'' (r 4 + 18446744073709551608#64) 8 = r 5 :=
            ((keep2 (r 4 + 18446744073709551608#64, 8) _ (.head _) (by region) (by region)
              apartFrame).read (by region)).trans saved5mid
          xgo_run
          have now_still := now.world.still
          have full := now
          replace now := now.less (w' := []) (l' := []) (n' := []) (d := max D E + 288)
            (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h) le_rfl le_rfl
          xgo_return
          refine ⟨trivial, ms'', es'', f'', vs', ws', coins2, ids2,
            fun s h => fresh_before (fr_ms2 s h) mid_live2,
            fun s h => fresh_before (fr_es2 s h) mid_live2,
            fun s h => fresh_before (fr_ws2 s h) mid_live2, away2,
            fun s h => fresh_before (fr_boxes s h) mid_live2, ws2_away, away_zs2, same2,
            now_still⟩
        all_goals xgo_side
  all_goals xgo_side

end BtcLean.Impl.ISA.X86.Chain
