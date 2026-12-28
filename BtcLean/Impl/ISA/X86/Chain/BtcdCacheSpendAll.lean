import BtcLean.Chainstate.Apply
import BtcLean.Impl.ISA.RV64.Chain.BtcdCacheSpendAll
import BtcLean.Impl.ISA.RV64.Chain.BtcdCoinConnect
import BtcLean.Impl.ISA.X86.Chain.BtcdCacheAddAll
import BtcLean.Impl.ISA.X86.Chain.BtcdCacheSpend
import BtcLean.Impl.ISA.X86.Chain.Go.Onward

/-!
  # Spending all inputs of a transaction in btcd's coin cache on x86-64

  `addTxIns` calls `addTxIn` for each input, unless the transaction is a coinbase. It stops at
  the first error.

  Checked claims:
  * `leads_cacheSpendEach`: the loop spends the inputs one by one.
  * `leads_cacheSpendAll`: what `(*utxoCache).addTxIns` does to the cache and the spent coins.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64.Go (Able Activation BoxAt CoinMapView CoinsAt Constant Extends Fresh
  Given InputAt Lasting Now Pointers Pool SpentAt SpentSlice World extends_keep extends_more
  keep_keep keyAt key_same same_off same_trans spendKey)
open BtcLean.Impl.ISA.RV64.Chain (coinbase_slots fresh_after fresh_apart fresh_before null_parts
  spentBy_slots)
open BtcLean.Impl.ISA.RV64.Wide (Keeps Frozen)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {W : CoinMapView} {r u : Nat → Word} {m m' start : Memory}
  {f : List (BitVec 8) → Option Word} {t : CoinTable} {n D E depth k room N : Nat}
  {sp v b h : Word} {ms es zs w l new : List (Word × Nat)} {o : OutPoint}
  {base : OutPoint → Option Coin} {cost : Nat → Nat} {A : Activation} {post : State → Prop}
  {coins : List Coin} {g g₀ : Flags} {fs : Word}

/-- Spending `j` inputs in a cache that has at most `N` entries takes at most this much. -/
abbrev cacheSpendsCost (G : Program) (cost : Nat → Nat) (j N : Nat) : Nat :=
  j * (cost N + 3 * G.fee)

/-- What spending the outpoints `os` leaves behind. The cache is at `v`, and `h` is the header of
the spent coins. btcd had the table `t` with the spent coins `coins`. The table has at most `N`
keys behind the call. -/
def CacheSpentAll (G : Program) (S : Given) (W : CoinMapView) (base : OutPoint → Option Coin)
    (start : Memory) (v h : Word) (t : CoinTable) (N room : Nat) (os : List OutPoint)
    (ms es zs : List (Word × Nat)) (coins : List Coin) (q : Nat → Word) (heap : Memory) : Prop :=
  ∃ t' taken all ms' es' f' ws, CoinTable.SpendRun base t os t' taken all ∧
    (q 0 = 0#64 ↔ all = true) ∧
    CoinsAt G.base (S.keep heap ws) W heap (v + 24#64) ms' es' f' t' N ∧
    SpentAt G.base (S.keep heap ws) heap h zs (coins ++ taken) room ∧
    (∀ s ∈ ms', Fresh G.base start heap ms s) ∧ (∀ s ∈ es', Fresh G.base start heap es s) ∧
    (∀ s ∈ ws, Fresh G.base start heap [] s) ∧ (∀ s ∈ zs, Fresh G.base start heap zs s) ∧
    (∀ s ∈ ms' ++ es' ++ ws, Away s zs) ∧ ∀ s ∈ ws, Away s (ms' ++ es')

/-- The ranges that `addTxIns` writes, apart from the coins and the spent coins. The caller has
the stack pointer `x`, and the cache is at `v`. -/
abbrev cacheSpendAllWrites (x v : Word) : List (Word × Nat) :=
  [(x + 18446744073709551552#64, 64), (x + 8#64, 24), (v + 88#64, 8)]

/-- The ranges that it relies on: also the return address. -/
abbrev cacheSpendAllHolds (x v : Word) : List (Word × Nat) :=
  [(x + 18446744073709551552#64, 64), (x + 8#64, 24), (v + 88#64, 8), (x, 8)]

/-- A call of `addTxIn`. The new ranges of the map and of the entries replace the old ones. -/
private theorem leads_callCacheSpend (rt : Runtime G) (errors : ErrorLibrary G)
    (lib : MapSliceLibrary G W D) (fetch : FetchLibrary G W E base cost)
    (type : Constant S btcdAMD64OutPointTypeBase btcdAMD64OutPointType)
    (spentType : Constant S btcdAMD64SpentOutTypeBase btcdAMD64SpentOutType)
    (now : Now G.base S A sp depth w l new k m) (pool : Pool G.base S A sp l (ms ++ es ++ zs) m)
    (far : ∀ s ∈ ms ++ es, Away s zs) (cache : Linked G.p BtcdCacheAMD64.image m')
    (table : CoinsAt G.base S W m' (v + 24#64) ms es f t n)
    (shown : Shown (reads G.p) 8 (b, 36)) (own : Within S.I (b, 36))
    (key : keyAt m' b 36 = spendKey o) (spent : SpentAt G.base S m' h zs coins (room + 1))
    (stores : Changes w m m') (link : Canonical (readLE m' sp 8)) (high : sp.toNat + 8 ≤ G.top)
    (clear : Away (sp, 8) [(sp + 8#64, 24), (v + 88#64, 8)]) (forward : Forward r)
    (low_zero : r 46 = 0#64) (high_zero : r 47 = 0#64) (top : r 4 = sp) (thread : r 14 = G.thread)
    (at0 : r 0 = v) (at3 : r 3 = b) (at1 : r 1 = h) (deep : max D E + 224 ≤ depth)
    (sub : Covered [(sp + 8#64, 24), (v + 88#64, 8)] w)
    (use : Covered [(sp + 8#64, 24), (v + 88#64, 8)] l) (inner : Covered w l)
    (own' : Covered [(sp, 8)] l) (cheap : cacheSpendCost G cost n ≤ k)
    (args : Owned (reads G.p) (writes G.p) 8 (sp + 8#64, 24))
    (total : Owned (reads G.p) (writes G.p) 8 (v + 88#64, 8))
    (db : Shown (reads G.p) 8 (v, 8)) (off : Away (sp + 8#64, 24) [(v + 88#64, 8)])
    (next : ∀ q g' heap, q 4 = r 4 + 8#64 → Keeps savedGo q r → Forward q →
      Now G.base S A sp depth w l new k m' →
      Now G.base S A sp depth w l new (k - cacheSpendCost G cost n) heap → Still S.I S.start heap →
      Spares l [(sp + 8#64, 24), (v + 88#64, 8)] m' heap →
      (∀ hs', (∀ s ∈ hs', Fresh G.base m' heap (ms ++ es ++ zs) s) →
          Pool G.base S A sp l hs' heap ∧ ∀ s ∈ hs', Fresh G.base A.mem heap (ms ++ es ++ zs) s) ∧
        (∀ x, G.heap.live A.mem x → G.heap.live m' x) ∧ World G.base S m' ∧
        CacheSpent G S W base m' v h t n room o ms es zs coins q heap →
      Frozen (user G.p) m' heap → Leads G.p G.lib ⟨readLE m' (r 4) 8, q, g', heap, fs⟩ post) :
    Leads G.p G.lib ⟨btcdAMD64CacheSpendBase, r, g, m', fs⟩ post := by
  subst top at0 at3 at1
  have ready := ready_pool now (qs := []) pool stores link high clear forward low_zero high_zero
    rfl thread sub use (fun _ mem => nomatch mem) deep cheap
    ⟨by simpa using off, away_nil, trivial⟩
  have wide : Covered [(r 4, 8)] l := own'
  have none_ : Pool G.base S A (r 4) l [] m :=
    ⟨fun _ mem => (nomatch mem), fun _ mem => (nomatch mem), fun _ mem => (nomatch mem),
      fun _ mem => (nomatch mem)⟩
  refine leads_renew (rs := [(r 4 + 8#64, 24), (r 0 + 88#64, 8)]) now pool none_
    (fun _ _ => fun _ mem => nomatch mem)
    (leads_cacheSpend rt errors lib fetch type spentType cache ready pool.able far
      (pool.less wide).away args total db table shown own key spent)
    stores rfl sub use inner cheap
    fun q g heap top same forward was after still spares result frozen => ?_
  obtain ⟨renew, -, -, out⟩ := result
  exact next q g heap top same forward was after still spares
    ⟨fun hs' fresh => have ⟨pool, _, new⟩ := renew hs' fresh; ⟨pool, new⟩, was.live, was.world,
      out⟩ frozen

/-- What the loop of `addTxIns` keeps on its stack. -/
structure CacheSpendSlots (u : Nat → Word) (len : Nat) (d : Word) (m : Memory) : Prop where
  /-- The cache. -/
  cache : readLE m (u 4 + 8#64) 8 = u 0
  /-- The header of the spent coins. -/
  header : readLE m (u 4 + 24#64) 8 = u 1
  /-- The inputs. -/
  ins : readLE m (u 4 + 18446744073709551600#64) 8 = d
  /-- The number of inputs. -/
  count : readLE m (u 4 + 18446744073709551592#64) 8 = BitVec.ofNat 64 len

/-- A read of a range that a call holds and does not write. -/
private theorem read_beside {hs rs : List (Word × Nat)} {s : Word × Nat} {m heap : Memory}
    {a : Word} {n : Nat} (h : Spares hs rs m heap) (mem : s ∈ hs) (part : Part (a, n) s)
    (off : Away (a, n) rs) : readLE heap a n = readLE m a n :=
  read_agree fun x hit => h s mem x (part x hit)
    (outside_iff.mpr fun q own other => off q own x hit other)

set_option maxRecDepth 65536 in
/-- The loop spends the inputs from the number `i` on. -/
theorem leads_cacheSpendEach {ins : List SegwitInput} {d : Word} {S₀ : Given} (rt : Runtime G)
    (errors : ErrorLibrary G) (lib : MapSliceLibrary G W D) (fetch : FetchLibrary G W E base cost)
    (type : Constant S₀ btcdAMD64OutPointTypeBase btcdAMD64OutPointType)
    (spentType : Constant S₀ btcdAMD64SpentOutTypeBase btcdAMD64SpentOutType)
    (inputs : Pointers G.base S₀ (InputAt G.base S₀) d ins) (few : ins.length < 2 ^ 31)
    (db : Shown (reads G.p) 8 (u 0, 8)) {start : Memory} {cost₀ : Nat}
    (ready : Ready G S₀ u start [(u 4 + 8#64, 24), (u 0 + 88#64, 8)] [] (max D E + 288) cost₀)
    (stack : Owned (reads G.p) (writes G.p) 8 (u 4 + 18446744073709551552#64, 64))
    (args : Owned (reads G.p) (writes G.p) 8 (u 4 + 8#64, 24))
    (total : Owned (reads G.p) (writes G.p) 8 (u 0 + 88#64, 8))
    (sides : Away (u 4 + 18446744073709551552#64, 64) [(u 4 + 8#64, 24), (u 0 + 88#64, 8)])
    (offs : Away (u 4 + 8#64, 24) [(u 0 + 88#64, 8)]) (j : Nat) :
    ∀ (i : Nat) (S : Given) (_ : Extends S₀ S) (q : Nat → Word) (g : Flags) (heap : Memory)
      (ms es : List (Word × Nat)) (f : List (BitVec 8) → Option Word) (t : CoinTable) (n : Nat)
      (coins : List Coin),
      i + j = ins.length → n + j ≤ N →
      Linked G.p BtcdCacheAMD64.image heap → Midway G 56 u heap q heap →
      Now G.base S ⟨u 4, cacheSpendAllWrites (u 4) (u 0) ++ (ms ++ es ++ zs),
          cacheSpendsCost G cost j N, heap⟩
        (u 4 + 18446744073709551552#64) (max D E + 224)
        (cacheSpendAllWrites (u 4) (u 0) ++ (ms ++ es ++ zs))
        (cacheSpendAllHolds (u 4) (u 0) ++ (ms ++ es ++ zs)) []
        (cacheSpendsCost G cost j N) heap →
      (∀ s ∈ ms ++ es ++ zs, Away s (cacheSpendAllHolds (u 4) (u 0))) →
      (∀ s ∈ ms ++ es, Away s zs) →
      CoinsAt G.base S W heap (u 0 + 24#64) ms es f t n →
      SpentAt G.base S heap (u 1) zs coins (room + j) →
      CacheSpendSlots u ins.length d heap →
      q 0 = u 0 → q 1 = u 1 → q 2 = BitVec.ofNat 64 ins.length → q 3 = BitVec.ofNat 64 i →
      q 6 = d → Canonical (readLE heap (u 4) 8) →
      Leads G.p G.lib ⟨0x7c4a00#64, q, g, heap, fs⟩
        (Returned G ⟨btcdAMD64CacheSpendAllBase, u, g₀, heap, fs⟩
          (cacheSpendAllWrites (u 4) (u 0) ++ (ms ++ es ++ zs)) (cacheSpendsCost G cost j N)
          (CacheSpentAll G S W base heap (u 0) (u 1) t (n + j) room
            ((ins.map fun s => s.input.prevout).drop i) ms es zs coins)) := by
  induction j with
  | zero =>
    intro i S ext q g heap ms es f t n coins eq le cache mid now far apart' table spent
      ⟨cached, header, data, count⟩ at0 at1 at2 at3 at6 linked
    obtain rfl : i = ins.length := by omega
    delta cacheSpendAllWrites cacheSpendAllHolds at *
    xgo_resume 56
    xgo_run
    rw [ite_eq_left (le_refl _)]
    xgo_run
    have full := now
    replace now := now.less (w' := []) (l' := []) (n' := []) (d := max D E + 224)
      (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h) le_rfl le_rfl
    xgo_return
    have held (s : Word × Nat) (mem : s ∈ ms ++ es ++ zs) :
        Fresh G.base heap heap (ms ++ es ++ zs) s := fun x hit => by
      have among : s ∈ [(u 4 + 18446744073709551552#64, 64), (u 4 + 8#64, 24),
          (u 0 + 88#64, 8)] ++ (ms ++ es ++ zs) := List.mem_append_right _ mem
      have among' : s ∈ [(u 4 + 18446744073709551552#64, 64), (u 4 + 8#64, 24),
          (u 0 + 88#64, 8), (u 4, 8)] ++ (ms ++ es ++ zs) := List.mem_append_right _ mem
      exact ⟨(full.able s among x hit).1, (full.able s among x hit).2.1,
        (full.held s among' x hit).live, fun _ => ⟨s, mem, hit⟩⟩
    have same (l : List (Word × Nat)) (sub : ∀ s ∈ l, s ∈ ms ++ es ++ zs) (s : Word × Nat)
        (mem : s ∈ l) : Fresh G.base heap heap l s := fun x hit =>
      have h := held s (sub s mem) x hit
      ⟨h.1, h.2.1, h.2.2.1, fun _ => ⟨s, mem, hit⟩⟩
    refine ⟨t, [], true, ms, es, f, [], ?run, by simp only [↓readPut], ?held, ?spent,
      same ms (fun s h => by simp [h]), same es (fun s h => by simp [h]),
      fun _ mem => (nomatch mem), same zs (fun s h => by simp [h]), ?apart, fun _ mem =>
        nomatch mem⟩
    case run =>
      rw [List.drop_eq_nil_of_le (by simp)]
      exact .done t
    case held => exact (extends_keep full.world.still).coins table
    case spent =>
      rw [List.append_nil]
      exact (extends_keep full.world.still).spentAt spent
    case apart =>
      intro s mem
      rw [List.append_nil] at mem
      exact apart' s mem
  | succ j ih =>
    intro i S ext q g heap ms es f t n coins eq le cache mid now far apart' table spent
      ⟨cached, header, data, count⟩ at0 at1 at2 at3 at6 linked
    delta cacheSpendAllWrites cacheSpendAllHolds at *
    have lt : i < ins.length := by omega
    have inputs' := ext.pointers (fun _ _ h => ext.input h) inputs
    obtain ⟨shown, own, input⟩ := inputs'.at_ lt
    replace shown : Shown (reads G.p) 8 _ := shown
    have now₁ := now.drop_pool
    have pool := now.pool far
    xgo_resume 56
    xgo_run
    rw [ite_eq_right (by rw [toInt_small (by omega), toInt_small (by omega)]; omega)]
    xgo_run
    have budget : cacheSpendsCost G cost (j + 1) N =
        (cost N + 3 * G.fee) + cacheSpendsCost G cost j N := by
      simp only [cacheSpendsCost, Nat.add_mul, Nat.one_mul]
      omega
    have less := fetch.mono (show n ≤ N by omega)
    have runtime := lib.runtime
    refine leads_callCacheSpend (v := u 0) (b := S.data (d + BitVec.ofNat 64 (8 * i)))
      (h := u 1) (n := n) (f := f) (t := t) (o := ins[i].input.prevout) (coins := coins)
      (room := room + j) rt errors lib fetch (ext.constant type) (ext.constant spentType) now₁
      pool apart' ?cache ?table ?shown ?own ?key ?spent ?stores ?link ?high ?clear ?forward ?lz
      ?hz ?top ?thread ?at0 ?at3 ?at1 ?deep ?sub ?use ?inner ?own' ?cheap ?args total db ?off
      ?next
    case table =>
      refine table.same lib.toCoinMapRules (fun s mem => ?_) fun s mem => ?_
      · refine pool.same (w := [(u 4 + 18446744073709551552#64, 64)]) ?_ ?_ s
          (by simp [mem]) <;> xgo_side
      · refine pool.same (w := [(u 4 + 18446744073709551552#64, 64)]) ?_ ?_ s
          (by simp [mem]) <;> xgo_side
    case spent =>
      refine spent.same fun s mem => ?_
      refine pool.same (w := [(u 4 + 18446744073709551552#64, 64)]) ?_ ?_ s
        (by simp [mem]) <;> xgo_side
    case shown =>
      have : Shown (reads G.p) 8 (S.data (d + BitVec.ofNat 64 (8 * i)), 96) := input.shown
      region
    case own => exact input.own.part (by region)
    case key =>
      refine input.key (fun x hit => ?_)
      refine Eq.trans ?_ (still x hit)
      refine (?_ : Changes [(u 4 + 18446744073709551552#64, 64)] heap _) x
        (outside_iff.mpr fun q one other => ?_)
      · region
      · obtain rfl := List.mem_singleton.mp one
        exact skirts _ (by simp) x hit other
    case cheap =>
      rw [budget]
      simp only [cacheSpendCost]
      omega
    case at3 =>
      simp only [↓readPut, index_eight]
      exact read_still (start := S.start) (I := S.I) (fun x hit => by
        refine Eq.trans ?_ (still x hit)
        refine (?_ : Changes [(u 4 + 18446744073709551552#64, 64)] heap _) x
          (outside_iff.mpr fun q one other => ?_)
        · region
        · obtain rfl := List.mem_singleton.mp one
          exact skirts _ (by simp) x hit other) own .refl
    case next =>
      clear pool far table spent
      xgo_next q heap' ⟨renew, mid_live, mid_world, out⟩
      obtain ⟨t₁, ms', es', f', ws, fetched, fr_ms, fr_es, fr_ws, away_zs, ws_away, fr_zs,
        last⟩ := out
      have ⟨pool', _⟩ := renew (ms' ++ es' ++ zs ++ ws) fun s mem => by
        rcases List.mem_append.mp mem with mem | mem
        · rcases List.mem_append.mp mem with mem | mem
          · rcases List.mem_append.mp mem with mem | mem
            · exact (fr_ms s mem).more (by simp)
            · exact (fr_es s mem).more (by simp)
          · exact (fr_zs s mem).more (by simp)
        · exact (fr_ws s mem).more (by simp)
      have step : (ins.map fun s => s.input.prevout).drop i =
          ins[i].input.prevout :: (ins.map fun s => s.input.prevout).drop (i + 1) := by
        rw [List.drop_eq_getElem_cons (by simpa using lt), List.getElem_map]
      have keep (s r' : Word × Nat)
          (mem : r' ∈ [(u 4 + 18446744073709551552#64, 64), (u 4 + 8#64, 24), (u 0 + 88#64, 8),
            (u 4, 8)])
          (part : Part s r') (one : Apart s (u 4 + 18446744073709551560#64, 24))
          (two : Apart r' (u 0 + 88#64, 8)) : Same s _ heap' := fun x hit =>
        spares r' mem x (part x hit) (outside_iff.mpr fun q among other => by
          rcases List.mem_cons.mp among with rfl | among
          · exact one x hit (by simpa only [BitVec.add_assoc, addLiterals] using other)
          · obtain rfl := List.mem_singleton.mp among
            exact two x (part x hit) other)
      have apartFrame : Apart (u 4 + 18446744073709551552#64, 64) (u 0 + 88#64, 8) :=
        sides _ (.tail _ (.head _))
      have apartArgs : Apart (u 4 + 8#64, 24) (u 0 + 88#64, 8) := offs _ (.head _)
      have back_link : readLE heap' (u 4) 8 = readLE heap (u 4) 8 :=
        ((keep (u 4, 8) (u 4, 8) (by simp) .refl (by region)
          (clear _ (.tail _ (.head _)))).read (by region)).trans (by simp only [readMemory])
      have saved' : readLE heap' (u 4 + 18446744073709551608#64) 8 = u 5 :=
        ((keep (u 4 + 18446744073709551608#64, 8) _ (.head _) (by region) (by region)
          apartFrame).read (by region)).trans (by simp only [readMemory])
      have index' : readLE heap' (u 4 + 18446744073709551584#64) 8 = BitVec.ofNat 64 i :=
        ((keep (u 4 + 18446744073709551584#64, 8) _ (.head _) (by region) (by region)
          apartFrame).read (by region)).trans (by simp only [readMemory])
      have cacheSlot : readLE heap' (u 4 + 8#64) 8 = u 0 :=
        ((keep (u 4 + 8#64, 8) (u 4 + 8#64, 24) (by simp) (by region) (by region)
          apartArgs).read (by region)).trans (by simp only [readMemory])
      have headerSlot : readLE heap' (u 4 + 24#64) 8 = u 1 :=
        ((keep (u 4 + 24#64, 8) (u 4 + 8#64, 24) (by simp) (by region) (by region)
          apartArgs).read (by region)).trans (by simp only [readMemory])
      have dataSlot : readLE heap' (u 4 + 18446744073709551600#64) 8 = d :=
        ((keep (u 4 + 18446744073709551600#64, 8) _ (.head _) (by region) (by region)
          apartFrame).read (by region)).trans (by simp only [readMemory])
      have countSlot : readLE heap' (u 4 + 18446744073709551592#64) 8 =
          BitVec.ofNat 64 ins.length :=
        ((keep (u 4 + 18446744073709551592#64, 8) _ (.head _) (by region) (by region)
          apartFrame).read (by region)).trans (by simp only [readMemory])
      cases at_ : t₁.entry ins[i].input.prevout with
      | none =>
        rw [at_] at last
        obtain ⟨failed, table', spent'⟩ := last
        xgo_run
        rw [ite_eq_right failed]
        xgo_run
        have full := now
        replace now := now.less (w' := []) (l' := []) (n' := []) (d := max D E + 224)
          (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h) le_rfl le_rfl
        xgo_return
        refine ⟨t₁, [], false, ms', es', f', ws, ?run, by simp only [↓readPut]; simp [failed],
          ?held, ?spent,
          fun s h => fresh_before (fr_ms s h) mid_live,
          fun s h => fresh_before (fr_es s h) mid_live,
          fun s h => fresh_before (fr_ws s h) mid_live,
          fun s h => fresh_before (fr_zs s h) mid_live, away_zs, ws_away⟩
        case run =>
          rw [step]
          exact .missing fetched at_
        case held => exact table'.grow lib.toCoinMapRules (by omega)
        case spent =>
          rw [List.append_nil]
          exact spent'.fewer (by omega)
      | some e =>
        rw [at_] at last
        obtain ⟨zero, -, table', spent'⟩ := last
        xgo_run 192
        have lasting : ∀ s ∈ ws, Lasting G.base heap' s := fun s h =>
          (fr_ws s h).lasting mid_world (fun _ mem => nomatch mem)
        have after := now.less
          (w' := [(u 4 + 18446744073709551552#64, 64), (u 4 + 8#64, 24), (u 0 + 88#64, 8)])
          (l' := [(u 4 + 18446744073709551552#64, 64), (u 4 + 8#64, 24), (u 0 + 88#64, 8),
            (u 4, 8)])
          (n' := []) (d := max D E + 224) (k' := cacheSpendsCost G cost j N)
          (fun s mem => ⟨s, mem, .refl⟩) (fun s mem => ⟨s, mem, .refl⟩) (fun _ mem => nomatch mem)
          le_rfl (by rw [budget]; simp only [cacheSpendCost]; omega)
        have all := after.with_pool pool'
        have wider : ∀ s ∈ ms' ++ es' ++ zs, s ∈ ms' ++ es' ++ zs ++ ws := fun s mem =>
          List.mem_append_left _ mem
        have inner : Covered ([(u 4 + 18446744073709551552#64, 64), (u 4 + 8#64, 24),
            (u 0 + 88#64, 8)] ++ (ms' ++ es' ++ zs))
            ([(u 4 + 18446744073709551552#64, 64), (u 4 + 8#64, 24), (u 0 + 88#64, 8)] ++
              (ms' ++ es' ++ zs ++ ws)) := fun s mem =>
          ⟨s, (List.mem_append.mp mem).elim (List.mem_append_left _)
            (fun mem => List.mem_append_right _ (wider s mem)), .refl⟩
        have inner' : Covered ([(u 4 + 18446744073709551552#64, 64), (u 4 + 8#64, 24),
            (u 0 + 88#64, 8), (u 4, 8)] ++ (ms' ++ es' ++ zs))
            ([(u 4 + 18446744073709551552#64, 64), (u 4 + 8#64, 24), (u 0 + 88#64, 8),
              (u 4, 8)] ++ (ms' ++ es' ++ zs ++ ws)) := fun s mem =>
          ⟨s, (List.mem_append.mp mem).elim (List.mem_append_left _)
            (fun mem => List.mem_append_right _ (wider s mem)), .refl⟩
        have apart_new : ∀ s ∈ [(u 4 + 18446744073709551552#64, 64), (u 4 + 8#64, 24),
            (u 0 + 88#64, 8)] ++ (ms' ++ es' ++ zs), Away s ws := fun s mem v' one => by
          rcases List.mem_append.mp mem with mem | mem
          · have held : s ∈ [(u 4 + 18446744073709551552#64, 64), (u 4 + 8#64, 24),
                (u 0 + 88#64, 8), (u 4, 8)] := List.mem_append_left [(u 4, 8)] mem
            exact fresh_apart (fr_ws v' one)
              (fun x hit => mid_live x (now₁.held s held x hit).live) away_nil
          rcases List.mem_append.mp mem with mem | mem
          · exact Apart.symm (ws_away v' one s mem)
          · exact Apart.symm (away_zs v' (List.mem_append_right _ one) s mem)
        have onward := all.keep (K := ws) lasting inner inner' apart_new
        have still' := now.world.still
        refine (ih (i + 1) (S.keep heap' ws) (ext.trans (extends_keep still')) _ _ heap' ms' es'
          f' (t₁.consume ins[i].input.prevout) (n + 1) (coins ++ [e.coin]) (by omega) (by omega)
          cache ?mid onward (fun s mem => pool'.away s (wider s mem))
          (fun s mem => away_zs s (List.mem_append_left _ mem)) table' spent'
          ⟨cacheSlot, headerSlot, dataSlot, countSlot⟩ ?r0 ?r1 ?r2 ?r3 ?r6
          (back_link ▸ linked)).mono fun state back => ?_
        case mid => xgo_midway
        case r0 => simp only [↓readPut]
        case r1 => simp only [↓readPut]
        case r2 => simp only [↓readPut]
        case r3 => simp only [↓readPut]; exact (BitVec.ofNat_add i 1).symm
        case r6 => simp only [↓readPut]
        refine leave_onward all inner back_link back fun result => ?_
        obtain ⟨t', taken, found, ms'', es'', f'', ws', run, iff, held, spent'', new, new', new'',
          fzs, aw, ww⟩ := result
        have live : ∀ s ∈ ws, ∀ x, Hits s x → G.heap.live heap' x := fun s h x hit =>
          (fr_ws s h x hit).2.2.1
        refine ⟨t', e.coin :: taken, found, ms'', es'', f'', ws ++ ws', ?run, iff, ?held, ?spent,
          fun s h => fresh_after (new s h) (fun o h => fresh_before (fr_ms o h) mid_live) now.live,
          fun s h => fresh_after (new' s h) (fun o h => fresh_before (fr_es o h) mid_live)
            now.live,
          ?copies,
          fun s h => fresh_after (fzs s h) (fun o h => fresh_before (fr_zs o h) mid_live) now.live,
          ?apartZs, ?apartMaps⟩
        case run =>
          rw [step]
          exact .next fetched at_ run
        case held =>
          rw [show n + (j + 1) = n + 1 + j by omega, ← keep_keep]
          exact held
        case spent =>
          rw [← keep_keep, show coins ++ e.coin :: taken = coins ++ [e.coin] ++ taken by simp]
          exact spent''
        case copies =>
          intro s mem
          rcases List.mem_append.mp mem with mem | mem
          · exact fun x hit => ⟨(fr_ws s mem x hit).1, (fr_ws s mem x hit).2.1,
              back.live x (fr_ws s mem x hit).2.2.1,
              fun use => (fr_ws s mem x hit).2.2.2 (mid_live x use)⟩
          · exact fresh_before (new'' s mem) now.live
        case apartZs =>
          intro s mem
          rcases List.mem_append.mp mem with mem | mem
          · exact aw s (List.mem_append_left _ mem)
          rcases List.mem_append.mp mem with mem | mem
          · exact away_zs s (List.mem_append_right _ mem)
          · exact aw s (List.mem_append_right _ mem)
        case apartMaps =>
          intro s mem q one
          rcases List.mem_append.mp mem with mem | mem
          swap
          · exact ww s mem q one
          rcases List.mem_append.mp one with one | one
          · exact fresh_apart (new q one) (live s mem)
              (fun o h => ws_away s mem o (List.mem_append_left _ h))
          · exact fresh_apart (new' q one) (live s mem)
              (fun o h => ws_away s mem o (List.mem_append_right _ h))
    all_goals xgo_side

set_option maxRecDepth 65536 in
/-- The cache is at RAX, the btcutil.Tx is at RBX and the header of the spent coins is at RCX. A
coinbase spends nothing. -/
theorem leads_cacheSpendAll {tx : Tx} (rt : Runtime G) (errors : ErrorLibrary G)
    (lib : MapSliceLibrary G W D) (fetch : FetchLibrary G W E base cost) (blocks : BlockLibrary G)
    (gl : Globals G S) (type : Constant S btcdAMD64OutPointTypeBase btcdAMD64OutPointType)
    (spentType : Constant S btcdAMD64SpentOutTypeBase btcdAMD64SpentOutType)
    (cache : Linked G.p BtcdCacheAMD64.image m)
    (ready : Ready G S r m [(r 4 + 8#64, 24), (r 0 + 88#64, 8)] (ms ++ es ++ zs) (max D E + 288)
      (cacheSpendsCost G cost tx.body.inputs.val.length (n + tx.body.inputs.val.length)))
    (able : ∀ s ∈ ms ++ es ++ zs, Able G.base S s)
    (beside : ∀ s ∈ ms ++ es ++ zs, Away s [(r 4, 8)]) (far : ∀ s ∈ ms ++ es, Away s zs)
    (args : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 24))
    (total : Owned (reads G.p) (writes G.p) 8 (r 0 + 88#64, 8))
    (db : Shown (reads G.p) 8 (r 0, 8))
    (table : CoinsAt G.base S W m (r 0 + 24#64) ms es f t n) (box : BoxAt G.base S (r 3) tx)
    (few : tx.body.inputs.val.length < 2 ^ 31)
    (spent : SpentAt G.base S m (r 1) zs coins (room + (spentBy tx).length)) :
    Leads G.p G.lib ⟨btcdAMD64CacheSpendAllBase, r, g, m, fs⟩
      (Returned G ⟨btcdAMD64CacheSpendAllBase, r, g, m, fs⟩
        ([(r 4 + 8#64, 24), (r 0 + 88#64, 8)] ++ (ms ++ es ++ zs))
        (cacheSpendsCost G cost tx.body.inputs.val.length (n + tx.body.inputs.val.length))
        (CacheSpentAll G S W base m (r 0) (r 1) t (n + tx.body.inputs.val.length) room
          (if tx.Coinbase then [] else tx.body.spends) ms es zs coins)) := by
  have pool := ready.pool (l := []) (hs := ms ++ es ++ zs) able beside (n := 64) (by omega) rfl
  have ready' := ready.known (l := []) (hs := ms ++ es ++ zs)
  have offs : Away (r 4 + 8#64, 24) [(r 0 + 88#64, 8)] := fun q one =>
    ready'.separate.1 q (List.mem_append_left _ one)
  have head : Shown (reads G.p) 8 _ := box.shown
  have head' := box.own
  have body : Shown (reads G.p) 8 _ := box.msg.shown
  have body' := box.msg.own
  have count := box.msg.ins.len
  have inputs : Pointers G.base S (InputAt G.base S) (readLE S.start
      (readLE S.start (r 3) 8 + 8#64) 8) (slots tx) := box.msg.inputs
  have many := slots_length tx
  simp only [BitVec.add_assoc, addLiterals] at count
  clear ready able beside
  have runtime := lib.runtime
  xgo_start 56
  replace now := now.widen (hs := ms ++ es ++ zs)
  simp only [subLiteral, List.cons_append, List.nil_append] at pool now
  xgo_run 28
  have settle : ∀ (q : Nat → Word) (heap : Memory) (g' : Flags),
      Now G.base S ⟨r 4, [(r 4 + 8#64, 24), (r 0 + 88#64, 8)] ++ (ms ++ es ++ zs),
          cacheSpendsCost G cost tx.body.inputs.val.length (n + tx.body.inputs.val.length), m⟩
        (r 4 + 18446744073709551552#64) (max D E + 224) (cacheSpendAllWrites (r 4) (r 0))
        (cacheSpendAllHolds (r 4) (r 0)) []
        (cacheSpendsCost G cost tx.body.inputs.val.length (n + tx.body.inputs.val.length)) heap →
      Pool G.base S ⟨r 4, [(r 4 + 8#64, 24), (r 0 + 88#64, 8)] ++ (ms ++ es ++ zs),
          cacheSpendsCost G cost tx.body.inputs.val.length (n + tx.body.inputs.val.length), m⟩
        (r 4 + 18446744073709551552#64) (cacheSpendAllHolds (r 4) (r 0)) (ms ++ es ++ zs) heap →
      (∀ s ∈ ms ++ es ++ zs, Same s m heap) → Midway G 56 r m q heap →
      q 0 = r 0 → q 1 = r 1 → q 2 = (if tx.Coinbase then 1#64 else 0#64) → q 3 = r 3 →
      readLE heap (r 4 + 8#64) 8 = r 0 → readLE heap (r 4 + 24#64) 8 = r 1 →
      Linked G.p BtcdCacheAMD64.image heap →
      Leads G.p G.lib ⟨0x7c49b8#64, q, g', heap, fs⟩
        (Returned G ⟨btcdAMD64CacheSpendAllBase, r, g, m, fs⟩
          ([(r 4 + 8#64, 24), (r 0 + 88#64, 8)] ++ (ms ++ es ++ zs))
          (cacheSpendsCost G cost tx.body.inputs.val.length (n + tx.body.inputs.val.length))
          (CacheSpentAll G S W base m (r 0) (r 1) t (n + tx.body.inputs.val.length) room
            (if tx.Coinbase then [] else tx.body.spends) ms es zs coins)) := by
    intro q heap g' now pool bytes mid at0 at1 at2 at3 cached header cache
    replace table := table.same lib.toCoinMapRules
      (fun s mem => bytes s (List.mem_append_left _ (List.mem_append_left _ mem)))
      fun s mem => bytes s (List.mem_append_left _ (List.mem_append_right _ mem))
    replace spent := spent.same fun s mem => bytes s (List.mem_append_right _ mem)
    by_cases coinbase : tx.Coinbase
    · rw [ite_eq_left coinbase] at at2 ⊢
      xgo_resume 56
      xgo_run
      have still := now.world.still
      have full := now
      replace now := now.less (w' := []) (l' := []) (n' := []) (d := max D E + 224)
        (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h) le_rfl le_rfl
      xgo_return
      have held (s : Word × Nat) (mem : s ∈ ms ++ es ++ zs) :
          Fresh G.base m heap (ms ++ es ++ zs) s := fun x hit =>
        have among := pool.held s mem x hit
        ⟨(pool.able s mem x hit).1, (pool.able s mem x hit).2.1, among.live,
          fun _ => ⟨s, mem, hit⟩⟩
      have part (l : List (Word × Nat)) (sub : ∀ s ∈ l, s ∈ ms ++ es ++ zs) (s : Word × Nat)
          (mem : s ∈ l) : Fresh G.base m heap l s := fun x hit =>
        have h := held s (sub s mem) x hit
        ⟨h.1, h.2.1, h.2.2.1, fun _ => ⟨s, mem, hit⟩⟩
      refine ⟨t, [], true, ms, es, f, [], .done t, by simp only [↓readPut],
        (extends_keep still).coins (table.grow lib.toCoinMapRules (by omega)), ?spent,
        part ms (fun s h => by simp [h]), part es (fun s h => by simp [h]),
        fun _ mem => (nomatch mem), part zs (fun s h => by simp [h]), ?apart, fun _ mem =>
          nomatch mem⟩
      case spent =>
        rw [List.append_nil]
        exact (extends_keep still).spentAt (spent.fewer (by omega))
      case apart =>
        intro s mem
        rw [List.append_nil] at mem
        exact far s mem
    · rw [ite_eq_right coinbase] at at2 ⊢
      xgo_resume 56
      xgo_run 192
      rw [spentBy_slots coinbase, List.length_map] at spent
      have eq : tx.body.spends = (slots tx).map fun s => s.input.prevout := by
        rw [← spentBy_slots coinbase, spentBy, ite_eq_right coinbase]
      rw [eq, ← many]
      rw [← many] at now pool
      generalize memory : Btcd.RiscV.storeLE 8 (Btcd.RiscV.storeLE 8 heap
        (r 4 + 18446744073709551600#64) (readLE S.start (readLE S.start (r 3) 8 + 8#64) 8))
        (r 4 + 18446744073709551592#64) (BitVec.ofNat 64 (slots tx).length) = last at *
      have stores : Changes [(r 4 + 18446744073709551552#64, 64)] heap last := by
        rw [← memory]
        region
      have kept : ∀ s ∈ ms ++ es ++ zs, Same s heap last := fun s mem =>
        pool.same (by region) stores s mem
      obtain ⟨now, pools⟩ := now.commit pool (stores.mono (by simp))
      have all := now.with_pool pools
      have inner : Covered (cacheSpendAllWrites (r 4) (r 0) ++ (ms ++ es ++ zs))
          (cacheSpendAllWrites (r 4) (r 0) ++ (ms ++ es ++ zs)) := fun s mem => ⟨s, mem, .refl⟩
      have inner' : Covered (cacheSpendAllHolds (r 4) (r 0) ++ (ms ++ es ++ zs))
          (cacheSpendAllHolds (r 4) (r 0) ++ (ms ++ es ++ zs)) := fun s mem => ⟨s, mem, .refl⟩
      have restart := all.keep (K := []) (fun _ mem => nomatch mem) inner inner'
        (fun _ _ _ mem => nomatch mem)
      have still := now.world.still
      have back' : readLE last (r 4) 8 = readLE m (r 4) 8 := by
        rw [← memory]
        simp only [readMemory]
      have saved' : readLE last (r 4 + 18446744073709551608#64) 8 = r 5 := by
        rw [← memory]
        simp only [readMemory]
      refine (leads_cacheSpendEach (ins := slots tx)
        (d := readLE S.start (readLE S.start (r 3) 8 + 8#64) 8) (u := r)
        (N := n + (slots tx).length)
        (zs := zs) (g₀ := g) (start := m) rt errors lib fetch type spentType inputs
        (by omega) db ready' frame args total
        (fun v mem => away v (List.mem_append_left [(r 4, 8)] mem)) offs (slots tx).length 0
        (S.keep last []) (extends_keep still) _ _ last ms es f t n coins (by omega) (by omega)
        cache ?at_mid restart (fun s mem => pools.away s mem) far
        ((extends_keep still).coins (table.same lib.toCoinMapRules
          (fun s mem => kept s (by simp [mem])) fun s mem => kept s (by simp [mem])))
        ((extends_keep still).spentAt (spent.same fun s mem => kept s (by simp [mem])))
        ⟨?cache, ?header, ?ins, ?count⟩ ?r0 ?r1 ?r2 ?r3 ?r6
        (by rw [back']; exact ready'.link)).mono fun state done => ?_
      case at_mid => xgo_midway
      case cache =>
        rw [← memory]
        simp only [readMemory]
      case header =>
        rw [← memory]
        simp only [readMemory]
      case ins =>
        rw [← memory]
        simp only [readMemory]
      case count =>
        rw [← memory]
        simp only [readMemory]
      case r0 => simp only [↓readPut]
      case r1 => simp only [↓readPut]
      case r2 => simp only [↓readPut]
      case r3 => simp only [↓readPut]
      case r6 => simp only [↓readPut]
      refine leave_onward all inner back' done fun result => ?_
      obtain ⟨t', taken, found, ms', es', f', ws, run, iff, held, spent', new, new', new'', fzs,
        aw, ww⟩ := result
      rw [keep_keep, List.nil_append] at held spent'
      rw [List.drop_zero] at run
      exact ⟨t', taken, found, ms', es', f', ws, run, iff, held, spent',
        fun s h => fresh_before (new s h) now.live, fun s h => fresh_before (new' s h) now.live,
        fun s h => fresh_before (new'' s h) now.live, fun s h => fresh_before (fzs s h) now.live,
        aw, ww⟩
  have lt := box.msg.ins.small
  have len := box.msg.ins.len
  have rows := box.msg.inputs
  simp only [BitVec.add_assoc, addLiterals] at len
  have tell := coinbase_slots tx
  generalize slots tx = xs at *
  have single : BitVec.ofNat 64 xs.length = 1#64 ↔ xs.length = 1 := by
    rw [← BitVec.toNat_inj]
    simp only [BitVec.toNat_ofNat]
    omega
  xgo_run
  refine leads_branch (fun one => ?_) fun more => ?_
  · obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp (single.mp one)
    obtain ⟨shown', inside, one, rest⟩ := rows
    have vout := one.index
    have bytes : x.input.prevout.txid.bytes.length = 32 := x.input.prevout.txid.2
    replace shown' : Shown (reads G.p) 8 _ := shown'
    have shownx : Shown (reads G.p) 8 _ := one.shown
    have ownx := one.own
    xgo_run
    simp only [last_index]
    refine leads_branch (fun last => ?_) fun other => ?_
    · xgo_run
      xgo_keep pool blocks.texts x.input.prevout.txid.bytes (List.replicate 32 0) with q heap eq
      · rw [bytes]
      · exact one.hash
      · exact gl.zeroHash
      · rw [bytes, List.length_replicate]
      by_cases zero : x.input.prevout.txid.bytes = List.replicate 32 0
      · rw [ite_eq_left zero] at eq
        have coin : tx.Coinbase := tell.mpr ⟨x, rfl, (null_parts _).mpr ⟨last, zero⟩⟩
        xgo_run
        rw [ite_eq_left (by rw [flip_byte, eq]; decide)]
        xgo_run 120
        refine settle _ _ _ now pool
          bytes ?_ ?_ ?_ ?_ ?_ ?_ ?_ cache
        case refine_1 => xgo_midway
        case refine_4 => rw [ite_eq_left coin]; simp only [↓readPut]
        all_goals try simp only [↓readPut]
        all_goals
          refine (read_beside spares (.tail _ (.head _)) (by region)
            (fun _ mem => nomatch mem)).trans ?_
          simp only [readMemory]
      · rw [ite_eq_right zero] at eq
        have coin : ¬tx.Coinbase := tell.not.mpr (by
          rintro ⟨y, eq', null⟩
          cases eq'
          exact zero ((null_parts _).mp null).2)
        xgo_run
        rw [ite_eq_right (by rw [flip_byte, eq]; decide)]
        xgo_run 120
        refine settle _ _ _ now pool
          bytes ?_ ?_ ?_ ?_ ?_ ?_ ?_ cache
        case refine_1 => xgo_midway
        case refine_4 => rw [ite_eq_right coin]; simp only [↓readPut]
        all_goals try simp only [↓readPut]
        all_goals
          refine (read_beside spares (.tail _ (.head _)) (by region)
            (fun _ mem => nomatch mem)).trans ?_
          simp only [readMemory]
    · have coin : ¬tx.Coinbase := tell.not.mpr (by simp [null_parts, other])
      xgo_run 120
      refine settle _ _ _ (now.stores (by region)) (pool.stores now.able (by region))
        (fun s mem => pool.same (w := [(r 4 + 18446744073709551552#64, 64), (r 4 + 8#64, 24)])
          (by xgo_side) (by region) s mem) ?_ ?_ ?_ ?_ ?_ ?_ ?_ cache
      case refine_1 => xgo_midway
      case refine_4 => rw [ite_eq_right coin]; simp only [↓readPut]
      all_goals first | simp only [↓readPut] | simp only [readMemory]
  · have coin : ¬tx.Coinbase := tell.not.mpr (by
      rintro ⟨y, rfl, -⟩
      exact more (single.mpr rfl))
    xgo_run 120
    refine settle _ _ _ (now.stores (by region)) (pool.stores now.able (by region))
      (fun s mem => pool.same (w := [(r 4 + 18446744073709551552#64, 64), (r 4 + 8#64, 24)])
        (by xgo_side) (by region) s mem) ?_ ?_ ?_ ?_ ?_ ?_ ?_ cache
    case refine_1 => xgo_midway
    case refine_4 => rw [ite_eq_right coin]; simp only [↓readPut]
    all_goals first | simp only [↓readPut] | simp only [readMemory]

end BtcLean.Impl.ISA.X86.Chain
