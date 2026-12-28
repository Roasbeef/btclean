import BtcLean.Chainstate.Apply
import BtcLean.Impl.ISA.RV64.Chain.BtcdCacheSpend
import BtcLean.Impl.ISA.RV64.Chain.BtcdCacheSpendTest
import BtcLean.Impl.ISA.RV64.Chain.Go.Resume

/-!
  # Spending all inputs of a transaction in btcd's coin cache on RV64

  `addTxIns` calls `addTxIn` for each input, unless the transaction is a coinbase. It stops at
  the first error.

  Checked claims:
  * `leads_cacheSpendEach`: the loop spends the inputs one by one.
  * `leads_cacheSpendAll`: what `(*utxoCache).addTxIns` does to the cache and the spent coins.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {W : CoinMapView} {r u : Nat → Word} {m m' start : Memory}
  {f : List (BitVec 8) → Option Word} {t : CoinTable} {n D E depth k room N : Nat}
  {sp v b h : Word} {ms es zs w l new : List (Word × Nat)} {o : OutPoint}
  {base : OutPoint → Option Coin} {cost : Nat → Nat} {A : Activation} {post : State → Prop}
  {coins : List Coin}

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
    (q 10 = 0#64 ↔ all = true) ∧
    CoinsAt G (S.keep heap ws) W heap (v + 24#64) ms' es' f' t' N ∧
    SpentAt G (S.keep heap ws) heap h zs (coins ++ taken) room ∧
    (∀ s ∈ ms', Fresh G start heap ms s) ∧ (∀ s ∈ es', Fresh G start heap es s) ∧
    (∀ s ∈ ws, Fresh G start heap [] s) ∧ (∀ s ∈ zs, Fresh G start heap zs s) ∧
    (∀ s ∈ ms' ++ es' ++ ws, Away s zs) ∧ ∀ s ∈ ws, Away s (ms' ++ es')

/-- A call of `addTxIn`. The new ranges of the map and of the entries replace the old ones. -/
private theorem leads_callCacheSpend (rt : Runtime G) (errors : ErrorLibrary G)
    (lib : MapSliceLibrary G W D) (fetch : FetchLibrary G W E base cost)
    (type : Constant S btcdRV64OutPointTypeBase btcdRV64OutPointType)
    (spentType : Constant S btcdRV64SpentOutTypeBase btcdRV64SpentOutType)
    (code : CoinCode G.p m') (cache : Linked G.p BtcdCacheRV64.image m')
    (now : Now G S A sp depth w l new k m) (pool : Pool G S A sp l (ms ++ es ++ zs) m)
    (far : ∀ s ∈ ms ++ es, Away s zs)
    (table : CoinsAt G S W m' (v + 24#64) ms es f t n)
    (shown : Shown G.p.readable 8 (b, 36)) (own : Within S.I (b, 36))
    (key : keyAt m' b 36 = spendKey o) (spent : SpentAt G S m' h zs coins (room + 1))
    (stores : Changes w m m') (link : (r 1).toNat % 2 = 0) (top : r 2 = sp)
    (thread : r 27 = G.thread) (at10 : r 10 = v) (at11 : r 11 = b) (at12 : r 12 = h)
    (deep : max D E + 224 ≤ depth) (sub : Covered [(sp + 8#64, 24), (v + 88#64, 8)] w)
    (use : Covered [(sp + 8#64, 24), (v + 88#64, 8)] l) (inner : Covered w l)
    (cheap : cacheSpendCost G cost n ≤ k)
    (args : Owned G.p.readable G.p.writable 8 (sp + 8#64, 24))
    (total : Owned G.p.readable G.p.writable 8 (v + 88#64, 8))
    (db : Shown G.p.readable 8 (v, 8)) (sep : Apart (sp + 8#64, 24) (v + 88#64, 8))
    (next : ∀ q heap, q 2 = sp → q 27 = G.thread → Now G S A sp depth w l new k m' →
      Now G S A sp depth w l new (k - cacheSpendCost G cost n) heap → Still S.I S.start heap →
      Spares l [(sp + 8#64, 24), (v + 88#64, 8)] m' heap →
      (∀ hs', (∀ s ∈ hs', Fresh G m' heap (ms ++ es ++ zs) s) →
          Pool G S A sp l hs' heap ∧ ∀ s ∈ hs', Fresh G A.mem heap (ms ++ es ++ zs) s) ∧
        CacheSpent G S W base m' v h t n room o ms es zs coins q heap →
      Frozen G.p m' heap → Leads G.p G.lib ⟨r 1, q, heap⟩ post) :
    Leads G.p G.lib ⟨btcdRV64CacheSpendBase, r, m'⟩ post := by
  subst top at10 at11 at12
  have ready := now.ready_pool pool stores link rfl thread sub use (qs := [])
    (fun _ mem => nomatch mem) deep cheap
    ⟨fun _ mem => (List.mem_singleton.mp mem) ▸ sep, fun _ mem => (nomatch mem), trivial⟩
  have none_ : Pool G S A (r 2) l [] m :=
    ⟨fun _ mem => (nomatch mem), fun _ mem => (nomatch mem), fun _ mem => (nomatch mem),
      fun _ mem => (nomatch mem)⟩
  refine leads_renew (rs := [(r 2 + 8#64, 24), (r 10 + 88#64, 8)]) now pool none_
    (fun _ _ => fun _ mem => nomatch mem)
    (leads_cacheSpend rt errors lib fetch type spentType code cache ready pool.able far args total
      db table shown own key spent) stores rfl thread sub use inner cheap
    fun q heap top thread was after still spares out frozen => ?_
  obtain ⟨renew, -, -, out⟩ := out
  exact next q heap top thread was after still spares
    ⟨fun hs' fresh => have ⟨pool, _, new⟩ := renew hs' fresh; ⟨pool, new⟩, out⟩ frozen

/-- A range that was new after a later state was new after an earlier one. -/
theorem fresh_before {m₀ m₁ m₂ : Memory} {old : List (Word × Nat)} {s : Word × Nat}
    (h : Fresh G m₁ m₂ old s) (live : ∀ x, G.heap.live m₀ x → G.heap.live m₁ x) :
    Fresh G m₀ m₂ old s := fun x hit =>
  ⟨(h x hit).1, (h x hit).2.1, (h x hit).2.2.1, fun use => (h x hit).2.2.2 (live x use)⟩

/-- Two steps that each get new storage. -/
theorem fresh_after {m₀ m₁ m₂ : Memory} {old old' : List (Word × Nat)} {s : Word × Nat}
    (h : Fresh G m₁ m₂ old s) (first : ∀ o ∈ old, Fresh G m₀ m₁ old' o)
    (live : ∀ x, G.heap.live m₀ x → G.heap.live m₁ x) : Fresh G m₀ m₂ old' s := fun x hit =>
  ⟨(h x hit).1, (h x hit).2.1, (h x hit).2.2.1, fun use => by
    obtain ⟨o, mem, other⟩ := (h x hit).2.2.2 (live x use)
    exact (first o mem x other).2.2.2 use⟩

/-- New storage does not meet a range that is in use and was not given up. -/
theorem fresh_apart {m₁ m₂ : Memory} {old : List (Word × Nat)} {s u : Word × Nat}
    (h : Fresh G m₁ m₂ old s) (live : ∀ x, Hits u x → G.heap.live m₁ x) (away : Away u old) :
    Apart u s := fun x one two => by
  obtain ⟨o, mem, other⟩ := (h x two).2.2.2 (live x one)
  exact away o mem x one other

/-- What the loop of `addTxIns` keeps on its stack and in its registers. -/
structure CacheSpendSlots (u : Nat → Word) (len : Nat) (m : Memory) : Prop where
  /-- The return address. -/
  back : readLE m (u 2 + 18446744073709551560#64) 8 = u 1
  /-- The cache. -/
  cache : readLE m (u 2 + 8#64) 8 = u 10
  /-- The header of the spent coins. -/
  header : readLE m (u 2 + 24#64) 8 = u 12
  /-- The number of inputs. -/
  count : readLE m (u 2 + 18446744073709551600#64) 8 = BitVec.ofNat 64 len

set_option maxRecDepth 65536 in
/-- The loop spends the inputs from the number `i` on. -/
theorem leads_cacheSpendEach {ins : List SegwitInput} {d : Word} {S₀ : Given} (rt : Runtime G)
    (errors : ErrorLibrary G) (lib : MapSliceLibrary G W D) (fetch : FetchLibrary G W E base cost)
    (type : Constant S₀ btcdRV64OutPointTypeBase btcdRV64OutPointType)
    (spentType : Constant S₀ btcdRV64SpentOutTypeBase btcdRV64SpentOutType)
    (inputs : Pointers G S₀ (InputAt G S₀) d ins) (few : ins.length < 2 ^ 31)
    (db : Shown G.p.readable 8 (u 10, 8)) (link : (u 1).toNat % 2 = 0) (thread : u 27 = G.thread)
    (frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551560#64, 56))
    (args : Owned G.p.readable G.p.writable 8 (u 2 + 8#64, 24))
    (total : Owned G.p.readable G.p.writable 8 (u 10 + 88#64, 8))
    (away : Away (u 2 + 18446744073709551560#64, 56) [(u 2 + 8#64, 24), (u 10 + 88#64, 8)])
    (apart : Away (u 2 + 8#64, 24) [(u 10 + 88#64, 8)]) (j : Nat) :
    ∀ (i : Nat) (S : Given) (_ : Extends S₀ S) (q : Nat → Word) (heap : Memory)
      (ms es : List (Word × Nat)) (f : List (BitVec 8) → Option Word) (t : CoinTable) (n : Nat)
      (coins : List Coin),
      i + j = ins.length → n + j ≤ N → CoinCode G.p heap →
      Linked G.p BtcdCacheRV64.image heap →
      Now G S ⟨u 2, cacheSpendAllHolds (u 2) (u 10) ++ (ms ++ es ++ zs),
          cacheSpendsCost G cost j N, heap⟩
        (u 2 + 18446744073709551560#64) (max D E + 224)
        (cacheSpendAllHolds (u 2) (u 10) ++ (ms ++ es ++ zs))
        (cacheSpendAllHolds (u 2) (u 10) ++ (ms ++ es ++ zs)) []
        (cacheSpendsCost G cost j N) heap →
      (∀ s ∈ ms ++ es ++ zs, Away s (cacheSpendAllHolds (u 2) (u 10))) →
      (∀ s ∈ ms ++ es, Away s zs) →
      CoinsAt G S W heap (u 10 + 24#64) ms es f t n →
      SpentAt G S heap (u 12) zs coins (room + j) →
      CacheSpendSlots u ins.length heap →
      q 2 = u 2 + 18446744073709551560#64 → q 27 = G.thread → q 5 = BitVec.ofNat 64 ins.length →
      q 6 = d + BitVec.ofNat 64 (8 * i) → q 7 = BitVec.ofNat 64 i → q 10 = u 10 →
      q 12 = u 12 →
      Leads G.p G.lib ⟨0x2f5a44#64, q, heap⟩
        (Returned G ⟨btcdRV64CacheSpendAllBase, u, heap⟩
          (cacheSpendAllHolds (u 2) (u 10) ++ (ms ++ es ++ zs)) (cacheSpendsCost G cost j N)
          (CacheSpentAll G S W base heap (u 10) (u 12) t (n + j) room
            ((ins.map fun s => s.input.prevout).drop i) ms es zs coins)) := by
  induction j with
  | zero =>
    intro i S ext q heap ms es f t n coins eq le code cache now far apart' table spent
      ⟨back, saved, header, count⟩ top thread' at5 at6 at7 at10 at12
    obtain rfl : i = ins.length := by omega
    delta cacheSpendAllHolds at *
    obtain ⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩ := code
    go_run
    rw [ite_eq_left (le_refl _)]
    go_run
    refine now.back (fun _ _ => rfl) (by with_reducible assumption) rfl
      (by simp only [↓readPut]) (by simp only [↓readPut, readKnown]) ?_
    intro made
    have held (s : Word × Nat) (mem : s ∈ ms ++ es ++ zs) :
        Fresh G heap heap (ms ++ es ++ zs) s := fun x hit => by
      have among : s ∈ [(u 2 + 18446744073709551560#64, 56), (u 2 + 8#64, 24),
          (u 10 + 88#64, 8)] ++ (ms ++ es ++ zs) := List.mem_append_right _ mem
      exact ⟨(now.able s among x hit).1, (now.able s among x hit).2.1,
        (now.held s among x hit).live, fun _ => ⟨s, mem, hit⟩⟩
    have same (l : List (Word × Nat)) (sub : ∀ s ∈ l, s ∈ ms ++ es ++ zs) (s : Word × Nat)
        (mem : s ∈ l) : Fresh G heap heap l s := fun x hit =>
      have h := held s (sub s mem) x hit
      ⟨h.1, h.2.1, h.2.2.1, fun _ => ⟨s, mem, hit⟩⟩
    refine ⟨t, [], true, ms, es, f, [], ?run, by simp only [↓readPut], ?held, ?spent,
      same ms (fun s h => by simp [h]), same es (fun s h => by simp [h]),
      fun _ mem => (nomatch mem), same zs (fun s h => by simp [h]), ?apart, fun _ mem =>
        nomatch mem⟩
    case run =>
      rw [List.drop_eq_nil_of_le (by simp)]
      exact .done t
    case held => exact (extends_keep now.world.still).coins table
    case spent =>
      rw [List.append_nil]
      exact (extends_keep now.world.still).spentAt spent
    case apart =>
      intro s mem
      rw [List.append_nil] at mem
      exact apart' s mem
  | succ j ih =>
    intro i S ext q heap ms es f t n coins eq le code cache now far apart' table spent
      ⟨back, saved, header, count⟩ top thread' at5 at6 at7 at10 at12
    delta cacheSpendAllHolds at *
    have code' := code
    obtain ⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, coinsCode⟩ := code
    have lt : i < ins.length := by omega
    have inputs' := ext.pointers (fun _ _ h => ext.input h) inputs
    obtain ⟨shown, own, input⟩ := inputs'.at_ lt
    go_run
    rw [ite_eq_right (by rw [toInt_small (by omega), toInt_small (by omega)]; omega)]
    generalize at_a : d + BitVec.ofNat 64 (8 * i) = a at *
    have still := now.world.still
    have skirts := now.skirts
    go_run
    have pool := now.pool far
    have budget : cacheSpendsCost G cost (j + 1) N =
        (cost N + 3 * G.fee) + cacheSpendsCost G cost j N := by
      simp only [cacheSpendsCost, Nat.add_mul, Nat.one_mul]
      omega
    have less := fetch.mono (show n ≤ N by omega)
    have now₀ := now.drop_pool
    refine leads_callCacheSpend (v := u 10) (b := S.data a) (h := u 12) (n := n) (f := f) (t := t)
      (o := ins[i].input.prevout) (coins := coins) (room := room + j) rt errors lib fetch
      (ext.constant type) (ext.constant spentType) ?code ?cache now₀ pool apart' ?table
      ?shown ?own ?key ?spent ?stores ?link ?top ?thread ?at10 ?at11 ?at12 le_rfl ?sub ?use
      ?inner ?cheap ?args total db ?sep ?next
    case sep => region
    case code => exact code'
    case cache => exact cache
    case table =>
      refine table.same lib.toCoinMapRules (fun s mem => ?_) fun s mem => ?_
      · exact pool.same (w := [(u 2 + 18446744073709551560#64, 56)]) (by go_side) (by region) s
          (by simp [mem])
      · exact pool.same (w := [(u 2 + 18446744073709551560#64, 56)]) (by go_side) (by region) s
          (by simp [mem])
    case shown =>
      have := input.shown
      region
    case own => exact input.own.part (by region)
    case key => exact input.key (now₀.stores (by go_side)).world.still
    case spent =>
      refine spent.same fun s mem => ?_
      exact pool.same (w := [(u 2 + 18446744073709551560#64, 56)]) (by go_side) (by region) s
        (by simp [mem])
    case cheap =>
      rw [budget]
      simp only [cacheSpendCost]
      omega
    case next =>
      intro q₀ heap₀ t₀ th₀ was₀
      have mid_live := was₀.live
      have mid_world := was₀.world
      revert q₀ heap₀ t₀ th₀ was₀
      go_next q' heap' ⟨renew, out⟩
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
          (mem : r' ∈ [(u 2 + 18446744073709551560#64, 56), (u 2 + 8#64, 24), (u 10 + 88#64, 8)])
          (part : Part s r') (one : Apart s (u 2 + 18446744073709551568#64, 24))
          (two : Apart r' (u 10 + 88#64, 8)) : Same s _ heap' := fun x hit =>
        spares r' mem x (part x hit) (outside_iff.mpr fun q among other => by
          rcases List.mem_cons.mp among with rfl | among
          · exact one x hit (by simpa only [BitVec.add_assoc, addLiterals] using other)
          · obtain rfl := List.mem_singleton.mp among
            exact two x (part x hit) other)
      have apartFrame : Apart (u 2 + 18446744073709551560#64, 56) (u 10 + 88#64, 8) :=
        away _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have apartArgs : Apart (u 2 + 8#64, 24) (u 10 + 88#64, 8) := apart _ List.mem_cons_self
      have back' : readLE heap' (u 2 + 18446744073709551560#64) 8 = u 1 :=
        ((keep (u 2 + 18446744073709551560#64, 8) _ List.mem_cons_self (by region) (by region)
          apartFrame).read (by region)).trans (by simp only [readMemory])
      cases at_ : t₁.entry ins[i].input.prevout with
      | none =>
        rw [at_] at last
        obtain ⟨failed, table', spent'⟩ := last
        go_run
        rw [ite_eq_right failed]
        go_run
        refine now.back (fun _ _ => rfl) (by with_reducible assumption) rfl
          (by simp only [↓readPut]) (by simp only [↓readPut, readKnown]) ?_
        intro made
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
        go_run 0xc4
        have moved : a + 8#64 = d + BitVec.ofNat 64 (8 * (i + 1)) := by
          rw [← at_a, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
        have lasting : ∀ s ∈ ws, Lasting G heap' s := fun s h =>
          (fr_ws s h).lasting mid_world (fun _ mem => nomatch mem)
        have after := now.less
          (w' := [(u 2 + 18446744073709551560#64, 56), (u 2 + 8#64, 24), (u 10 + 88#64, 8)])
          (l' := [(u 2 + 18446744073709551560#64, 56), (u 2 + 8#64, 24), (u 10 + 88#64, 8)])
          (n' := []) (d := max D E + 224) (k' := cacheSpendsCost G cost j N)
          (fun s mem => ⟨s, mem, .refl⟩) (fun s mem => ⟨s, mem, .refl⟩) (fun _ mem => nomatch mem)
          le_rfl (by rw [budget]; simp only [cacheSpendCost]; omega)
        have all := after.with_pool pool'
        have inner : Covered ([(u 2 + 18446744073709551560#64, 56), (u 2 + 8#64, 24),
            (u 10 + 88#64, 8)] ++ (ms' ++ es' ++ zs))
            ([(u 2 + 18446744073709551560#64, 56), (u 2 + 8#64, 24), (u 10 + 88#64, 8)] ++
              (ms' ++ es' ++ zs ++ ws)) := fun s mem =>
          ⟨s, (List.mem_append.mp mem).elim (List.mem_append_left _)
            (fun mem => List.mem_append_right _ (List.mem_append_left _ mem)), .refl⟩
        have clear : ∀ s ∈ [(u 2 + 18446744073709551560#64, 56), (u 2 + 8#64, 24),
            (u 10 + 88#64, 8)] ++ (ms' ++ es' ++ zs), Away s ws := fun s mem v' one => by
          rcases List.mem_append.mp mem with mem | mem
          · exact fresh_apart (fr_ws v' one)
              (fun x hit => mid_live x (now₀.held s mem x hit).live) away_nil
          rcases List.mem_append.mp mem with mem | mem
          · exact Apart.symm (ws_away v' one s mem)
          · exact Apart.symm (away_zs v' (List.mem_append_right _ one) s mem)
        have onward := all.keep (K := ws) lasting inner inner clear
        have cacheSlot : readLE heap' (u 2 + 8#64) 8 = u 10 :=
          ((keep (u 2 + 8#64, 8) (u 2 + 8#64, 24) (by simp) (by region) (by region)
            apartArgs).read (by region)).trans (by simp only [readMemory])
        have headerSlot : readLE heap' (u 2 + 24#64) 8 = u 12 :=
          ((keep (u 2 + 24#64, 8) (u 2 + 8#64, 24) (by simp) (by region) (by region)
            apartArgs).read (by region)).trans (by simp only [readMemory])
        have countSlot : readLE heap' (u 2 + 18446744073709551600#64) 8 =
            BitVec.ofNat 64 ins.length :=
          ((keep (u 2 + 18446744073709551600#64, 8) _ List.mem_cons_self (by region) (by region)
            apartFrame).read (by region)).trans (by simp only [readMemory])
        refine Leads.mono (ih (i + 1) (S.keep heap' ws) (ext.trans (extends_keep still)) _
          heap' ms' es'
          f' (t₁.consume ins[i].input.prevout) (n + 1) (coins ++ [e.coin]) (by omega) (by omega)
          ⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, coinsCode⟩ cache onward
          (fun s mem => pool'.away s (List.mem_append_left _ mem))
          (fun s mem => away_zs s (List.mem_append_left _ mem)) table' spent'
          ⟨back', cacheSlot, headerSlot, countSlot⟩ ?r2 ?r27 ?r5 ?r6 ?r7 ?r10 ?r12)
          fun state done => ?_
        case r2 => simp only [↓readPut]
        case r27 => simp only [↓readPut]
        case r5 => simp only [↓readPut]
        case r6 => simp only [↓readPut]; exact moved
        case r7 => simp only [↓readPut]; exact (BitVec.ofNat_add i 1).symm
        case r10 => simp only [↓readPut]
        case r12 => simp only [↓readPut]
        refine all.onward inner done fun result => ?_
        obtain ⟨t', taken, found, ms'', es'', f'', ws', run, iff, held, spent'', new, new', new'',
          fzs, aw, ww⟩ := result
        have live : ∀ s ∈ ws, ∀ x, Hits s x → G.heap.live heap' x := fun s h x hit =>
          (fr_ws s h x hit).2.2.1
        refine ⟨t', e.coin :: taken, found, ms'', es'', f'', ws ++ ws', ?run, iff, ?held, ?spent,
          fun s h => fresh_after (new s h) (fun o h => fresh_before (fr_ms o h) mid_live) now.live,
          fun s h => fresh_after (new' s h) (fun o h => fresh_before (fr_es o h) mid_live) now.live,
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
              done.live x (fr_ws s mem x hit).2.2.1,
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
    case at11 =>
      try simp only [↓readPut]
      exact read_still (now₀.stores (by go_side)).world.still own (by region)
    all_goals go_side

set_option maxRecDepth 65536 in
/-- The cache is at X10, the btcutil.Tx is at X11 and the header of the spent coins is at X12. A
coinbase spends nothing. -/
theorem leads_cacheSpendAll {tx : Tx} (rt : Runtime G) (errors : ErrorLibrary G)
    (lib : MapSliceLibrary G W D) (fetch : FetchLibrary G W E base cost) (blocks : BlockLibrary G)
    (gl : Globals G S) (type : Constant S btcdRV64OutPointTypeBase btcdRV64OutPointType)
    (spentType : Constant S btcdRV64SpentOutTypeBase btcdRV64SpentOutType)
    (code : CoinCode G.p m) (cache : Linked G.p BtcdCacheRV64.image m)
    (ready : Ready G S r m [(r 2 + 8#64, 24), (r 10 + 88#64, 8)] (ms ++ es ++ zs) (max D E + 280)
      (cacheSpendsCost G cost tx.body.inputs.val.length (n + tx.body.inputs.val.length)))
    (able : ∀ s ∈ ms ++ es ++ zs, Able G S s) (far : ∀ s ∈ ms ++ es, Away s zs)
    (args : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 24))
    (total : Owned G.p.readable G.p.writable 8 (r 10 + 88#64, 8))
    (db : Shown G.p.readable 8 (r 10, 8))
    (table : CoinsAt G S W m (r 10 + 24#64) ms es f t n) (box : BoxAt G S (r 11) tx)
    (few : tx.body.inputs.val.length < 2 ^ 31)
    (spent : SpentAt G S m (r 12) zs coins (room + (spentBy tx).length)) :
    Leads G.p G.lib ⟨btcdRV64CacheSpendAllBase, r, m⟩
      (Returned G ⟨btcdRV64CacheSpendAllBase, r, m⟩
        ([(r 2 + 8#64, 24), (r 10 + 88#64, 8)] ++ (ms ++ es ++ zs))
        (cacheSpendsCost G cost tx.body.inputs.val.length (n + tx.body.inputs.val.length))
        (CacheSpentAll G S W base m (r 10) (r 12) t (n + tx.body.inputs.val.length) room
          (if tx.Coinbase then [] else tx.body.spends) ms es zs coins)) := by
  have pool := ready.pool (l := []) (hs := ms ++ es ++ zs) able (fun _ _ _ mem => nomatch mem)
    (n := 56) (by omega) rfl
  have ready' := ready.known (l := []) (hs := ms ++ es ++ zs)
  have apart : Away (r 2 + 8#64, 24) [(r 10 + 88#64, 8)] := fun q one =>
    ready'.separate.1 q (List.mem_append_left _ one)
  have head := box.shown
  have head' := box.own
  have body := box.msg.shown
  have body' := box.msg.own
  have count := box.msg.ins.len
  have inputs := box.msg.inputs
  have many := slots_length tx
  simp only [BitVec.add_assoc, addLiterals] at count
  clear ready able
  have deeper := lib.runtime
  obtain ⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩ := code
  go_start 56
  replace now := now.widen (hs := ms ++ es ++ zs)
  simp only [subLiteral, List.cons_append, List.nil_append] at pool now
  go_run 0x2a
  refine leads_name (fun mid => (Now G S _ _ _ _ _ _ _ mid ∧ Pool G S _ _ _ _ mid) ∧
    (CoinsAt G S W mid (r 10 + 24#64) ms es f t n ∧
      SpentAt G S mid (r 12) zs coins (room + (spentBy tx).length)) ∧
    (CoinCode G.p mid ∧ Linked G.p BtcdCacheRV64.image mid) ∧
    readLE mid (r 2 + 18446744073709551560#64) 8 = r 1 ∧ readLE mid (r 2 + 8#64) 8 = r 10 ∧
    readLE mid (r 2 + 24#64) 8 = r 12)
    ⟨⟨now.stores ?_, pool.stores now.able ?_⟩, ⟨table.same lib.toCoinMapRules ?_ ?_,
      spent.same ?_⟩, ⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, cache⟩, ?_, ?_,
      ?_⟩ ?rest
  case rest =>
    clear now pool table spent jumps reads sigs scripts merkle sizes sanity code cache
    intro mid ⟨⟨now, pool⟩, ⟨table, spent⟩, ⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity,
      code⟩, cache⟩, back, saved, header⟩
    refine leads_cacheSpendTest (x := r 2) (v := r 10) (b := r 11) (h := r 12) blocks gl jumps
      cache now pool (by omega) frame args box ?top ?thread ?at10 ?at11 ?at12 saved header apart
      fun q heap top thread' at5 at10 at11 at12 now pool bytes back' saved' header' _ frozen => ?_
    case top => simp only [↓readPut]
    case thread => simp only [↓readPut]; try exact thread
    case at10 => simp only [↓readPut]
    case at11 => simp only [↓readPut]
    case at12 => simp only [↓readPut]
    replace table := table.same lib.toCoinMapRules
      (fun s mem => bytes s (List.mem_append_left _ (List.mem_append_left _ mem)))
      fun s mem => bytes s (List.mem_append_left _ (List.mem_append_right _ mem))
    replace spent := spent.same fun s mem => bytes s (List.mem_append_right _ mem)
    replace back := (back'.read (by region)).trans back
    replace saved := (saved'.read (by region)).trans saved
    replace header := (header'.read (by region)).trans header
    clear bytes back' saved' header'
    rv_transport frozen
    have still := now.world.still
    have msg : readLE heap (r 11) 8 = readLE S.start (r 11) 8 := read_still still head' .refl
    by_cases coinbase : tx.Coinbase
    · rw [ite_eq_left coinbase] at at5 ⊢
      go_run
      refine now.back (fun _ _ => rfl) (by with_reducible assumption) rfl
        (by simp only [↓readPut]) (by simp only [↓readPut, readKnown]) ?_
      intro made
      have held (s : Word × Nat) (mem : s ∈ ms ++ es ++ zs) :
          Fresh G m heap (ms ++ es ++ zs) s := fun x hit =>
        have among := pool.held s mem x hit
        ⟨(pool.able s mem x hit).1, (pool.able s mem x hit).2.1, among.live,
          fun _ => ⟨s, mem, hit⟩⟩
      have part (l : List (Word × Nat)) (sub : ∀ s ∈ l, s ∈ ms ++ es ++ zs) (s : Word × Nat)
          (mem : s ∈ l) : Fresh G m heap l s := fun x hit =>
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
    · rw [ite_eq_right coinbase] at at5 ⊢
      have data : readLE heap (readLE S.start (r 11) 8 + 8#64) 8 =
          S.data (readLE S.start (r 11) 8 + 8#64) :=
        read_still still body' (by region)
      have length : readLE heap (readLE S.start (r 11) 8 + 16#64) 8 =
          BitVec.ofNat 64 (slots tx).length :=
        (read_still still body' (by region)).trans count
      go_run 0xc4
      have stores : Changes [(r 2 + 18446744073709551560#64, 56)] heap
          (Btcd.RiscV.storeLE 8 heap (r 2 + 18446744073709551600#64)
            (BitVec.ofNat 64 (slots tx).length)) := by region
      have kept := pool.same (by region) stores
      obtain ⟨now, pool'⟩ := now.commit pool (stores.mono (by simp))
      generalize at_last : Btcd.RiscV.storeLE 8 heap (r 2 + 18446744073709551600#64)
        (BitVec.ofNat 64 (slots tx).length) = last at *
      have all := now.with_pool pool'
      have inner : Covered ([(r 2 + 18446744073709551560#64, 56), (r 2 + 8#64, 24),
          (r 10 + 88#64, 8)] ++ (ms ++ es ++ zs))
          ([(r 2 + 18446744073709551560#64, 56), (r 2 + 8#64, 24), (r 10 + 88#64, 8)] ++
            (ms ++ es ++ zs)) := fun s mem => ⟨s, mem, .refl⟩
      have restart := all.keep (K := []) (fun _ mem => nomatch mem) inner inner
        (fun _ _ _ mem => nomatch mem)
      have still' := now.world.still
      have spends : (slots tx).map (fun s => s.input.prevout) = tx.body.spends := by
        rw [TxBody.spends, ← slots_inputs, List.map_map]
        rfl
      have spendsAll : (spentBy tx).length = (slots tx).length := by
        rw [spentBy, ite_eq_right coinbase, ← spends, List.length_map]
      rw [spendsAll] at spent
      rw [← many] at restart all ⊢
      have away0 : Away (r 2 + 18446744073709551560#64, 56)
          [(r 2 + 8#64, 24), (r 10 + 88#64, 8)] := fun q one => by
        simpa only [subLiteral] using away q (List.mem_append_left _ one)
      have fill := leads_cacheSpendEach (ins := slots tx) (u := r)
        (d := S.data (readLE S.start (r 11) 8 + 8#64)) (S₀ := S) (W := W) (base := base)
        (room := room) (zs := zs) (N := n + (slots tx).length) rt errors lib fetch type spentType
        inputs (by omega) db link thread frame args total away0 apart (slots tx).length 0
        (S.keep last []) (extends_keep still')
      refine Leads.mono (fill _ last ms es f t n coins (by omega) (by omega)
        ⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩ cache restart pool'.away
        (fun s mem => far s mem)
        ((extends_keep still').coins (table.same lib.toCoinMapRules
          (fun s mem => kept s (List.mem_append_left _ (List.mem_append_left _ mem)))
          fun s mem => kept s (List.mem_append_left _ (List.mem_append_right _ mem))))
        ((extends_keep still').spentAt (spent.same fun s mem =>
          kept s (List.mem_append_right _ mem)))
        ?slots ?q2 ?q27 ?q5 ?q6 ?q7 ?q10 ?q12) fun state done => ?_
      case slots =>
        rw [← at_last]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [readMemory]
      case q2 => simp only [↓readPut]; try exact top
      case q27 => simp only [↓readPut]; try exact thread'
      case q5 => simp only [↓readPut]
      case q6 => simp only [↓readPut, Nat.mul_zero, BitVec.add_zero]
      case q7 => simp only [↓readPut]
      case q10 => simp only [↓readPut]; try exact at10
      case q12 => simp only [↓readPut]; try exact at12
      rw [List.drop_zero, spends] at done
      refine all.onward inner done fun result => ?_
      obtain ⟨t', taken, ok, ms', es', f', ws, run, iff, held, spent', new, new', new'', fzs, aw,
        ww⟩ := result
      rw [keep_keep, List.nil_append] at held spent'
      exact ⟨t', taken, ok, ms', es', f', ws, run, iff, held, spent',
        fun s h => fresh_before (new s h) now.live, fun s h => fresh_before (new' s h) now.live,
        fun s h => fresh_before (new'' s h) now.live, fun s h => fresh_before (fzs s h) now.live,
        aw, ww⟩
  case refine_3 =>
    refine fun s mem => pool.same (w := [(r 2 + 18446744073709551560#64, 56), (r 2 + 8#64, 24),
      (r 10 + 88#64, 8)]) ?_ ?_ s
      (List.mem_append_left _ (List.mem_append_left _ mem)) <;> go_side
  case refine_4 =>
    refine fun s mem => pool.same (w := [(r 2 + 18446744073709551560#64, 56), (r 2 + 8#64, 24),
      (r 10 + 88#64, 8)]) ?_ ?_ s
      (List.mem_append_left _ (List.mem_append_right _ mem)) <;> go_side
  case refine_5 =>
    refine fun s mem => pool.same (w := [(r 2 + 18446744073709551560#64, 56), (r 2 + 8#64, 24),
      (r 10 + 88#64, 8)]) ?_ ?_ s (List.mem_append_right _ mem) <;> go_side
  all_goals first | simp only [readMemory] | go_side

end BtcLean.Impl.ISA.RV64.Chain
