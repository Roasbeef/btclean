import BtcLean.Impl.ISA.RV64.Chain.BtcdCacheSpendEnd
import BtcLean.Impl.ISA.RV64.Chain.CoinCode
import BtcLean.Impl.ISA.RV64.Chain.Go.FetchOne
import BtcLean.Impl.ISA.RV64.Chain.Go.Resume

/-!
  # Spending one input in btcd's coin cache on RV64

  `addTxIn` looks for the outpoint. It returns an error for a coin that neither the cache nor
  the database has. Otherwise it appends the coin to the spent coins and consumes the entry.

  Checked claims:
  * `leads_cacheSpend`: what `(*utxoCache).addTxIn` does to the cache and the spent coins.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {W : CoinMapView} {r : Nat → Word} {m : Memory}
  {f : List (BitVec 8) → Option Word} {t : CoinTable} {n D E depth k : Nat} {sp : Word}
  {room : Nat} {ms es zs w l new : List (Word × Nat)} {o : OutPoint} {base : OutPoint → Option Coin}
  {cost : Nat → Nat} {A : Activation} {post : State → Prop} {coins : List Coin} {m' : Memory}

/-- What a call of the cache's `addTxIn` takes from the heap. -/
abbrev cacheSpendCost (G : Program) (cost : Nat → Nat) (n : Nat) : Nat := cost n + 3 * G.fee

/-- What `addTxIn` leaves behind for the outpoint `o`. The cache is at `v`, and `h` is the
header of the spent coins. btcd had the table `t` with at most `n` keys and the spent coins
`coins`, and they have room for `room` more after this one. -/
def CacheSpent (G : Program) (S : Given) (W : CoinMapView) (base : OutPoint → Option Coin)
    (start : Memory) (v h : Word) (t : CoinTable) (n room : Nat) (o : OutPoint)
    (ms es zs : List (Word × Nat)) (coins : List Coin) (q : Nat → Word) (heap : Memory) : Prop :=
  ∃ t' ms' es' f' ws, t.Fetched base o t' ∧
    (∀ s ∈ ms', Fresh G start heap ms s) ∧ (∀ s ∈ es', Fresh G start heap es s) ∧
    (∀ s ∈ ws, Fresh G start heap [] s) ∧ (∀ s ∈ ms' ++ es' ++ ws, Away s zs) ∧
    (∀ s ∈ ws, Away s (ms' ++ es')) ∧ (∀ s ∈ zs, Fresh G start heap zs s) ∧
    match t'.entry o with
    | none => q 10 ≠ 0#64 ∧
        CoinsAt G (S.keep heap ws) W heap (v + 24#64) ms' es' f' t' (n + 1) ∧
        SpentAt G (S.keep heap ws) heap h zs coins (room + 1)
    | some e => q 10 = 0#64 ∧ q 11 = 0#64 ∧
        CoinsAt G (S.keep heap ws) W heap (v + 24#64) ms' es' f' (t'.consume o) (n + 1) ∧
        SpentAt G (S.keep heap ws) heap h zs (coins ++ [e.coin]) room

/-- A call of `fetchEntries` for one outpoint. The new ranges of the map, the new entries and
the slice replace the ranges of the map and of the entries. -/
private theorem leads_callFetch (fetch : FetchLibrary G W E base cost)
    (now : Now G S A sp depth w l new k m) (pool : Pool G S A sp l (ms ++ es) m)
    (other : Pool G S A sp l zs m) (apart : ∀ s ∈ ms ++ es, Away s zs)
    (table : CoinsAt G S W m' (r 10 + 24#64) ms es f t n) (stores : Changes w m m')
    (link : (r 1).toNat % 2 = 0) (top : r 2 = sp) (thread : r 27 = G.thread) (deep : E ≤ depth)
    (sub : Covered [(sp + 8#64, 32)] w) (use : Covered [(sp + 8#64, 32)] l)
    (copy : Covered [(r 11, 36)] l) (sep : Apart (sp + 8#64, 32) (r 11, 36))
    (inner : Covered w l) (cheap : cost n ≤ k)
    (args : Owned G.p.readable G.p.writable 8 (sp + 8#64, 32))
    (key : keyAt m' (r 11) 36 = spendKey o) (one : r 12 = 1#64)
    (next : ∀ q heap, q 2 = sp → q 27 = G.thread → Now G S A sp depth w l new k m' →
      Now G S A sp depth w l new (k - cost n) heap → Still S.I S.start heap →
      Spares l [(sp + 8#64, 32)] m' heap →
      Pool G S A sp l zs heap ∧ (∀ s ∈ zs, Same s m heap) ∧ q 11 = 1#64 ∧ q 13 = 0#64 ∧
        (∃ ms' es' f' t' vs, Pool G S A sp l (ms' ++ es' ++ vs) heap ∧
          (∀ s ∈ ms' ++ es' ++ vs, Away s zs) ∧ (∀ s ∈ ms', Fresh G A.mem heap ms s) ∧
          (∀ s ∈ es', Fresh G A.mem heap es s) ∧ (∀ s ∈ vs, Fresh G A.mem heap [] s) ∧
          (∀ s ∈ vs, Away s (ms' ++ es')) ∧
          CoinsAt G (S.keep heap vs) W heap (r 10 + 24#64) ms' es' f' t' (n + 1) ∧
          t.Fetched base o t' ∧ (q 10, 8) ∈ vs ∧ Shown G.p.readable 8 (q 10, 8) ∧
          readLE heap (q 10) 8 = (f' (spendKey o)).getD 0#64) →
      Frozen G.p m' heap → Leads G.p G.lib ⟨r 1, q, heap⟩ post) :
    Leads G.p G.lib ⟨0x2f4c78#64, r, m'⟩ post := by
  subst top
  have ready := now.ready_pool pool stores link rfl thread sub use (qs := [(r 11, 36)]) copy
    deep cheap ⟨fun s mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact sep, trivial⟩
  refine leads_renew (rs := [(r 2 + 8#64, 32)]) now pool other apart
    (fetch.fetch S r m' ms es f t n o ready pool.able args table key one) stores rfl thread sub
    use inner cheap fun q heap top thread was after still spares out frozen => ?_
  obtain ⟨renew, other, same, at11, at13, ms', es', f', t', vs, one', two, three, four, table',
    fetched, slot, shown, read⟩ := out
  have earlier {old : List (Word × Nat)} {s : Word × Nat} (h : Fresh G m' heap old s) :
      Fresh G A.mem heap old s := fun x hit =>
    ⟨(h x hit).1, (h x hit).2.1, (h x hit).2.2.1, fun use => (h x hit).2.2.2 (was.live x use)⟩
  have ⟨maps, away, _⟩ := renew (ms' ++ es' ++ vs) fun s mem => by
    rcases List.mem_append.mp mem with mem | mem
    · rcases List.mem_append.mp mem with mem | mem
      · exact (one' s mem).more (List.subset_append_left _ _)
      · exact (two s mem).more (List.subset_append_right _ _)
    · exact (three s mem).more (List.nil_subset _)
  exact next q heap top thread was after still spares ⟨other, same, at11, at13, ms', es', f', t',
    vs, maps, away, fun s mem => earlier (one' s mem), fun s mem => earlier (two s mem),
    fun s mem => earlier (three s mem), four, table', fetched, slot, shown, read⟩ frozen

/-- A range that is in use and that the call did not give up stays as it was. -/
private theorem fresh_self {m₀ m₁ : Memory} {old list : List (Word × Nat)} {s : Word × Nat}
    (h : Fresh G m₀ m₁ old s) (mem : s ∈ list) : Fresh G m₀ m₁ list s := fun x hit =>
  ⟨(h x hit).1, (h x hit).2.1, (h x hit).2.2.1, fun _ => ⟨s, mem, hit⟩⟩

set_option maxRecDepth 65536 in
/-- The spent coins have the coin of the entry at `a`. The end of the function gives the
result. -/
private theorem leads_cacheSpendJoin {u q : Nat → Word} {start heap mid : Memory} {a : Word}
    {e : CoinEntry} {t' : CoinTable} {ms' es' vs : List (Word × Nat)}
    {f' : List (BitVec 8) → Option Word} (lib : MapSliceLibrary G W D)
    (cache : Linked G.p BtcdCacheRV64.image mid)
    (jumps : Linked G.p BtcdJumpsRV64.image mid)
    (now : Now G S
      ⟨u 2, [(u 2 + 8#64, 24), (u 10 + 88#64, 8)] ++ (ms ++ es ++ zs), cacheSpendCost G cost n,
        start⟩ (u 2 + 18446744073709551392#64) depth
      (cacheSpendHolds (u 2) (u 10)) (cacheSpendHolds (u 2) (u 10)) new k mid)
    (pool : Pool G S
      ⟨u 2, [(u 2 + 8#64, 24), (u 10 + 88#64, 8)] ++ (ms ++ es ++ zs), cacheSpendCost G cost n,
        start⟩ (u 2 + 18446744073709551392#64) (cacheSpendHolds (u 2) (u 10)) ms' mid)
    (other : Pool G S
      ⟨u 2, [(u 2 + 8#64, 24), (u 10 + 88#64, 8)] ++ (ms ++ es ++ zs), cacheSpendCost G cost n,
        start⟩ (u 2 + 18446744073709551392#64) (cacheSpendHolds (u 2) (u 10))
      (es' ++ vs ++ zs) mid)
    (deep : D ≤ depth)
    (frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551392#64, 224))
    (args : Owned G.p.readable G.p.writable 8 (u 2 + 8#64, 24))
    (total : Owned G.p.readable G.p.writable 8 (u 10 + 88#64, 8))
    (away : Away (u 2 + 18446744073709551392#64, 224) [(u 2 + 8#64, 24), (u 10 + 88#64, 8)])
    (db : Shown G.p.readable 8 (u 10, 8)) (shown : Shown G.p.readable 8 (u 11, 36))
    (own : Within S.I (u 11, 36)) (key : keyAt S.start (u 11) 36 = spendKey o)
    (fetched : t.Fetched base o t') (first : ∀ s ∈ ms', Fresh G start heap ms s)
    (second : ∀ s ∈ es', Fresh G start heap es s) (third : ∀ s ∈ vs, Fresh G start heap [] s)
    (far : ∀ s ∈ ms' ++ es' ++ vs, Away s zs) (side : ∀ s ∈ vs, Away s (ms' ++ es'))
    (before : Still S.I S.start heap) (loaded : ∀ s ∈ vs, Same s heap mid)
    (mem : (a, 40) ∈ es') (entry : CoinEntryAt G (S.keep heap vs) mid a e)
    (table : CoinsAt G (S.keep heap vs) W mid (u 10 + 24#64) ms' es' f' t' (n + 1))
    (at_ : t'.entry o = some e) (map : f' (spendKey o) = some a)
    (spent : SpentAt G (S.keep heap vs) mid h zs (coins ++ [e.coin]) room)
    (link : (u 1).toNat % 2 = 0) (thread' : u 27 = G.thread)
    (top : q 2 = u 2 + 18446744073709551392#64) (thread : q 27 = G.thread) (at5 : q 5 = a)
    (back : readLE mid (u 2 + 18446744073709551392#64) 8 = u 1)
    (self : readLE mid (u 2 + 8#64) 8 = u 10) (input : readLE mid (u 2 + 16#64) 8 = u 11)
    (slot : readLE mid (u 2 + 18446744073709551592#64) 8 = a) :
    Leads G.p G.lib ⟨0x2f5832#64, q, mid⟩
      (Returned G ⟨btcdRV64CacheSpendBase, u, start⟩
        ([(u 2 + 8#64, 24), (u 10 + 88#64, 8)] ++ (ms ++ es ++ zs)) (cacheSpendCost G cost n)
        (CacheSpent G S W base start (u 10) h t n room o ms es zs coins)) := by
  have apart : ∀ s ∈ ms', Away s (es' ++ vs ++ zs) := fun s one q there => by
    rcases List.mem_append.mp there with there | there
    · rcases List.mem_append.mp there with there | there
      · exact table.far s one q there
      · exact Apart.symm (side q there s (List.mem_append_left _ one))
    · exact far s (by simp [one]) q there
  refine leads_cacheSpendEnd (t := t') (es := es') (ks := es' ++ vs ++ zs) (S' := S.keep heap vs)
    (v := u 10) lib cache jumps now pool other apart deep frame args total away db shown own key mem
    (fun s one => by simp [one]) entry table at_ map link thread' top thread at5 back self input
    slot fun q last ms'' f'' zero one still' same' away'' new'' pool' table' => ?_
  have clear (s : Word × Nat) (one : s ∈ vs) : Apart s (a, 40) :=
    side s one _ (List.mem_append_right _ mem)
  have clear' (s : Word × Nat) (one : s ∈ zs) : Apart s (a, 40) :=
    Apart.symm (far _ (by simp [mem]) s one)
  have loaded' : ∀ s ∈ vs, Same s heap last := fun s here =>
    same_trans (loaded s here) (same' s (by simp [here]) (clear s here))
  have wider : Extends (S.keep heap vs) (S.keep last vs) :=
    extends_more before still' (fun s here => ⟨s, here, .refl⟩) loaded'
  refine ⟨t', ms'', es', f'', vs, fetched, fun s here x hit => ?_,
    fun s here => (second s here).last (pool'.held s (by simp [here])),
    fun s here => (third s here).last (pool'.held s (by simp [here])), fun s here => ?_,
    fun s here t mem' => ?_,
    fun s here => fresh_self (pool'.fresh start s (by simp [here])) here, ?_⟩
  · have new := new'' s here x hit
    refine ⟨new.1, new.2.1, new.2.2.1, fun use => ?_⟩
    obtain ⟨o, mem, other⟩ := new.2.2.2 use
    exact (first o mem x other).2.2.2 use
  · rcases List.mem_append.mp here with here | here
    · rcases List.mem_append.mp here with here | here
      · exact fun t mem' => away'' s here t (List.mem_append_right _ mem')
      · exact far s (by simp [here])
    · exact far s (by simp [here])
  · rcases List.mem_append.mp mem' with mem' | mem'
    · exact Apart.symm (away'' t mem' s (by simp [here]))
    · exact side s here t (List.mem_append_right _ mem')
  · rw [at_]
    exact ⟨zero, one, wider.coins table', wider.spentAt
      (spent.same fun s here => same' s (by simp [here]) (clear' s here))⟩

set_option maxRecDepth 65536 in
/-- The cache is at X10, the outpoint at X11 and the header of the spent coins at X12, which
may be nil. btcd looks for the outpoint. It fails if it finds no coin. Otherwise it appends the
coin to the spent coins and consumes the entry. -/
theorem leads_cacheSpend (rt : Runtime G) (errors : ErrorLibrary G)
    (lib : MapSliceLibrary G W D) (fetch : FetchLibrary G W E base cost)
    (type : Constant S btcdRV64OutPointTypeBase btcdRV64OutPointType)
    (spentType : Constant S btcdRV64SpentOutTypeBase btcdRV64SpentOutType)
    (code : CoinCode G.p m) (cache : Linked G.p BtcdCacheRV64.image m)
    (ready : Ready G S r m [(r 2 + 8#64, 24), (r 10 + 88#64, 8)] (ms ++ es ++ zs)
      (max D E + 224) (cacheSpendCost G cost n))
    (able : ∀ s ∈ ms ++ es ++ zs, Able G S s) (far : ∀ s ∈ ms ++ es, Away s zs)
    (args : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 24))
    (total : Owned G.p.readable G.p.writable 8 (r 10 + 88#64, 8))
    (db : Shown G.p.readable 8 (r 10, 8))
    (table : CoinsAt G S W m (r 10 + 24#64) ms es f t n)
    (shown : Shown G.p.readable 8 (r 11, 36)) (own : Within S.I (r 11, 36))
    (key : keyAt m (r 11) 36 = spendKey o) (spent : SpentAt G S m (r 12) zs coins (room + 1)) :
    Leads G.p G.lib ⟨btcdRV64CacheSpendBase, r, m⟩
      (Returned G ⟨btcdRV64CacheSpendBase, r, m⟩
        ([(r 2 + 8#64, 24), (r 10 + 88#64, 8)] ++ (ms ++ es ++ zs)) (cacheSpendCost G cost n)
        (CacheSpent G S W base m (r 10) (r 12) t n room o ms es zs coins)) := by
  have enough : cacheSpendCost G cost n = cost n + 3 * G.fee := rfl
  have pool := ready.pool (l := []) (hs := ms ++ es ++ zs) able (fun _ _ _ mem => nomatch mem)
    (n := 224) (by omega) rfl
  have ready' := ready.known (l := []) (hs := ms ++ es ++ zs)
  clear ready able
  obtain ⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩ := code
  go_start 224
  have thread0 : r 27 = G.thread := by assumption
  replace now := now.widen (hs := ms ++ es ++ zs)
  simp only [subLiteral, List.cons_append, List.nil_append] at pool now
  have input : keyAt S.start (r 11) 36 = spendKey o :=
    (key_same fun x hit => (now.world.still x (own x hit)).symm).trans key
  go_run
  have ⟨both, others⟩ := pool.split
  refine leads_callFetch (o := o) (t := t) (f := f) (n := n) fetch now both others far ?table
    ?stores ?link ?top ?thread ?deep ?sub ?use ?copy ?sep ?inner ?cheap ?argsOwn ?key ?one ?rest
  case table =>
    refine table.same lib.toCoinMapRules (fun s mem => ?_) fun s mem => ?_
    · exact (both.same (w := [(r 2 + 18446744073709551392#64, 224), (r 2 + 8#64, 24)])
        (by go_side) (by region))
        s (List.mem_append_left _ mem)
    · exact (both.same (w := [(r 2 + 18446744073709551392#64, 224), (r 2 + 8#64, 24)])
        (by go_side) (by region))
        s (List.mem_append_right _ mem)
  case key =>
    simp only [↓readPut]
    refine .trans ?_ input
    refine keyAt_copy (copy_halves (n := 9) fun k lt => ?_)
    interval_cases k <;> simp only [Nat.reduceMul, BitVec.add_assoc, addLiterals, readMemory,
      BitVec.add_zero] <;> exact half_copied _ _
  case rest =>
    intro q heap top thread was now still spares ⟨others', same, at11, at13, ms', es', f', t', vs,
      maps, away', first, second, third, side, table', fetched, slot, shown', read⟩ frozen
    rv_transport frozen
    simp only [↓readPut]
    have keep (s : Word × Nat) (part : Part s (r 2 + 18446744073709551392#64, 224))
        (off : Apart s (r 2 + 18446744073709551400#64, 32)) : Same s _ heap := fun x hit =>
      spares _ (List.mem_cons_self) x (part x hit) (outside_iff.mpr fun q one other => by
        obtain rfl := List.mem_singleton.mp one
        exact off x hit (by simpa only [BitVec.add_assoc, addLiterals] using other))
    have args' : Same (r 2 + 8#64, 24) _ heap := fun x hit =>
      spares (r 2 + 8#64, 24) (by simp) x hit (outside_iff.mpr fun q one other => by
        obtain rfl := List.mem_singleton.mp one
        have far' : Apart (r 2 + 8#64, 24) (r 2 + 18446744073709551400#64, 32) := by region
        exact far' x hit (by simpa only [BitVec.add_assoc, addLiterals] using other))
    have back : readLE heap (r 2 + 18446744073709551392#64) 8 = r 1 :=
      ((keep (r 2 + 18446744073709551392#64, 8) (by region) (by region)).read (by region)).trans
        (by simp only [readMemory])
    have self : readLE heap (r 2 + 8#64) 8 = r 10 :=
      (args'.read (by region)).trans (by simp only [readMemory])
    have input' : readLE heap (r 2 + 16#64) 8 = r 11 :=
      (args'.read (by region)).trans (by simp only [readMemory])
    have third' : readLE heap (r 2 + 24#64) 8 = r 12 :=
      (args'.read (by region)).trans (by simp only [readMemory])
    clear spares keep args'
    go_run
    have look := table'.look o
    cases at_ : t'.entry o with
    | none =>
      rw [at_] at look
      rw [ite_eq_left look]
      refine leads_cacheLost (u := r) (o := r 11) (v := r 10) rt errors type jumps cache sanity
        code now (maps.join others') (by have := lib.runtime; omega) (by omega) frame args
        away shown own link thread0 ?htop ?hthread back input'
        fun q last nonzero still' same' pool' => ⟨t', ms', es', f', vs, fetched,
          fun s h => (first s h).last (pool'.held s (by simp [h])),
          fun s h => (second s h).last (pool'.held s (by simp [h])),
          fun s h => (third s h).last (pool'.held s (by simp [h])), away', side,
          fun s h => fresh_self (pool'.fresh m s (by simp [h])) h, by
            rw [at_]
            refine ⟨nonzero, ?_, ?_⟩
            · exact (extends_more still still' (fun s h => ⟨s, h, .refl⟩)
                fun s h => same' s (by simp [h])).coins (table'.same lib.toCoinMapRules
                (fun s h => same' s (by simp [h])) fun s h => same' s (by simp [h]))
            · exact (extends_keep still').spentAt
                (spent.same fun s h => same_trans (same s h) (same' s (by simp [h])))⟩
      all_goals simp only [↓readPut]
    | some e =>
      rw [at_] at look
      obtain ⟨mem, at_f, entry⟩ := look
      generalize at_a : (f' (spendKey o)).getD 0#64 = a at mem at_f entry ⊢
      rw [ite_eq_right entry.some]
      go_run
      generalize memory : Btcd.RiscV.storeLE 8 heap (r 2 + 18446744073709551592#64) a = mid at *
      have stores : Changes [(r 2 + 18446744073709551392#64, 224)] heap mid := by
        rw [← memory]
        region
      have off : ∀ s ∈ ms' ++ es' ++ vs ++ zs, Same s heap mid := fun s here =>
        same_off stores (away_cons ((maps.join others').away s here _ List.mem_cons_self)
          away_nil)
      have slot' : readLE mid (r 2 + 18446744073709551592#64) 8 = a := by
        rw [← memory]
        simp only [readMemory]
      have back' : readLE mid (r 2 + 18446744073709551392#64) 8 = r 1 := by
        rw [← memory]
        simp only [readMemory]
      have self' : readLE mid (r 2 + 8#64) 8 = r 10 := by
        rw [← memory]
        simp only [readMemory]
      have input'' : readLE mid (r 2 + 16#64) 8 = r 11 := by
        rw [← memory]
        simp only [readMemory]
      have header : readLE mid (r 2 + 24#64) 8 = r 12 := by
        rw [← memory]
        simp only [readMemory]
      obtain ⟨now', both'⟩ := now.commit (maps.join others') (stores.mono (by simp))
      have ⟨maps', zs'⟩ := both'.split
      have entry' : CoinEntryAt G (S.keep heap vs) mid a e :=
        entry.same (off _ (by simp [mem]))
      have table'' : CoinsAt G (S.keep heap vs) W mid (r 10 + 24#64) ms' es' f' t' (n + 1) :=
        table'.same lib.toCoinMapRules (fun s here => off s (by simp [here]))
          fun s here => off s (by simp [here])
      have loaded : ∀ s ∈ vs, Same s heap mid := fun s here => off s (by simp [here])
      have apart : ∀ s ∈ ms' ++ es' ++ vs, Away s zs := away'
      have again := both'
      rw [List.append_assoc ms' es' vs, List.append_assoc ms' (es' ++ vs) zs] at again
      have ⟨maps'', rest⟩ := again.split
      rcases spent with ⟨zero, rfl⟩ | ⟨d, N, rfl, slice⟩
      · rw [ite_eq_left zero]
        refine leads_cacheSpendJoin (u := r) (heap := heap) (a := a) (e := e) (t' := t')
          (ms' := ms') (es' := es') (vs := vs) (f' := f') lib cache jumps now' maps'' rest ?deep2
          frame
          args total away db shown own input fetched first second third apart side still loaded
          mem entry' table'' at_ at_f (.inl ⟨zero, rfl⟩) link thread0 ?htop2 ?hthread2 ?hat5 back'
          self' input'' slot'
        case deep2 => omega
        all_goals simp only [↓readPut]
      · rw [ite_eq_right slice.some]
        have sliced : SpentSlice G (S.keep heap vs) mid (r 12) d coins (room + 1) N :=
          (slice.same fun s here => same_trans (same s here) (off s (by simp [here]))).extend
            (extends_keep still)
        refine leads_cacheSpentPush (S' := S.keep heap vs) (u := r) (v := r 10) (a := a) (e := e)
          (h := r 12) (d := d) (l := coins) rt spentType jumps cache now' maps' zs' apart
          (by have := lib.runtime; omega) frame args away (by simp [mem]) entry' sliced ?top1
          ?thread1 ?at51 ?at61 slot' header
          fun q' last top' thread'' at5' cache' jumps' now'' pool'' same'' slice' slots => ?_
        case top1 => simp only [↓readPut]
        case thread1 => simp only [↓readPut]
        case at51 => simp only [↓readPut]
        case at61 => simp only [↓readPut]
        have last' := pool''
        rw [List.append_assoc ms' es' vs, List.append_assoc ms' (es' ++ vs)] at last'
        have ⟨maps₃, rest₃⟩ := last'.split
        refine leads_cacheSpendJoin (u := r) (heap := heap) (a := a) (e := e) (t' := t')
          (ms' := ms') (es' := es') (vs := vs) (f' := f') lib cache' jumps' now'' maps₃ rest₃
          (by omega) frame args total away db shown own input fetched first second third apart side
          still (fun s here => same_trans (loaded s here) (same'' s (by simp [here]))) mem
          (entry'.same (same'' _ (by simp [mem])))
          (table''.same lib.toCoinMapRules (fun s here => same'' s (by simp [here]))
            fun s here => same'' s (by simp [here]))
          at_ at_f (.inr ⟨d, N, rfl, slice'⟩) link thread0 top' thread'' at5'
          (((slots (r 2 + 18446744073709551392#64, 8) (by simp)).read (by region)).trans back')
          (((slots (r 2 + 8#64, 24) (by simp)).read (by region)).trans self')
          (((slots (r 2 + 8#64, 24) (by simp)).read (by region)).trans input'')
          (((slots (r 2 + 18446744073709551592#64, 8) (by simp)).read (by region)).trans slot')
  all_goals first | (simp only [↓readPut]; done) | go_side

end BtcLean.Impl.ISA.RV64.Chain
