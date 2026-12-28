import BtcLean.Impl.ISA.RV64.Chain.BtcdCacheSpend
import BtcLean.Impl.ISA.X86.Chain.BtcdCacheSpendEnd
import BtcLean.Impl.ISA.X86.Chain.Go.FetchOne

/-!
  # Spending one input in btcd's coin cache on x86-64

  `addTxIn` looks for the outpoint. It returns an error for a coin that neither the cache nor
  the database has. Otherwise it appends the coin to the spent coins and consumes the entry.

  Checked claims:
  * `leads_cacheSpend`: what `(*utxoCache).addTxIn` does to the cache and the spent coins.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Able Activation CoinEntryAt CoinMapView CoinsAt Constant Fresh Given
  Now Pool SpentAt SpentSlice extends_keep extends_more keyAt key_same same_off same_trans
  spendKey)
open BtcLean.Impl.ISA.RV64.Wide (Keeps Frozen)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {W : CoinMapView} {r : Nat → Word} {m : Memory}
  {f : List (BitVec 8) → Option Word} {t : CoinTable} {n D E depth k : Nat} {sp : Word}
  {room : Nat} {ms es zs w l new : List (Word × Nat)} {o : OutPoint} {base : OutPoint → Option Coin}
  {cost : Nat → Nat} {A : Activation} {post : State → Prop} {coins : List Coin} {m' : Memory}
  {g g₀ : Flags} {fs : Word}

/-- What a call of the cache's `addTxIn` takes from the heap. -/
abbrev cacheSpendCost (G : Program) (cost : Nat → Nat) (n : Nat) : Nat := cost n + 3 * G.fee

/-- What `addTxIn` leaves behind for the outpoint `o`. The cache is at `v`, and `h` is the
header of the spent coins. btcd had the table `t` with at most `n` keys and the spent coins
`coins`, and they have room for `room` more after this one. -/
def CacheSpent (G : Program) (S : Given) (W : CoinMapView) (base : OutPoint → Option Coin)
    (start : Memory) (v h : Word) (t : CoinTable) (n room : Nat) (o : OutPoint)
    (ms es zs : List (Word × Nat)) (coins : List Coin) (q : Nat → Word) (heap : Memory) : Prop :=
  ∃ t' ms' es' f' ws, t.Fetched base o t' ∧
    (∀ s ∈ ms', Fresh G.base start heap ms s) ∧ (∀ s ∈ es', Fresh G.base start heap es s) ∧
    (∀ s ∈ ws, Fresh G.base start heap [] s) ∧ (∀ s ∈ ms' ++ es' ++ ws, Away s zs) ∧
    (∀ s ∈ ws, Away s (ms' ++ es')) ∧ (∀ s ∈ zs, Fresh G.base start heap zs s) ∧
    match t'.entry o with
    | none => q 0 ≠ 0#64 ∧
        CoinsAt G.base (S.keep heap ws) W heap (v + 24#64) ms' es' f' t' (n + 1) ∧
        SpentAt G.base (S.keep heap ws) heap h zs coins (room + 1)
    | some e => q 0 = 0#64 ∧ q 3 = 0#64 ∧
        CoinsAt G.base (S.keep heap ws) W heap (v + 24#64) ms' es' f' (t'.consume o) (n + 1) ∧
        SpentAt G.base (S.keep heap ws) heap h zs (coins ++ [e.coin]) room

/-- A call of `fetchEntries` for one outpoint. The new ranges of the map, the new entries and
the slice replace the ranges of the map and of the entries. -/
private theorem leads_callFetch (fetch : FetchLibrary G W E base cost)
    (now : Now G.base S A sp depth w l new k m) (pool : Pool G.base S A sp l (ms ++ es) m)
    (other : Pool G.base S A sp l zs m) (apart : ∀ s ∈ ms ++ es, Away s zs)
    (table : CoinsAt G.base S W m' (r 0 + 24#64) ms es f t n) (stores : Changes w m m')
    (link : Canonical (readLE m' sp 8)) (high : sp.toNat + 8 ≤ G.top)
    (clear : Away (sp, 8) [(sp + 8#64, 32)]) (forward : Forward r) (low_zero : r 46 = 0#64)
    (high_zero : r 47 = 0#64) (top : r 4 = sp) (thread : r 14 = G.thread) (deep : E ≤ depth)
    (sub : Covered [(sp + 8#64, 32)] w) (use : Covered [(sp + 8#64, 32)] l)
    (copy : Covered [(r 3, 36)] l) (sep : Apart (sp + 8#64, 32) (r 3, 36))
    (inner : Covered w l) (cheap : cost n ≤ k)
    (args : Owned (reads G.p) (writes G.p) 8 (sp + 8#64, 32))
    (key : keyAt m' (r 3) 36 = spendKey o) (one : r 1 = 1#64)
    (next : ∀ q g' heap, q 4 = r 4 + 8#64 → Keeps savedGo q r → Forward q →
      Now G.base S A sp depth w l new k m' →
      Now G.base S A sp depth w l new (k - cost n) heap → Still S.I S.start heap →
      Spares l [(sp + 8#64, 32)] m' heap →
      Pool G.base S A sp l zs heap ∧ (∀ s ∈ zs, Same s m heap) ∧ q 3 = 1#64 ∧ q 7 = 0#64 ∧
        (∃ ms' es' f' t' vs, Pool G.base S A sp l (ms' ++ es' ++ vs) heap ∧
          (∀ s ∈ ms' ++ es' ++ vs, Away s zs) ∧ (∀ s ∈ ms', Fresh G.base A.mem heap ms s) ∧
          (∀ s ∈ es', Fresh G.base A.mem heap es s) ∧ (∀ s ∈ vs, Fresh G.base A.mem heap [] s) ∧
          (∀ s ∈ vs, Away s (ms' ++ es')) ∧
          CoinsAt G.base (S.keep heap vs) W heap (r 0 + 24#64) ms' es' f' t' (n + 1) ∧
          t.Fetched base o t' ∧ (q 0, 8) ∈ vs ∧ Shown (reads G.p) 8 (q 0, 8) ∧
          readLE heap (q 0) 8 = (f' (spendKey o)).getD 0#64) →
      Frozen (user G.p) m' heap → Leads G.p G.lib ⟨readLE m' (r 4) 8, q, g', heap, fs⟩ post) :
    Leads G.p G.lib ⟨0x7c3aa0#64, r, g, m', fs⟩ post := by
  subst top
  have ready := ready_pool (G := G) now pool stores link high clear forward low_zero high_zero
    rfl thread sub use (qs := [(r 3, 36)]) copy deep cheap ⟨fun s mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact sep, trivial⟩
  refine leads_renew (rs := [(r 4 + 8#64, 32)]) now pool other apart
    (fetch.fetch S r g m' fs ms es f t n o ready pool.able args table key one) stores rfl sub use
    inner cheap fun q g' heap top same forward was after still spares out frozen => ?_
  obtain ⟨renew, other, bytes, at3, at7, ms', es', f', t', vs, one', two, three, four, table',
    fetched, slot, shown, read⟩ := out
  have earlier {old : List (Word × Nat)} {s : Word × Nat} (h : Fresh G.base m' heap old s) :
      Fresh G.base A.mem heap old s := fun x hit =>
    ⟨(h x hit).1, (h x hit).2.1, (h x hit).2.2.1, fun use => (h x hit).2.2.2 (was.live x use)⟩
  have ⟨maps, away, _⟩ := renew (ms' ++ es' ++ vs) fun s mem => by
    rcases List.mem_append.mp mem with mem | mem
    · rcases List.mem_append.mp mem with mem | mem
      · exact (one' s mem).more (List.subset_append_left _ _)
      · exact (two s mem).more (List.subset_append_right _ _)
    · exact (three s mem).more (List.nil_subset _)
  exact next q g' heap top same forward was after still spares ⟨other, bytes, at3, at7, ms', es',
    f', t', vs, maps, away, fun s mem => earlier (one' s mem), fun s mem => earlier (two s mem),
    fun s mem => earlier (three s mem), four, table', fetched, slot, shown, read⟩ frozen

/-- A range that is in use and that the call did not give up stays as it was. -/
private theorem fresh_self {m₀ m₁ : Memory} {old list : List (Word × Nat)} {s : Word × Nat}
    (h : Fresh G.base m₀ m₁ old s) (mem : s ∈ list) : Fresh G.base m₀ m₁ list s := fun x hit =>
  ⟨(h x hit).1, (h x hit).2.1, (h x hit).2.2.1, fun _ => ⟨s, mem, hit⟩⟩

set_option maxRecDepth 65536 in
/-- The spent coins have the coin of the entry at `a`. The end of the function gives the
result. -/
private theorem leads_cacheSpendJoin {u q : Nat → Word} {start heap mid : Memory} {a p h : Word}
    {e : CoinEntry} {t' : CoinTable} {ms' es' vs rs : List (Word × Nat)} {R : Nat}
    {f' : List (BitVec 8) → Option Word} (lib : MapSliceLibrary G W D)
    (cache : Linked G.p BtcdCacheAMD64.image mid)
    (ready : Ready G S u start [(u 4 + 8#64, 24), (u 0 + 88#64, 8)] rs R
      (cacheSpendCost G cost n))
    (big : 224 ≤ R) (frameMid : Midway G 216 u start q mid)
    (now : Now G.base S
      ⟨u 4, [(u 4 + 8#64, 24), (u 0 + 88#64, 8)] ++ (ms ++ es ++ zs), cacheSpendCost G cost n,
        start⟩ (u 4 + 18446744073709551392#64) depth
      (cacheSpendWrites (u 4) (u 0)) (cacheSpendHolds (u 4) (u 0)) new k mid)
    (pool : Pool G.base S
      ⟨u 4, [(u 4 + 8#64, 24), (u 0 + 88#64, 8)] ++ (ms ++ es ++ zs), cacheSpendCost G cost n,
        start⟩ (u 4 + 18446744073709551392#64) (cacheSpendHolds (u 4) (u 0)) ms' mid)
    (other : Pool G.base S
      ⟨u 4, [(u 4 + 8#64, 24), (u 0 + 88#64, 8)] ++ (ms ++ es ++ zs), cacheSpendCost G cost n,
        start⟩ (u 4 + 18446744073709551392#64) (cacheSpendHolds (u 4) (u 0))
      (es' ++ vs ++ zs) mid)
    (deep : D ≤ depth)
    (args : Owned (reads G.p) (writes G.p) 8 (u 4 + 8#64, 24))
    (total : Owned (reads G.p) (writes G.p) 8 (u 0 + 88#64, 8))
    (db : Shown (reads G.p) 8 (u 0, 8)) (shown : Shown (reads G.p) 8 (p, 36))
    (own : Within S.I (p, 36)) (key : keyAt S.start p 36 = spendKey o)
    (fetched : t.Fetched base o t') (first : ∀ s ∈ ms', Fresh G.base start heap ms s)
    (second : ∀ s ∈ es', Fresh G.base start heap es s)
    (third : ∀ s ∈ vs, Fresh G.base start heap [] s)
    (far : ∀ s ∈ ms' ++ es' ++ vs, Away s zs) (side : ∀ s ∈ vs, Away s (ms' ++ es'))
    (before : Still S.I S.start heap) (loaded : ∀ s ∈ vs, Same s heap mid)
    (mem : (a, 40) ∈ es') (entry : CoinEntryAt G.base (S.keep heap vs) mid a e)
    (table : CoinsAt G.base (S.keep heap vs) W mid (u 0 + 24#64) ms' es' f' t' (n + 1))
    (at_ : t'.entry o = some e) (map : f' (spendKey o) = some a)
    (spent : SpentAt G.base (S.keep heap vs) mid h zs (coins ++ [e.coin]) room)
    (at2 : q 2 = a) (self : readLE mid (u 4 + 8#64) 8 = u 0)
    (input : readLE mid (u 4 + 16#64) 8 = p)
    (slot : readLE mid (u 4 + 18446744073709551584#64) 8 = a) :
    Leads G.p G.lib ⟨0x7c47d9#64, q, g, mid, fs⟩
      (Returned G ⟨btcdAMD64CacheSpendBase, u, g₀, start, fs⟩
        ([(u 4 + 8#64, 24), (u 0 + 88#64, 8)] ++ (ms ++ es ++ zs)) (cacheSpendCost G cost n)
        (CacheSpent G S W base start (u 0) h t n room o ms es zs coins)) := by
  have apart : ∀ s ∈ ms', Away s (es' ++ vs ++ zs) := fun s one q there => by
    rcases List.mem_append.mp there with there | there
    · rcases List.mem_append.mp there with there | there
      · exact table.far s one q there
      · exact Apart.symm (side q there s (List.mem_append_left _ one))
    · exact far s (by simp [one]) q there
  refine leads_cacheSpendEnd (t := t') (es := es') (ks := es' ++ vs ++ zs) (S' := S.keep heap vs)
    (v := u 0) (p := p) lib cache ready big frameMid now pool other apart deep args total db shown
    own key mem (fun s one => by simp [one]) entry table at_ map at2 self input slot
    fun q last ms'' f'' zero one still' same' away'' new'' pool' table' => ?_
  have clear (s : Word × Nat) (one : s ∈ vs) : Apart s (a, 40) :=
    side s one _ (List.mem_append_right _ mem)
  have clear' (s : Word × Nat) (one : s ∈ zs) : Apart s (a, 40) :=
    Apart.symm (far _ (by simp [mem]) s one)
  have loaded' : ∀ s ∈ vs, Same s heap last := fun s here =>
    same_trans (loaded s here) (same' s (by simp [here]) (clear s here))
  have wider : RV64.Go.Extends (S.keep heap vs) (S.keep last vs) :=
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
/-- The cache is at RAX, the outpoint at RBX and the header of the spent coins at RCX, which
may be nil. btcd looks for the outpoint. It fails if it finds no coin. Otherwise it appends the
coin to the spent coins and consumes the entry. -/
theorem leads_cacheSpend (rt : Runtime G) (errors : ErrorLibrary G)
    (lib : MapSliceLibrary G W D) (fetch : FetchLibrary G W E base cost)
    (type : Constant S btcdAMD64OutPointTypeBase btcdAMD64OutPointType)
    (spentType : Constant S btcdAMD64SpentOutTypeBase btcdAMD64SpentOutType)
    (cache : Linked G.p BtcdCacheAMD64.image m)
    (ready : Ready G S r m [(r 4 + 8#64, 24), (r 0 + 88#64, 8)] (ms ++ es ++ zs)
      (max D E + 224) (cacheSpendCost G cost n))
    (able : ∀ s ∈ ms ++ es ++ zs, Able G.base S s) (far : ∀ s ∈ ms ++ es, Away s zs)
    (beside : ∀ s ∈ ms ++ es ++ zs, Away s [(r 4, 8)])
    (args : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 24))
    (total : Owned (reads G.p) (writes G.p) 8 (r 0 + 88#64, 8))
    (db : Shown (reads G.p) 8 (r 0, 8))
    (table : CoinsAt G.base S W m (r 0 + 24#64) ms es f t n)
    (shown : Shown (reads G.p) 8 (r 3, 36)) (own : Within S.I (r 3, 36))
    (key : keyAt m (r 3) 36 = spendKey o)
    (spent : SpentAt G.base S m (r 1) zs coins (room + 1)) :
    Leads G.p G.lib ⟨btcdAMD64CacheSpendBase, r, g, m, fs⟩
      (Returned G ⟨btcdAMD64CacheSpendBase, r, g, m, fs⟩
        ([(r 4 + 8#64, 24), (r 0 + 88#64, 8)] ++ (ms ++ es ++ zs)) (cacheSpendCost G cost n)
        (CacheSpent G S W base m (r 0) (r 1) t n room o ms es zs coins)) := by
  have enough : cacheSpendCost G cost n = cost n + 3 * G.fee := rfl
  have pool := ready.pool (l := []) (hs := ms ++ es ++ zs) able beside (n := 224) (by omega) rfl
  have ready' := ready.known (l := []) (hs := ms ++ es ++ zs)
  clear ready able beside
  have runtime := lib.runtime
  xgo_start 216
  replace now := now.widen (hs := ms ++ es ++ zs)
  simp only [subLiteral, List.cons_append, List.nil_append] at pool now
  have input : keyAt S.start (r 3) 36 = spendKey o :=
    (key_same fun x hit => (now.world.still x (own x hit)).symm).trans key
  xgo_run
  have ⟨both, others⟩ := pool.split
  refine leads_callFetch (o := o) (t := t) (f := f) (n := n) fetch now both others far ?table
    ?stores ?link ?high ?clear ?forward ?low ?high_ ?top ?thread ?deep ?sub ?use ?copy ?sep ?inner
    ?cheap ?argsOwn ?key ?one ?rest
  case table =>
    simp only [↓readPut]
    refine table.same lib.toCoinMapRules (fun s mem => ?_) fun s mem => ?_
    · exact (both.same (w := [(r 4 + 18446744073709551392#64, 224), (r 4 + 8#64, 24)])
        (by xgo_side) (by region))
        s (List.mem_append_left _ mem)
    · exact (both.same (w := [(r 4 + 18446744073709551392#64, 224), (r 4 + 8#64, 24)])
        (by xgo_side) (by region))
        s (List.mem_append_right _ mem)
  case key =>
    simp only [↓readPut]
    refine .trans ?_ input
    copy_outpoint
  case rest =>
    xgo_next q heap ⟨others', same, at3, at7, ms', es', f', t', vs, maps, away', first, second,
      third, side, table', fetched, slot, shown', read⟩
    have keep (s : Word × Nat) (part : Part s (r 4 + 18446744073709551392#64, 224))
        (off : Apart s (r 4 + 18446744073709551400#64, 32)) : Same s _ heap := fun x hit =>
      spares _ (List.mem_cons_self) x (part x hit) (outside_iff.mpr fun q one other => by
        obtain rfl := List.mem_singleton.mp one
        exact off x hit (by simpa only [BitVec.add_assoc, addLiterals] using other))
    have args' : Same (r 4 + 8#64, 24) _ heap := fun x hit =>
      spares (r 4 + 8#64, 24) (by simp) x hit (outside_iff.mpr fun q one other => by
        obtain rfl := List.mem_singleton.mp one
        have far' : Apart (r 4 + 8#64, 24) (r 4 + 18446744073709551400#64, 32) := by region
        exact far' x hit (by simpa only [BitVec.add_assoc, addLiterals] using other))
    have self : readLE heap (r 4 + 8#64) 8 = r 0 :=
      (args'.read (by region)).trans (by simp only [readMemory])
    have input' : readLE heap (r 4 + 16#64) 8 = r 3 :=
      (args'.read (by region)).trans (by simp only [readMemory])
    have third' : readLE heap (r 4 + 24#64) 8 = r 1 :=
      (args'.read (by region)).trans (by simp only [readMemory])
    have link' : readLE heap (r 4) 8 = readLE m (r 4) 8 := by
      have same' : Same (r 4, 8) _ heap := fun x hit =>
        spares (r 4, 8) (by simp) x hit (outside_iff.mpr fun q one other => by
          obtain rfl := List.mem_singleton.mp one
          have far' : Apart (r 4, 8) (r 4 + 18446744073709551400#64, 32) := by region
          exact far' x hit (by simpa only [BitVec.add_assoc, addLiterals] using other))
      exact (same'.read (by region)).trans (by simp only [readMemory])
    have base' : readLE heap (r 4 + 18446744073709551608#64) 8 = r 5 :=
      ((keep (r 4 + 18446744073709551608#64, 8) (by region) (by region)).read (by region)).trans
        (by simp only [readMemory])
    clear spares keep args'
    xgo_run
    have look := table'.look o
    cases at_ : t'.entry o with
    | none =>
      rw [at_] at look
      rw [ite_eq_left look]
      refine leads_cacheLost (u := r) (o := r 3) (v := r 0) rt errors type cache ready' ?big1
        ?mid1 now (maps.join others') (by omega) (by omega) args shown own input'
        fun q last nonzero still' same' pool' => ⟨t', ms', es', f', vs, fetched,
          fun s h => (first s h).last (pool'.held s (by simp [h])),
          fun s h => (second s h).last (pool'.held s (by simp [h])),
          fun s h => (third s h).last (pool'.held s (by simp [h])), away', side,
          fun s h => fresh_self (pool'.fresh m s (by simp [h])) h, by
            rw [at_]
            refine ⟨nonzero, ?_, ?_⟩
            · have still := now.world.still
              exact (extends_more still still' (fun s h => ⟨s, h, .refl⟩)
                fun s h => same' s (by simp [h])).coins (table'.same lib.toCoinMapRules
                (fun s h => same' s (by simp [h])) fun s h => same' s (by simp [h]))
            · exact (extends_keep still').spentAt
                (spent.same fun s h => same_trans (same s h) (same' s (by simp [h])))⟩
      case big1 => omega
      case mid1 => xgo_midway
    | some e =>
      rw [at_] at look
      obtain ⟨mem, at_f, entry⟩ := look
      generalize at_a : (f' (spendKey o)).getD 0#64 = a at mem at_f entry ⊢
      rw [ite_eq_right entry.some]
      xgo_run
      generalize memory : Btcd.RiscV.storeLE 8 heap (r 4 + 18446744073709551584#64) a = mid at *
      have stores : Changes [(r 4 + 18446744073709551392#64, 224)] heap mid := by
        rw [← memory]
        region
      have off : ∀ s ∈ ms' ++ es' ++ vs ++ zs, Same s heap mid := fun s here =>
        same_off stores (away_cons ((maps.join others').away s here _ List.mem_cons_self)
          away_nil)
      have slot' : readLE mid (r 4 + 18446744073709551584#64) 8 = a := by
        rw [← memory]
        simp only [readMemory]
      have self' : readLE mid (r 4 + 8#64) 8 = r 0 := by
        rw [← memory]
        simp only [readMemory]
      have input'' : readLE mid (r 4 + 16#64) 8 = r 3 := by
        rw [← memory]
        simp only [readMemory]
      have header : readLE mid (r 4 + 24#64) 8 = r 1 := by
        rw [← memory]
        simp only [readMemory]
      have link'' : readLE mid (r 4) 8 = readLE m (r 4) 8 := by
        rw [← memory]
        simp only [readMemory]
      have base'' : readLE mid (r 4 + 18446744073709551608#64) 8 = r 5 := by
        rw [← memory]
        simp only [readMemory]
      obtain ⟨now', both'⟩ := now.commit (maps.join others') (stores.mono (by simp))
      have ⟨maps', zs'⟩ := both'.split
      have entry' : CoinEntryAt G.base (S.keep heap vs) mid a e :=
        entry.same (off _ (by simp [mem]))
      have table'' : CoinsAt G.base (S.keep heap vs) W mid (r 0 + 24#64) ms' es' f' t' (n + 1) :=
        table'.same lib.toCoinMapRules (fun s here => off s (by simp [here]))
          fun s here => off s (by simp [here])
      have loaded : ∀ s ∈ vs, Same s heap mid := fun s here => off s (by simp [here])
      have apart : ∀ s ∈ ms' ++ es' ++ vs, Away s zs := away'
      have again := both'
      rw [List.append_assoc ms' es' vs, List.append_assoc ms' (es' ++ vs) zs] at again
      have ⟨maps'', rest⟩ := again.split
      have still := now'.world.still
      have before : Still S.I S.start heap := now.world.still
      rcases spent with ⟨zero, rfl⟩ | ⟨d, N, rfl, slice⟩
      · rw [ite_eq_left zero]
        refine leads_cacheSpendJoin (u := r) (heap := heap) (a := a) (e := e) (t' := t')
          (ms' := ms') (es' := es') (vs := vs) (f' := f') lib cache ready' ?big2 ?mid2 now' maps''
          rest ?deep2 args total db shown own input fetched first second third apart side before
          loaded mem entry' table'' at_ at_f (.inl ⟨zero, rfl⟩) ?at22 self' input'' slot'
        case big2 => omega
        case mid2 => xgo_midway
        case deep2 => omega
        case at22 => simp only [↓readPut]
      · rw [ite_eq_right slice.some]
        have sliced : SpentSlice G.base (S.keep heap vs) mid (r 1) d coins (room + 1) N :=
          (slice.same fun s here => same_trans (same s here) (off s (by simp [here]))).extend
            (extends_keep before)
        refine leads_cacheSpentPush (S' := S.keep heap vs) (u := r) (v := r 0) (a := a) (e := e)
          (h := r 1) (d := d) (l := coins) rt spentType cache ready' ?big3 ?mid3 now' maps' zs'
          apart (by omega) args (by simp [mem]) entry' sliced ?at23 ?at83 slot' header
          fun q' g' last top' mid' cache' now'' pool'' same'' slice' slots => ?_
        case big3 => omega
        case mid3 => xgo_midway
        case at23 => simp only [↓readPut]
        case at83 => simp only [↓readPut]
        have last' := pool''
        rw [List.append_assoc ms' es' vs, List.append_assoc ms' (es' ++ vs)] at last'
        have ⟨maps₃, rest₃⟩ := last'.split
        refine leads_cacheSpendJoin (u := r) (heap := heap) (a := a) (e := e) (t' := t')
          (ms' := ms') (es' := es') (vs := vs) (f' := f') lib cache' ready' ?big4 mid' now'' maps₃
          rest₃ ?deep4 args total db shown own input fetched first second third apart side before
          (fun s here => same_trans (loaded s here) (same'' s (by simp [here]))) mem
          (entry'.same (same'' _ (by simp [mem])))
          (table''.same lib.toCoinMapRules (fun s here => same'' s (by simp [here]))
            fun s here => same'' s (by simp [here]))
          at_ at_f (.inr ⟨d, N, rfl, slice'⟩) top'
          (((slots (r 4 + 8#64, 24) (by simp)).read (by region)).trans self')
          (((slots (r 4 + 8#64, 24) (by simp)).read (by region)).trans input'')
          (((slots (r 4 + 18446744073709551584#64, 8) (by simp)).read (by region)).trans slot')
        case big4 => omega
        case deep4 => omega
  all_goals first | (simp only [↓readPut]; done) | xgo_side

end BtcLean.Impl.ISA.X86.Chain
