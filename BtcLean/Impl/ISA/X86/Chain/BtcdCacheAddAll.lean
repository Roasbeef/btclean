import BtcLean.Impl.ISA.RV64.Chain.BtcdCacheAddAll
import BtcLean.Impl.ISA.X86.Chain.BtcdCacheAdd
import BtcLean.Impl.ISA.X86.Chain.BtcdCoinAddAll
import BtcLean.Impl.ISA.X86.Chain.Go.Commit
import BtcLean.Impl.ISA.X86.Chain.Go.Onward
import BtcLean.Impl.ISA.X86.Chain.SanityMore

/-!
  # Adding all outputs of a transaction to btcd's coin cache on x86-64

  Checked claims:
  * `leads_callCacheAdd`: a call of `(*utxoCache).addTxOut` from a function with its own ranges.
  * `leads_cacheAddEach`: the loop adds the outputs one by one.
  * `leads_cacheAddAll`: `(*utxoCache).addTxOuts` adds the outputs that Core adds too.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64.Go (Able Activation CoinMapView CoinsAt Constant Extends Fresh Given
  IdsAt Lasting Now OutputAt Pointers Pool World boxCells extends_keep keep_keep keyAt keyAt_spend
  same_trans spendKey)
open BtcLean.Impl.ISA.RV64.Chain (coinbase_slots creates_drop height_stored null_parts)
open BtcLean.Impl.ISA.RV64.Wide (Keeps Frozen)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {W : CoinMapView} {r u : Nat → Word} {m : Memory}
  {f : List (BitVec 8) → Option Word} {t : CoinTable} {n height D : Nat}
  {ms es : List (Word × Nat)} {o : OutPoint} {out : TxOut} {base : Bool}
  {g g₀ : Flags} {fs : Word}

/-- The ranges that `addTxOuts` writes, apart from the coins and the ids. The caller has the
stack pointer `x`, and the cache is at `v`. -/
abbrev cacheAllWrites (x v : Word) : List (Word × Nat) :=
  [(x + 18446744073709551472#64, 144), (x + 8#64, 24), (v + 88#64, 8)]

/-- The ranges that it relies on: also the return address. -/
abbrev cacheAllHolds (x v : Word) : List (Word × Nat) :=
  [(x + 18446744073709551472#64, 144), (x + 8#64, 24), (v + 88#64, 8), (x, 8)]

/-- Adding these outputs to a cache with at most `N` entries takes at most this much. -/
def cacheAllCost (G : Program) (W : CoinMapView) (outs : List TxOut) (N : Nat) : Nat :=
  (outs.map fun out => cacheAddCost G W out N).sum

/-- The cache is at `v` and the output at `b`. The ranges `ks` stay as they are. The function
gets new storage for the map and the entry, and the copy of the script is an input from then
on. -/
theorem leads_callCacheAdd {A : Activation} {sp v b : Word} {depth k : Nat} {m' : Memory}
    {w l new ks : List (Word × Nat)} {post : State → Prop} (rt : Runtime G)
    (tokens : TokenLibrary G) (table : OpcodeRecords G S) (lib : MapSliceLibrary G W D)
    (room : G.deep + 400 ≤ D)
    (type : Constant S btcdAMD64CoinEntryTypeBase btcdAMD64CoinEntryType)
    (byte : Constant S btcdAMD64ByteTypeBase btcdAMD64ByteType)
    (now : Now G.base S A sp depth w l new k m) (pool : Pool G.base S A sp l (ms ++ es) m)
    (other : Pool G.base S A sp l ks m) (far : ∀ s ∈ ms ++ es, Away s ks)
    (sigs : Linked G.p BtcdSigOpsAMD64.image m') (scripts : Linked G.p BtcdScriptAMD64.image m')
    (cache : Linked G.p BtcdCacheAMD64.image m')
    (coins : CoinsAt G.base S W m' (v + 24#64) ms es f t n) (output : OutputAt G.base S b out)
    (small : out.scriptPubKey.code.val.length < 2 ^ 31) (low : height < 2 ^ 31)
    (stores : Changes w m m') (link : Canonical (readLE m' sp 8)) (high : sp.toNat + 8 ≤ G.top)
    (clear : Away (sp, 8) [(sp + 8#64, 64), (v + 88#64, 8)]) (forward : Forward r)
    (low_zero : r 46 = 0#64) (high_zero : r 47 = 0#64) (top : r 4 = sp)
    (thread : r 14 = G.thread) (at10 : r 0 = v) (at11 : r 3 = b)
    (first : (r 1).setWidth 8 = if base then 1#8 else 0#8)
    (at_ : r 7 = BitVec.ofNat 64 height) (key : keyAt m' (sp + 8#64) 36 = spendKey o)
    (deep : D + 96 ≤ depth) (sub : Covered [(sp + 8#64, 64), (v + 88#64, 8)] w)
    (use : Covered [(sp + 8#64, 64), (v + 88#64, 8)] l) (inner : Covered w l)
    (own' : Covered [(sp, 8)] l) (cheap : cacheAddCost G W out n ≤ k)
    (args : Owned (reads G.p) (writes G.p) 8 (sp + 8#64, 64))
    (total : Owned (reads G.p) (writes G.p) 8 (v + 88#64, 8))
    (off : Away (sp + 8#64, 64) [(v + 88#64, 8)])
    (next : ∀ q g' heap, q 4 = r 4 + 8#64 → Keeps savedGo q r → Forward q →
      Now G.base S A sp depth w l new k m' →
      Now G.base S A sp depth w l new (k - cacheAddCost G W out n) heap → Still S.I S.start heap →
      Spares l [(sp + 8#64, 64), (v + 88#64, 8)] m' heap →
      Pool G.base S A sp l ks heap ∧ (∀ s ∈ ks, Same s m heap) ∧ q 0 = 0#64 ∧ q 3 = 0#64 ∧
        (∃ ms' es' f' vs,
          CoinsAt G.base (S.keep heap vs) W heap (v + 24#64) ms' es' f'
            (t.put o ⟨out, height, base⟩) (n + 1) ∧
          Pool G.base S A sp l (ms' ++ es' ++ vs) heap ∧ (∀ s ∈ ms' ++ es' ++ vs, Away s ks) ∧
          (∀ s ∈ ms' ++ es' ++ vs, Fresh G.base A.mem heap (ms ++ es) s) ∧
          (∀ s ∈ ms', Fresh G.base m' heap ms s) ∧ (∀ s ∈ es', Fresh G.base m' heap es s) ∧
          (∀ s ∈ vs, Fresh G.base m' heap [] s) ∧ (∀ s ∈ vs, Away s (ms' ++ es')) ∧
          (∀ x, G.heap.live A.mem x → G.heap.live m' x) ∧ World G.base S m') →
      Frozen (user G.p) m' heap → Leads G.p G.lib ⟨readLE m' (r 4) 8, q, g', heap, fs⟩ post) :
    Leads G.p G.lib ⟨btcdAMD64CacheAddBase, r, g, m', fs⟩ post := by
  subst top at10 at11
  have ready := ready_pool now (qs := []) pool stores link high clear forward low_zero high_zero
    rfl thread sub use (fun _ mem => nomatch mem) deep cheap
    ⟨by simpa using off, away_nil, trivial⟩
  have wide : Covered [(r 4, 8)] l := own'
  refine leads_renew (rs := [(r 4 + 8#64, 64), (r 0 + 88#64, 8)]) now pool other far
    (leads_cacheAdd (base := base) (height := height) rt tokens table lib room type byte sigs
      scripts cache ready pool.able (pool.less wide).away args total coins output small first at_
      low key)
    stores rfl sub use inner cheap
    fun q g heap top same forward was after still spares result frozen => ?_
  obtain ⟨renew, other, bytes, zero, zero', ms', es', f', vs, coins, one, two, three, four⟩ :=
    result
  have fresh : ∀ s ∈ ms' ++ es' ++ vs, Fresh G.base m' heap (ms ++ es) s := fun s mem => by
    rcases List.mem_append.mp mem with mem | mem
    · rcases List.mem_append.mp mem with mem | mem
      · exact (one s mem).more (List.subset_append_left _ _)
      · exact (two s mem).more (List.subset_append_right _ _)
    · exact (three s mem).more (List.nil_subset _)
  obtain ⟨pool', far', fresh'⟩ := renew _ fresh
  exact next q g heap top same forward was after still spares
    ⟨other, bytes, zero, zero', ms', es', f', vs, coins, pool', far', fresh', one, two, three,
      four, was.live, was.world⟩ frozen

/-- What the cache's `addTxOuts` keeps on its stack during the loop. -/
structure CacheAddSlots (u : Nat → Word) (body : TxBody) (base : Bool) (height : Nat) (d : Word)
    (m : Memory) : Prop where
  /-- The cache. -/
  cache : readLE m (u 4 + 8#64) 8 = u 0
  /-- The transaction is a coinbase. -/
  first : readLE m (u 4 + 18446744073709551547#64) 1 = if base then 1#64 else 0#64
  /-- The height. -/
  at_ : readLE m (u 4 + 24#64) 4 = BitVec.ofNat 64 height
  /-- The id. -/
  key : Symbolic.Bytes m (u 4 + 18446744073709551548#64) body.txid.bytes
  /-- The outputs. -/
  outs : readLE m (u 4 + 18446744073709551600#64) 8 = d
  /-- The number of outputs. -/
  count : readLE m (u 4 + 18446744073709551592#64) 8 = BitVec.ofNat 64 body.outputs.val.length

/-- A range that was new after a later state was new after an earlier one. -/
private theorem fresh_earlier {m₀ m₁ m₂ : Memory} {old : List (Word × Nat)} {s : Word × Nat}
    (h : Fresh G.base m₁ m₂ old s) (live : ∀ x, G.heap.live m₀ x → G.heap.live m₁ x) :
    Fresh G.base m₀ m₂ old s := fun x hit =>
  ⟨(h x hit).1, (h x hit).2.1, (h x hit).2.2.1, fun use => (h x hit).2.2.2 (live x use)⟩

/-- Two steps that each get new storage. -/
private theorem fresh_twice {m₀ m₁ m₂ : Memory} {old old' : List (Word × Nat)} {s : Word × Nat}
    (h : Fresh G.base m₁ m₂ old s) (first : ∀ o ∈ old, Fresh G.base m₀ m₁ old' o)
    (live : ∀ x, G.heap.live m₀ x → G.heap.live m₁ x) : Fresh G.base m₀ m₂ old' s := fun x hit =>
  ⟨(h x hit).1, (h x hit).2.1, (h x hit).2.2.1, fun use => by
    obtain ⟨o, mem, other⟩ := (h x hit).2.2.2 (live x use)
    exact (first o mem x other).2.2.2 use⟩

/-- New storage does not meet a range that is in use and was not given up. -/
private theorem fresh_away {m₁ m₂ : Memory} {old : List (Word × Nat)} {s v : Word × Nat}
    (h : Fresh G.base m₁ m₂ old s) (live : ∀ x, Hits v x → G.heap.live m₁ x) (away : Away v old) :
    Apart v s := fun x one two => by
  obtain ⟨o, mem, other⟩ := (h x two).2.2.2 (live x one)
  exact away o mem x one other

/-- A read of a range that a call holds and does not write. -/
private theorem read_beside {hs rs : List (Word × Nat)} {s : Word × Nat} {m heap : Memory}
    {a : Word} {n : Nat} (h : Spares hs rs m heap) (mem : s ∈ hs) (part : Part (a, n) s)
    (off : Away (a, n) rs) : readLE heap a n = readLE m a n :=
  read_agree fun x hit => h s mem x (part x hit)
    (outside_iff.mpr fun q own other => off q own x hit other)

set_option maxRecDepth 65536 in
/-- The loop adds the outputs from the number `i` on. The ranges `ks` stay as they are. The
copies of the scripts `ws` are inputs behind the loop. -/
theorem leads_cacheAddEach {body : TxBody} {d : Word} {base : Bool} {N : Nat} {S₀ : Given}
    {ks : List (Word × Nat)} (rt : Runtime G) (tokens : TokenLibrary G)
    (table : OpcodeRecords G S₀) (lib : MapSliceLibrary G W D) (room : G.deep + 400 ≤ D)
    (type : Constant S₀ btcdAMD64CoinEntryTypeBase btcdAMD64CoinEntryType)
    (byte : Constant S₀ btcdAMD64ByteTypeBase btcdAMD64ByteType)
    (outs : Pointers G.base S₀ (OutputAt G.base S₀) d body.outputs.val)
    (few : body.outputs.val.length < 2 ^ 31)
    (short : ∀ o ∈ body.outputs.val, o.scriptPubKey.code.val.length < 2 ^ 31)
    (low : height < 2 ^ 31) {start : Memory} {cost₀ : Nat}
    (ready : Ready G S₀ u start [(u 4 + 8#64, 24), (u 0 + 88#64, 8)] [] (D + 240) cost₀)
    (stack : Owned (reads G.p) (writes G.p) 8 (u 4 + 18446744073709551472#64, 144))
    (args : Owned (reads G.p) (writes G.p) 8 (u 4 + 8#64, 24))
    (total : Owned (reads G.p) (writes G.p) 8 (u 0 + 88#64, 8))
    (sides : Away (u 4 + 18446744073709551472#64, 144) [(u 4 + 8#64, 24), (u 0 + 88#64, 8)])
    (offs : Away (u 4 + 8#64, 24) [(u 0 + 88#64, 8)]) (j : Nat) :
    ∀ (i : Nat) (S : Given) (_ : Extends S₀ S) (q : Nat → Word) (g : Flags) (heap : Memory)
      (ms es : List (Word × Nat)) (f : List (BitVec 8) → Option Word) (t : CoinTable) (n : Nat),
      i + j = body.outputs.val.length →
      (Linked G.p BtcdSigOpsAMD64.image heap ∧ Linked G.p BtcdScriptAMD64.image heap ∧
        Linked G.p BtcdCacheAMD64.image heap) → Midway G 136 u heap q heap →
      Now G.base S ⟨u 4, cacheAllWrites (u 4) (u 0) ++ (ms ++ es) ++ ks,
          cacheAllCost G W (body.outputs.val.drop i) N, heap⟩
        (u 4 + 18446744073709551472#64) (D + 96)
        (cacheAllWrites (u 4) (u 0) ++ (ms ++ es) ++ ks)
        (cacheAllHolds (u 4) (u 0) ++ (ms ++ es) ++ ks) []
        (cacheAllCost G W (body.outputs.val.drop i) N) heap →
      (∀ s ∈ ms ++ es, Away s (cacheAllHolds (u 4) (u 0) ++ ks)) →
      (∀ s ∈ ks, Away s (cacheAllHolds (u 4) (u 0))) →
      CoinsAt G.base S W heap (u 0 + 24#64) ms es f t n → n + j ≤ N →
      CacheAddSlots u body base height d heap → q 0 = BitVec.ofNat 64 i →
      q 1 = u 4 + 18446744073709551548#64 → q 2 = BitVec.ofNat 64 body.outputs.val.length →
      q 3 = d → Canonical (readLE heap (u 4) 8) →
      Leads G.p G.lib ⟨0x7bd9e0#64, q, g, heap, fs⟩
        (Returned G ⟨btcdAMD64CacheAddAllBase, u, g₀, heap, fs⟩
          (cacheAllWrites (u 4) (u 0) ++ (ms ++ es) ++ ks)
          (cacheAllCost G W (body.outputs.val.drop i) N) fun q last =>
            q 0 = 0#64 ∧ q 3 = 0#64 ∧ (∀ s ∈ ks, Same s heap last) ∧ ∃ ms' es' f' ws,
              CoinsAt G.base (S.keep last ws) W last (u 0 + 24#64) ms' es' f'
                (t.putAll ⟨height, base⟩ (body.creates.drop i)) (n + j) ∧
              (∀ s ∈ ms', Fresh G.base heap last ms s) ∧
              (∀ s ∈ es', Fresh G.base heap last es s) ∧
              (∀ s ∈ ws, Fresh G.base heap last [] s) ∧ ∀ s ∈ ws, Away s (ms' ++ es' ++ ks)) := by
  induction j with
  | zero =>
    intro i S ext q g heap ms es f t n eq code mid now far stable coins le
      ⟨cached, first, at_, key, data, count⟩ at0 at1 at2 at3 linked
    obtain rfl : i = body.outputs.val.length := by omega
    obtain ⟨sigs, scripts, cache⟩ := code
    delta cacheAllWrites cacheAllHolds at *
    xgo_resume 136
    xgo_run
    rw [ite_eq_left (le_refl _)]
    xgo_run
    have full := now
    replace now := now.less (w' := []) (l' := []) (n' := []) (d := D + 96)
      (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h) le_rfl le_rfl
    xgo_return
    refine ⟨trivial, trivial, fun _ _ => same_refl, ms, es, f, [], ?held, ?one, ?two, ?three,
      ?four⟩
    case held =>
      rw [List.drop_eq_nil_of_le (by simp [TxBody.creates])]
      exact (extends_keep full.world.still).coins coins
    case one =>
      intro s mem x hit
      have among : s ∈ [(u 4 + 18446744073709551472#64, 144), (u 4 + 8#64, 24),
          (u 0 + 88#64, 8)] ++ (ms ++ es) ++ ks := by simp [mem]
      have among' : s ∈ [(u 4 + 18446744073709551472#64, 144), (u 4 + 8#64, 24), (u 0 + 88#64, 8),
          (u 4, 8)] ++ (ms ++ es) ++ ks := by simp [mem]
      exact ⟨(full.able s among x hit).1, (full.able s among x hit).2.1,
        (full.held s among' x hit).live, fun _ => ⟨s, mem, hit⟩⟩
    case two =>
      intro s mem x hit
      have among : s ∈ [(u 4 + 18446744073709551472#64, 144), (u 4 + 8#64, 24),
          (u 0 + 88#64, 8)] ++ (ms ++ es) ++ ks := by simp [mem]
      have among' : s ∈ [(u 4 + 18446744073709551472#64, 144), (u 4 + 8#64, 24), (u 0 + 88#64, 8),
          (u 4, 8)] ++ (ms ++ es) ++ ks := by simp [mem]
      exact ⟨(full.able s among x hit).1, (full.able s among x hit).2.1,
        (full.held s among' x hit).live, fun _ => ⟨s, mem, hit⟩⟩
    case three => exact fun _ mem => nomatch mem
    case four => exact fun _ mem => nomatch mem
  | succ j ih =>
    intro i S ext q g heap ms es f t n eq code mid now far stable coins le
      ⟨cached, first, at_, key, data, count⟩ at0 at1 at2 at3 linked
    delta cacheAllWrites cacheAllHolds at *
    obtain ⟨sigs, scripts, cache⟩ := code
    have lt : i < body.outputs.val.length := by omega
    have outs' := ext.pointers (fun _ _ h => ext.output h) outs
    obtain ⟨shown, own, out⟩ := outs'.at_ lt
    replace shown : Shown (reads G.p) 8 _ := shown
    have apart_ks : ∀ s ∈ ks, Away s ([(u 4 + 18446744073709551472#64, 144), (u 4 + 8#64, 24),
        (u 0 + 88#64, 8), (u 4, 8)] ++ (ms ++ es)) := fun s mem q one =>
      (List.mem_append.mp one).elim (stable s mem q) fun one =>
        (far q one s (List.mem_append_right _ mem)).symm
    have other := now.pool apart_ks
    have now₁ := now.drop_pool
    have pool := now₁.pool fun s mem q one => far s mem q (List.mem_append_left _ one)
    have now₀ := now₁.drop_pool
    xgo_resume 136
    xgo_run
    rw [ite_eq_right (by rw [toInt_small (by omega), toInt_small (by omega)]; omega)]
    xgo_run
    refine leads_callCacheAdd (out := body.outputs.val[i]) (base := base) (height := height)
      (f := f) (t := t) (n := n) (o := ⟨body.txid, UInt32.ofNat i⟩)
      (b := S.data (d + BitVec.ofNat 64 (8 * i))) (v := u 0) rt tokens
      (OpcodeRecords.more table ext) lib room (ext.constant type) (ext.constant byte) now₀ pool
      (other.less fun s mem => ⟨s, List.mem_append_left _ mem, .refl⟩)
      (fun s mem q one => far s mem q (List.mem_append_right _ one)) ?sigs ?scripts ?cache ?coins
      out (short _ (List.getElem_mem lt)) low ?stores ?link ?high ?clear ?forward ?lz ?hz ?top
      ?thread ?at10 ?at11 ?first ?at_ ?key ?deep ?sub ?use ?inner ?own ?cheap ?args total ?off
      ?next
    case coins =>
      refine coins.same lib.toCoinMapRules (fun s mem => ?_) fun s mem => ?_
      · refine pool.same (w := [(u 4 + 18446744073709551472#64, 144)]) ?_ ?_ s
          (List.mem_append_left _ mem) <;> xgo_side
      · refine pool.same (w := [(u 4 + 18446744073709551472#64, 144)]) ?_ ?_ s
          (List.mem_append_right _ mem) <;> xgo_side
    case first => simp only [↓readPut]; cases base <;> rfl
    case cheap =>
      rw [List.drop_eq_getElem_cons lt]
      simp only [cacheAllCost, List.map_cons, List.sum_cons]
      have := lib.mono (show n ≤ N by omega)
      exact (Nat.add_le_add_left this _).trans (Nat.le_add_right _ _)
    case at11 =>
      simp only [↓readPut, index_eight]
      exact read_still (start := S.start) (I := S.I) (fun x hit => by
        refine Eq.trans ?_ (still x hit)
        refine (?_ : Changes [(u 4 + 18446744073709551472#64, 144)] heap _) x
          (outside_iff.mpr fun q one other => ?_)
        · region
        · obtain rfl := List.mem_singleton.mp one
          exact skirts _ (by simp) x hit other) own .refl
    case at_ => simp only [↓readPut]; exact height_low low
    case key =>
      refine keyAt_spend (fun k lt => ?_) ?_
      · refine .trans ((?_ : Copy heap _ _ (u 4 + 18446744073709551548#64) 32) k
          (by simpa using lt)) (key k lt)
        copy_halves 8
      · simp only [BitVec.add_assoc, addLiterals, readMemory, high_half]
        rw [height_low (by omega), height_stored (by omega)]
        exact congrArg _
          (UInt32.toNat_ofNat_of_lt' (show i < 4294967296 by omega)).symm
    case next =>
      clear pool other far coins
      xgo_next q heap' ⟨other', same, zero, zero', ms', es', f', vs, coins', pool', far'', fresh',
        one, two, three, four, mid_live, mid_world⟩
      xgo_run 256
      have split : cacheAllCost G W (body.outputs.val.drop i) N =
          cacheAddCost G W body.outputs.val[i] N +
            cacheAllCost G W (body.outputs.val.drop (i + 1)) N := by
        rw [List.drop_eq_getElem_cons lt]
        simp only [cacheAllCost, List.map_cons, List.sum_cons]
      have after := now.less
        (w' := [(u 4 + 18446744073709551472#64, 144), (u 4 + 8#64, 24), (u 0 + 88#64, 8)])
        (l' := [(u 4 + 18446744073709551472#64, 144), (u 4 + 8#64, 24), (u 0 + 88#64, 8),
          (u 4, 8)])
        (n' := []) (d := D + 96) (k' := cacheAllCost G W (body.outputs.val.drop (i + 1)) N)
        (fun s mem => ⟨s, mem, .refl⟩) (fun s mem => ⟨s, mem, .refl⟩) (fun _ mem => nomatch mem)
        le_rfl (by
          rw [split]
          have := lib.mono (show n ≤ N by omega)
          simp only [cacheAddCost]
          omega)
      have all := (after.with_pool other').with_pool pool'
      have inner : Covered ([(u 4 + 18446744073709551472#64, 144), (u 4 + 8#64, 24),
          (u 0 + 88#64, 8)] ++ (ms' ++ es') ++ ks)
          ([(u 4 + 18446744073709551472#64, 144), (u 4 + 8#64, 24), (u 0 + 88#64, 8)] ++ ks ++
            (ms' ++ es' ++ vs)) := fun s mem => by
        refine ⟨s, ?_, .refl⟩
        rcases List.mem_append.mp mem with mem | mem
        · rcases List.mem_append.mp mem with mem | mem
          · exact List.mem_append_left _ (List.mem_append_left _ mem)
          · exact List.mem_append_right _ (List.mem_append_left _ mem)
        · exact List.mem_append_left _ (List.mem_append_right _ mem)
      have inner' : Covered ([(u 4 + 18446744073709551472#64, 144), (u 4 + 8#64, 24),
          (u 0 + 88#64, 8),
          (u 4, 8)] ++ (ms' ++ es') ++ ks)
          ([(u 4 + 18446744073709551472#64, 144), (u 4 + 8#64, 24), (u 0 + 88#64, 8),
            (u 4, 8)] ++ ks ++ (ms' ++ es' ++ vs)) := fun s mem => by
        refine ⟨s, ?_, .refl⟩
        rcases List.mem_append.mp mem with mem | mem
        · rcases List.mem_append.mp mem with mem | mem
          · exact List.mem_append_left _ (List.mem_append_left _ mem)
          · exact List.mem_append_right _ (List.mem_append_left _ mem)
        · exact List.mem_append_left _ (List.mem_append_right _ mem)
      have lasting : ∀ s ∈ vs, Lasting G.base heap' s := fun s mem =>
        (three s mem).lasting mid_world (fun _ mem => nomatch mem)
      have apart_new : ∀ s ∈ [(u 4 + 18446744073709551472#64, 144), (u 4 + 8#64, 24),
          (u 0 + 88#64, 8)] ++ (ms' ++ es') ++ ks, Away s vs := fun s mem v one => by
        rcases List.mem_append.mp mem with mem | mem
        · rcases List.mem_append.mp mem with mem | mem
          · have held : s ∈ [(u 4 + 18446744073709551472#64, 144), (u 4 + 8#64, 24),
                (u 0 + 88#64, 8),
                (u 4, 8)] := by
              exact List.mem_append_left [(u 4, 8)] mem
            exact fresh_away (three v one) (fun x hit => mid_live x (now₀.held s held x
              hit).live) away_nil
          · exact (four v one s mem).symm
        · exact (far'' v (List.mem_append_right _ one) s mem).symm
      have onward := all.keep (K := vs) lasting inner inner' apart_new
      have still' := now.world.still
      have back_link : readLE heap' (u 4) 8 = readLE heap (u 4) 8 := by
        refine (read_agree fun x hit => spares (u 4, 8)
          (.tail _ (.tail _ (.tail _ (.head _)))) x hit
          (outside_iff.mpr fun v own other => ?_)).trans ?_
        · rcases List.mem_cons.mp own with rfl | own
          · exact (show Apart (u 4, 8) (u 4 + 18446744073709551480#64, 64) by region) x hit other
          obtain rfl := List.mem_singleton.mp own
          exact clear _ (.tail _ (.head _)) x hit other
        · simp only [readMemory]
      refine (ih (i + 1) (S.keep heap' vs) (ext.trans (extends_keep still)) _ _ heap' ms' es' f'
        (t.put ⟨body.txid, UInt32.ofNat i⟩ ⟨body.outputs.val[i], ⟨height, base⟩⟩) (n + 1)
        (by omega) ⟨sigs, scripts, cache⟩ ?mid onward ?far stable coins' (by omega) ?slots ?at0
        ?at1 ?at2 ?at3 (back_link ▸ linked)).mono fun state back => ?_
      case far =>
        intro s mem v one
        rcases List.mem_append.mp one with one | one
        · exact pool'.away s (List.mem_append_left _ mem) v one
        · exact far'' s (List.mem_append_left _ mem) v one
      case mid => xgo_midway
      case slots =>
        have off_frame (a : Word) (n : Nat)
            (part : Part (a, n) (u 4 + 18446744073709551472#64, 144))
            (low : Apart (a, n) (u 4 + 18446744073709551480#64, 64)) :
            Away (a, n) [(u 4 + 18446744073709551480#64, 64), (u 0 + 88#64, 8)] := fun v own => by
          rcases List.mem_cons.mp own with rfl | own
          · exact low
          obtain rfl := List.mem_singleton.mp own
          exact fun x hit => sides _ (.tail _ (.head _)) x (part x hit)
        have off_args (a : Word) (n : Nat) (part : Part (a, n) (u 4 + 8#64, 24))
            (low : Apart (a, n) (u 4 + 18446744073709551480#64, 64)) :
            Away (a, n) [(u 4 + 18446744073709551480#64, 64), (u 0 + 88#64, 8)] := fun v own => by
          rcases List.mem_cons.mp own with rfl | own
          · exact low
          obtain rfl := List.mem_singleton.mp own
          exact fun x hit => offs _ (.head _) x (part x hit)
        refine ⟨?kc, ?kf, ?kh, ?kk, ?ko, ?kn⟩
        case kc =>
          refine (read_beside spares (.tail _ (.head _)) (by region)
            (off_args _ _ (by region) (by region))).trans ?_
          simp only [readMemory]
        case kf =>
          refine (read_beside spares (.head _) (by region)
            (off_frame _ _ (by region) (by region))).trans ?_
          simp only [readMemory]
        case kh =>
          refine (read_beside spares (.tail _ (.head _)) (by region)
            (off_args _ _ (by region) (by region))).trans ?_
          simp only [readMemory]
        case kk =>
          refine key.same (Hash256.length_val _) fun x hit => ?_
          have part : Part (u 4 + 18446744073709551548#64, 32)
              (u 4 + 18446744073709551472#64, 144) := by region
          refine (spares _ (.head _) x (part x hit) (outside_iff.mpr fun v own other =>
            off_frame _ _ part (by region) v own x hit other)).trans ?_
          have at_x (last : Memory)
              (h : Same (u 4 + 18446744073709551548#64, 32) heap last) : last x = heap x := h x hit
          refine at_x _ ?_
          region
        case ko =>
          refine (read_beside spares (.head _) (by region)
            (off_frame _ _ (by region) (by region))).trans ?_
          simp only [readMemory]
        case kn =>
          refine (read_beside spares (.head _) (by region)
            (off_frame _ _ (by region) (by region))).trans ?_
          simp only [readMemory]
      case at0 =>
        simp only [↓readPut]
        exact (BitVec.ofNat_add i 1).symm
      case at1 => simp only [↓readPut]
      case at2 => simp only [↓readPut]
      case at3 => simp only [↓readPut]
      refine leave_onward all inner back_link back fun result => ?_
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
    all_goals xgo_side

set_option maxRecDepth 65536 in
/-- The cache is at RAX and the btcutil.Tx is at RBX. RCX has the height. The copies of the
scripts `ws` are inputs behind the call. -/
theorem leads_cacheAddAll {bs : List Word} {vs : List (Word × Nat)} {txs : List Tx} {tx : Tx}
    {i : Nat} (rt : Runtime G) (tokens : TokenLibrary G) (blocks : BlockLibrary G)
    (msg : MessageLibrary G) (lib : MapSliceLibrary G W D) (table : OpcodeRecords G S)
    (room : G.deep + 400 ≤ D)
    (type : Constant S btcdAMD64CoinEntryTypeBase btcdAMD64CoinEntryType)
    (byte : Constant S btcdAMD64ByteTypeBase btcdAMD64ByteType) (gl : Globals G S)
    (types : BtcdTypes S) (types' : MerkleTypes S)
    (sigs : Linked G.p BtcdSigOpsAMD64.image m) (scripts : Linked G.p BtcdScriptAMD64.image m)
    (merkle : Linked G.p BtcdMerkleAMD64.image m) (sizes : Linked G.p BtcdSizesAMD64.image m)
    (cache : Linked G.p BtcdCacheAMD64.image m)
    (ready : Ready G S r m [(r 4 + 8#64, 24), (r 0 + 88#64, 8)]
      (ms ++ es ++ (boxCells bs ++ vs)) (D + 240)
      (idCost G tx + cacheAllCost G W tx.body.outputs.val (n + tx.body.outputs.val.length)))
    (able : ∀ s ∈ ms ++ es ++ (boxCells bs ++ vs), Able G.base S s)
    (apart : ∀ s ∈ ms ++ es ++ (boxCells bs ++ vs), Away s [(r 4, 8)])
    (far : ∀ s ∈ ms ++ es, Away s (boxCells bs ++ vs))
    (args : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 24))
    (total : Owned (reads G.p) (writes G.p) 8 (r 0 + 88#64, 8))
    (coins : CoinsAt G.base S W m (r 0 + 24#64) ms es f t n) (ids : IdsAt G.base S m bs vs txs)
    (one : bs[i]? = some (r 3)) (two : txs[i]? = some tx) (small : tx.strippedSize < 2 ^ 31)
    (few : tx.body.outputs.val.length < 2 ^ 31)
    (short : ∀ o ∈ tx.body.outputs.val, o.scriptPubKey.code.val.length < 2 ^ 31)
    (at_ : r 1 = BitVec.ofNat 64 height) (low : height < 2 ^ 31) :
    Leads G.p G.lib ⟨btcdAMD64CacheAddAllBase, r, g, m, fs⟩
      (Returned G ⟨btcdAMD64CacheAddAllBase, r, g, m, fs⟩
        ([(r 4 + 8#64, 24), (r 0 + 88#64, 8)] ++ (ms ++ es ++ (boxCells bs ++ vs)))
        (idCost G tx + cacheAllCost G W tx.body.outputs.val (n + tx.body.outputs.val.length))
        fun q heap => q 0 = 0#64 ∧ q 3 = 0#64 ∧ ∃ ms' es' f' vs' ws,
          CoinsAt G.base (S.keep heap ws) W heap (r 0 + 24#64) ms' es' f'
            (t.putAll ⟨height, decide tx.Coinbase⟩ tx.body.creates)
            (n + tx.body.outputs.val.length) ∧
          IdsAt G.base (S.keep heap ws) heap bs vs' txs ∧
          (∀ s ∈ ms', Fresh G.base m heap ms s) ∧ (∀ s ∈ es', Fresh G.base m heap es s) ∧
          (∀ s ∈ ws, Fresh G.base m heap [] s) ∧
          (∀ s ∈ ms' ++ es' ++ ws, Away s (boxCells bs ++ vs')) ∧
          (∀ s ∈ boxCells bs ++ vs', Fresh G.base m heap (boxCells bs ++ vs) s) ∧
          ∀ s ∈ ws, Away s (ms' ++ es')) := by
  have pool := ready.pool (l := []) (hs := ms ++ es ++ (boxCells bs ++ vs)) able apart
    (n := 144) (by omega) rfl
  have ready' := ready.known (l := []) (hs := ms ++ es ++ (boxCells bs ++ vs))
  have box := ids.box one two
  have head : Shown (reads G.p) 8 _ := box.shown
  have head' := box.own
  have body : Shown (reads G.p) 8 _ := box.msg.shown
  have body' := box.msg.own
  have outs := box.msg.outputs
  have count := box.msg.outs.len
  simp only [BitVec.add_assoc, addLiterals] at count
  clear ready able apart
  xgo_start 136
  replace now := now.widen (hs := ms ++ es ++ (boxCells bs ++ vs))
  simp only [subLiteral, List.cons_append, List.nil_append] at pool now
  xgo_run 46
  xgo_join pool 0x7bd96e [2 ↦ if tx.Coinbase then 1#64 else 0#64, 3 ↦ r 3] with q heap
  · have lt := box.msg.ins.small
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
          rw [ite_eq_left (tell.mpr ⟨x, rfl, (null_parts _).mpr ⟨last, zero⟩⟩)]
          xgo_run
          rw [ite_eq_left (by rw [flip_byte, eq]; decide)]
          xgo_run 142
          xgo_joined_call pool
        · rw [ite_eq_right zero] at eq
          rw [ite_eq_right (tell.not.mpr (by
            rintro ⟨y, eq', null⟩
            cases eq'
            exact zero ((null_parts _).mp null).2))]
          xgo_run
          rw [ite_eq_right (by rw [flip_byte, eq]; decide)]
          xgo_run 142
          xgo_joined_call pool
      · rw [ite_eq_right (tell.not.mpr (by simp [null_parts, other]))]
        xgo_run 142
        xgo_joined pool
    · rw [ite_eq_right (tell.not.mpr (by
        rintro ⟨y, rfl, -⟩
        exact more (single.mpr rfl)))]
      xgo_run 142
      xgo_joined pool
  replace coins := coins.same lib.toCoinMapRules
    (fun s mem => bytes s (List.mem_append_left _ (List.mem_append_left _ mem)))
    fun s mem => bytes s (List.mem_append_left _ (List.mem_append_right _ mem))
  replace ids := ids.same fun s mem => bytes s (List.mem_append_right _ mem)
  clear bytes
  xgo_run
  have far' : ∀ s ∈ boxCells bs ++ vs, Away s (ms ++ es) := fun s one t two =>
    (far t two s one).symm
  refine leads_askId (tx := tx) (i := i) now pool.split.2 pool.split.1 far' ids rt msg types
    types' merkle sizes ?one two small ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?onward
  case one => simpa only [↓readPut] using one
  case onward =>
    clear pool
    xgo_next q mid ⟨pool, bytes, ⟨more, ids, ⟨pool', far', fresh⟩, mem⟩, shown, value⟩
    have hash_off := pool'.away _ (List.mem_append_right _ mem)
    xgo_run 256
    refine Go.leads_name (fun last => Changes [(r 4 + 18446744073709551472#64, 144)] mid last ∧
      (Linked G.p BtcdSigOpsAMD64.image last ∧ Linked G.p BtcdScriptAMD64.image last ∧
        Linked G.p BtcdCacheAMD64.image last) ∧
      CacheAddSlots r tx.body (decide tx.Coinbase) height
        (readLE S.start (readLE S.start (r 3) 8 + 32#64) 8) last ∧
      readLE last (r 4 - 8#64) 8 = r 5 ∧ readLE last (r 4) 8 = readLE m (r 4) 8)
      ⟨by region, ?_⟩ fun last ⟨stores, linked, slots, saved', back'⟩ => ?_
    · refine ⟨⟨sigs, scripts, cache⟩, ⟨?s1, ?s2, ?s3, ?s4, ?s5, ?s6⟩, ?s7, ?s8⟩
      all_goals try simp only [readMemory]
      case s2 => simp only [decide_eq_true_eq]; split <;> rfl
      case s3 => exact height_kept low
      case s4 =>
        refine value.copy (n := 32) (Hash256.length_val _).le ?_
        copy_halves 8
    have kept := pool.same (by region) stores
    have kept' := pool'.same (by region) stores
    obtain ⟨now, pools⟩ := now.commit (pool.join pool') (stores.mono (by simp))
    have all := now.with_pool pools
    rw [Nat.add_sub_cancel_left] at all
    have inner : Covered ([(r 4 + 18446744073709551472#64, 144), (r 4 + 8#64, 24),
        (r 0 + 88#64, 8)] ++ (ms ++ es) ++ (boxCells bs ++ (vs ++ more)))
        ([(r 4 + 18446744073709551472#64, 144), (r 4 + 8#64, 24), (r 0 + 88#64, 8)] ++
          (ms ++ es ++ (boxCells bs ++ (vs ++ more)))) := fun s mem =>
      ⟨s, by rwa [List.append_assoc] at mem, .refl⟩
    have inner' : Covered ([(r 4 + 18446744073709551472#64, 144), (r 4 + 8#64, 24),
        (r 0 + 88#64, 8),
        (r 4, 8)] ++ (ms ++ es) ++ (boxCells bs ++ (vs ++ more)))
        ([(r 4 + 18446744073709551472#64, 144), (r 4 + 8#64, 24), (r 0 + 88#64, 8), (r 4, 8)] ++
          (ms ++ es ++ (boxCells bs ++ (vs ++ more)))) := fun s mem =>
      ⟨s, by rwa [List.append_assoc] at mem, .refl⟩
    have restart := all.keep (K := []) (fun _ mem => nomatch mem) inner inner'
      (fun _ _ _ mem => nomatch mem)
    have still := now.world.still
    refine (leads_cacheAddEach (body := tx.body) (u := r) (base := decide tx.Coinbase)
      (height := height) (N := n + tx.body.outputs.val.length)
      (ks := boxCells bs ++ (vs ++ more))
      (d := readLE S.start (readLE S.start (r 3) 8 + 32#64) 8) (g₀ := g) (start := m) rt tokens
      table lib room type byte outs few short low ready' frame args total
      (fun v mem => away v (List.mem_append_left [(r 4, 8)] mem)) separate0
      tx.body.outputs.val.length 0 (S.keep last []) (extends_keep still) _ _ last ms es f t n
      (by omega) linked ?at_mid (by rw [List.drop_zero]; exact restart) ?apart_maps
      pools.split.2.away ?held_coins (Nat.le_refl _) slots ?at0 ?at1 ?at2 ?at3
      (by rw [back']; exact ready'.link)).mono fun state done => ?_
    case at_mid => xgo_midway
    case apart_maps =>
      intro s mem v one
      rcases List.mem_append.mp one with one | one
      · exact pools.split.1.away s mem v one
      · exact (far' v one s mem).symm
    case held_coins =>
      exact (extends_keep still).coins (coins.same lib.toCoinMapRules
        (fun s mem => same_trans (bytes s (List.mem_append_left _ mem))
          (kept s (List.mem_append_left _ mem)))
        fun s mem => same_trans (bytes s (List.mem_append_right _ mem))
          (kept s (List.mem_append_right _ mem)))
    case at0 => simp only [↓readPut]
    case at1 => simp only [↓readPut]
    case at2 => simp only [↓readPut]
    case at3 => simp only [↓readPut]
    rw [List.drop_zero] at done
    refine leave_onward all inner back' done fun result => ?_
    have after := done.still all.world ready'.stack.high fun s mem => by
      obtain ⟨v, among, part⟩ := inner s mem
      exact (all.able v among).part part
    have still' : Still S.I S.start state.mem := fun x own =>
      (after x own).trans (now.world.still x own)
    obtain ⟨zero', one', same', ms'', es'', f'', ws, coins'', new, new', new'', away''⟩ := result
    have live : ∀ v ∈ boxCells bs ++ (vs ++ more), ∀ x, Hits v x → G.heap.live last x :=
      fun v mem x hit => (pools.split.2.held v mem x hit).live
    refine ⟨zero', one', ms'', es'', f'', vs ++ more, ws, ?held, ?boxed, ?maps, ?entries,
      ?strings, ?spread, ?stored,
      fun s mem x among => away'' s mem x (List.mem_append_left _ among)⟩
    case held =>
      rw [keep_keep, List.nil_append] at coins''
      exact coins''
    case boxed =>
      exact (extends_keep still').ids (ids.same fun s mem =>
        same_trans (kept' s mem) (same' s mem))
    case maps => exact fun s mem => fresh_earlier (new s mem) now.live
    case entries => exact fun s mem => fresh_earlier (new' s mem) now.live
    case strings => exact fun s mem => fresh_earlier (new'' s mem) now.live
    case spread =>
      intro s mem v vmem
      rcases List.mem_append.mp mem with mem | mem
      swap
      · exact away'' s mem v (List.mem_append_right _ vmem)
      rcases List.mem_append.mp mem with mem | mem
      · exact (fresh_away (new s mem) (live v vmem) fun o among =>
          far' v vmem o (List.mem_append_left _ among)).symm
      · exact (fresh_away (new' s mem) (live v vmem) fun o among =>
          far' v vmem o (List.mem_append_right _ among)).symm
    case stored =>
      exact fun s mem x hit => ⟨(fresh s mem x hit).1, (fresh s mem x hit).2.1,
        done.live x (live s mem x hit), (fresh s mem x hit).2.2.2⟩
  all_goals xgo_side

end BtcLean.Impl.ISA.X86.Chain
