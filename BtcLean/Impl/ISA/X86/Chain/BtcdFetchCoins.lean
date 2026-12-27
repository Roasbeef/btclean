import BtcLean.Impl.ISA.X86.Chain.BtcdLoadList
import BtcLean.Impl.ISA.X86.Chain.BtcdMissEach

/-!
  # The coins for a list of outpoints in btcd on x86-64

  Checked claims:
  * `leads_fetchCoins`: `(*UtxoViewpoint).fetchUtxos` loads the coins of the outpoints for which
    the view has no entry.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Able BlockCoins CacheView CoinMapView Fresh Given OutPointsAt
  Separate)
open BtcLean.Impl.ISA.RV64.Chain (LoadListResult)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {C : CacheView} {r : Nat → Word} {m : Memory}
  {n n' depth : Nat} {p : Word} {hs cs : List (Word × Nat)} {bs : List Word} {txs : List Tx}
  {t : CoinTable} {U : OutPoint → Option Coin} {os : List OutPoint}
  {g : Flags} {fs : Word}

/-- Loading the coins takes at most this much from the heap. -/
def fetchCoinsCost (G : Program) (V : CoinMapView) (C : CacheView) (t : CoinTable)
    (os : List OutPoint) (n n' : Nat) : Nat :=
  G.fee + 72 * os.length + loadAllCost G V C n n' (t.missing os).length

set_option maxRecDepth 65536 in
/-- The view is at RAX, the cache is at RBX, and the slice of outpoints is in RCX and RDI. -/
theorem leads_fetchCoins (lib : CoinRuntime G V) (cache : CacheLibrary G C) (gl : CoinInputs G S)
    (code : CoinCode G m) (deep : G.deep ≤ depth) (deep' : C.deep + 80 ≤ depth)
    (ready : Ready G S r m [(r 4 + 8#64, 40)] ([(r 0, 8)] ++ (hs ++ cs)) (depth + 160)
      (fetchCoinsCost G V C t os n n'))
    (able : ∀ s ∈ hs ++ cs, Able G.base S s) (apart : ∀ s ∈ hs ++ cs, Away s [(r 0, 8)])
    (far : ∀ s ∈ hs, Away s cs)
    (args : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 40))
    (view : Shown (reads G.p) 8 (r 0, 8)) (map : readLE m (r 0) 8 = p)
    (coins : BlockCoins G.base S V m p bs txs hs t n) (holds : C.holds S m (r 3) cs U n')
    (list : OutPointsAt G.base S (r 1) os) (len_ : r 7 = BitVec.ofNat 64 os.length)
    (few : os.length < 2 ^ 24) (some_ : os ≠ []) :
    Leads G.p G.lib ⟨0x7c0a00#64, r, g, m, fs⟩
      (Returned G ⟨0x7c0a00#64, r, g, m, fs⟩ ([(r 4 + 8#64, 40)] ++ (hs ++ cs))
        (fetchCoinsCost G V C t os n n') fun q heap => q 0 = 0#64 ∧ q 3 = 0#64 ∧
          LoadListResult G.base S V C m p (r 3) bs txs hs cs n n' U (t, t.missing os) heap) := by
  have pool := ready.pool able apart (n := 160) (by omega) rfl
  have ready' := ready.known
  have fresh : ∀ s ∈ hs ++ cs, Fresh G.base m m (hs ++ cs) s := pool.fresh m
  have own : Within S.I (0xa42e20#64, 48) := gl.outPoint.own
  have size : readLE S.start 0xa42e20#64 8 = 36#64 := gl.outPoint.read 0 8 36 (by decide)
  have pos : 0 < os.length := List.length_pos_of_ne_nil some_
  have enough : G.fee + 2 * (36 * os.length) ≤ fetchCoinsCost G V C t os n n' := by
    unfold fetchCoinsCost
    omega
  clear ready able apart
  obtain ⟨sigs, scripts, merkle, sizes, code⟩ := code
  xgo_start 152
  replace now := now.widen (hs := hs ++ cs)
  simp only [subLiteral, List.cons_append, List.nil_append] at pool now
  xgo_run
  rw [ite_eq_right (by bv_omega)]
  xgo_run
  have was := pool
  have able := now.able
  have beyond : ∀ heap s, Fresh G.base m heap [] s → Away s (missHolds (r 4) (r 0)) :=
    fun heap s new => now.away new (fun s mem => ⟨s, mem, .refl⟩) fun _ mem => nomatch mem
  have living := fun mid (stores : Changes (missWrites (r 4)) m mid) => (now.stores stores).live
  xgo_keep pool lib.rt.makeSlice S _ _ _ _ 36 0 os.length 4 with q heap ⟨made, cells, -⟩
  xgo_run 0x6e
  have made' : Fresh G.base m heap [] (q 0, 36 * os.length) :=
    made.chain (fun _ mem => nomatch mem) (living _ (by region))
  have spot := beyond _ _ made'
  have all := pool.cons_stores was able (by region) made
  have clear := fun s mem => all.away s mem _ (.head _)
  obtain ⟨now, pools⟩ := now.unpick all spot
  replace now := now.less (w' := missWrites (r 4)) (l' := missHolds (r 4) (r 0))
    (n' := []) (d := depth) (k' := loadAllCost G V C n n' (t.missing os).length) (by region)
    (by region) (fun _ mem => nomatch mem) le_rfl (by unfold fetchCoinsCost; omega)
  replace pools := pools.less (qs := missHolds (r 4) (r 0)) (by region)
  have kept : MissKept r os.length p heap := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [readMemory]
  have away : Separate (missWrites (r 4)) [(r 0, 8)] := by
    refine ⟨?_, ?_, trivial⟩ <;> simp only [List.cons_append, List.nil_append] <;> region
  refine leads_missEach (u := r) (d := q 0) (m := m) (hs := hs) (cs := cs) lib list (by omega) deep
    frame args view away coins os.length 0 _ heap (Nat.zero_add _)
    ⟨⟨sigs, scripts, merkle, sizes, code⟩, now,
      pools.sub fun s mem => .tail _ mem,
      pools.sub fun s mem => List.mem_singleton.mp mem ▸ .head _,
      fun s mem t one => List.mem_singleton.mp one ▸ clear s mem, bytes⟩ kept
    ⟨cells, (fun i lt => nomatch lt), Nat.zero_le _, by omega, made'⟩ ?_ ?_ ?_ ?_ ?_ ?_
    fun q' heap state kept array top thread' at6 at7 at10 => ?_
  · simp only [↓readPut]
  · simp only [↓readPut]
  · simp only [↓readPut]
  · simp only [↓readPut]
  · simp only [↓readPut]
    rfl
  · simp only [↓readPut]
  obtain ⟨⟨sigs, scripts, merkle, sizes, code⟩, now, pool, other, far',
    same⟩ := state
  obtain ⟨back, saved, saved', list', count, map⟩ := kept
  delta missWrites missHolds at *
  have still := now.world.still
  have skirts := now.skirts
  xgo_run
  have length : (t.missing os).length < 2 ^ 31 :=
    (List.length_filter_le ..).trans_lt (few.trans (by decide))
  refine leads_callLoad (d := q 0) (room := os.length) (os := t.missing os) (t := t) (p := p)
    (bs := bs) (n := n) (n' := n') (U := U) (v := r 0) (c := r 3) lib cache gl now pool.split.1
    pool.split.2 other far far' ⟨sigs, scripts, merkle, sizes, code⟩
    (coins.same lib.maps fun s mem => same s (List.mem_append_left _ mem))
    (cache.same holds fun s mem => same s (List.mem_append_right _ mem)) array length
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ deep' ?_ ?_ ?_ ?_ le_rfl ?_ view ?_ ?_ ?last
  case last =>
    xgo_next q' last ⟨zero, zero', result⟩
    xgo_run
    xgo_return
    exact ⟨trivial, trivial, result⟩
  all_goals xgo_side

end BtcLean.Impl.ISA.X86.Chain
