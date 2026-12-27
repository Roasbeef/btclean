import BtcLean.Impl.ISA.RV64.Chain.BtcdLoadEach
import BtcLean.Impl.ISA.RV64.Chain.CoinExtend

/-!
  # Loading coins into a view of btcd on RV64

  Checked claims:
  * `leads_loadAll`: `fetchUtxosFromCache` asks the cache for the coins of some outpoints and
    stores a copy of each entry in the view.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {C : CacheView} {r : Nat → Word}
  {m : Memory} {n n' : Nat} {p : Word} {hs cs : List (Word × Nat)} {t : CoinTable}
  {U : OutPoint → Option Coin} {os : List OutPoint}

/-- The result of loading the coins of the outpoints `os` from the cache at `c`. The scripts of
the new entries lie in the ranges `N`, which never change again. -/
def LoadAllResult (G : Program) (S : Given) (V : CoinMapView) (C : CacheView) (m : Memory)
    (p c : Word) (hs cs : List (Word × Nat)) (t : CoinTable) (n n' : Nat)
    (U : OutPoint → Option Coin) (os : List OutPoint) (heap : Memory) : Prop :=
  ∃ N hs' cs' es, os.map U = es.map coinOf ∧
    CoinsIn G (S.keep heap N) V heap p hs' (t.load (os.zip es)) (n + os.length) ∧
    C.holds (S.keep heap N) heap c cs' U (n' + os.length) ∧
    (∀ s ∈ hs' ++ cs', Fresh G m heap (hs ++ cs) s) ∧ (∀ s ∈ N, Fresh G m heap [] s) ∧
    (∀ s ∈ hs', Away s cs') ∧ ∀ s ∈ hs' ++ cs', Away s N

/-- Loading the coins takes at most this much from the heap. -/
def loadAllCost (G : Program) (V : CoinMapView) (C : CacheView) (n n' k : Nat) : Nat :=
  k * C.cost (n' + k) + k * (G.fee + V.total (n + k))

set_option maxRecDepth 65536 in
/-- The view is at X10, the cache is at X11, and the slice of outpoints is in X12 and X13. -/
theorem leads_loadAll (lib : CoinRuntime G V) (cache : CacheLibrary G C) (gl : CoinInputs G S)
    (code : CoinCode G.p m)
    (ready : Ready G S r m [(r 2 + 8#64, 40)] ([(r 10, 8)] ++ (hs ++ cs)) (C.deep + 80)
      (loadAllCost G V C n n' os.length))
    (able : ∀ s ∈ hs ++ cs, Able G S s) (apart : ∀ s ∈ hs ++ cs, Away s [(r 10, 8)])
    (far : ∀ s ∈ hs, Away s cs)
    (args : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 40))
    (view : Shown G.p.readable 8 (r 10, 8)) (map : readLE m (r 10) 8 = p)
    (coins : CoinsIn G S V m p hs t n) (holds : C.holds S m (r 11) cs U n')
    (list : OutPointsAt G S (r 12) os) (len_ : r 13 = BitVec.ofNat 64 os.length) :
    Leads G.p G.lib ⟨0x2f2e80#64, r, m⟩
      (Returned G ⟨0x2f2e80#64, r, m⟩ ([(r 2 + 8#64, 40)] ++ (hs ++ cs))
        (loadAllCost G V C n n' os.length) fun q heap => q 10 = 0#64 ∧ q 11 = 0#64 ∧
          LoadAllResult G S V C m p (r 11) hs cs t n n' U os heap) := by
  have pool := ready.pool able apart (n := 80) (by omega) rfl
  have ready' := ready.known
  have fresh : ∀ s ∈ hs ++ cs, Fresh G m m (hs ++ cs) s := pool.fresh m
  have few := list.few
  clear ready able apart
  have whole := code
  obtain ⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩ := code
  go_start 80
  replace now := now.widen (hs := hs ++ cs)
  simp only [subLiteral, List.cons_append, List.nil_append] at pool now
  go_run
  by_cases empty : os = []
  · subst empty
    simp only [List.length_nil, ite_true]
    have stores : Changes [(r 2 + 18446744073709551536#64, 80), (r 2 + 8#64, 40)] m
        (Btcd.RiscV.storeLE 8 (Btcd.RiscV.storeLE 8 (Btcd.RiscV.storeLE 8 m
          (r 2 + 18446744073709551536#64) (r 1)) (r 2 + 18446744073709551536#64) (r 1))
          (r 2 + 24#64) (r 12)) := by region
    have same := pool.same (by region) stores
    have pool := (now.commit pool (stores.mono (by simp))).2
    go_run
    go_return
    have more : Extends S (S.keep _ []) := extends_keep (heap := _) (rs := [])
      (now.stores stores).world.still
    exact ⟨trivial, trivial, [], hs, cs, [], rfl, more.coinsIn (coins.same lib.maps fun s mem =>
        same s (List.mem_append_left _ mem)), cache.extend (cache.same holds fun s mem =>
        same s (List.mem_append_right _ mem)) more, fun s mem => (fresh s mem).last
        (pool.held s mem), fun _ mem => (nomatch mem), far, fun _ _ => away_nil⟩
  · have some : os.length ≠ 0 := by simpa using empty
    rw [ite_eq_right (by bv_omega)]
    go_run
    have before := now
    refine leads_renew now pool.split.2 pool.split.1 (fun s one t two => (far t two s one).symm)
      (cache.fetch S _ _ cs U n' os ?_ ?_ ?_ ?_ ?_ ?_ empty) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?rest
    case rest =>
      go_next q heap ⟨pool, other, bytes, count, good, cs', new, first, fresh', apart, holds, slice,
        es, eq, rows⟩
      obtain ⟨poolC, farC, freshC⟩ := pool cs' first
      obtain ⟨poolN, farN, -⟩ := pool new fun s mem => (fresh' s mem).more (by simp)
      have newN : ∀ s ∈ new, Fresh G m heap [] s := fun s mem =>
        (fresh' s mem).chain (fun _ mem => nomatch mem) (before.stores (by region)).live
      have kept : LoadKept r (r 10) (r 12) os.length p (Btcd.RiscV.storeLE 8 heap
          (r 2 + 18446744073709551584#64) (BitVec.ofNat 64 os.length)) := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [readMemory]
      go_run 0x7a
      have stores : Changes [(r 2 + 18446744073709551536#64, 80)] heap (Btcd.RiscV.storeLE 8 heap
          (r 2 + 18446744073709551584#64) (BitVec.ofNat 64 os.length)) := by region
      have pools := other.join poolC
      have same := pools.same (by region) stores
      have more : ∀ s ∈ new, Same s heap _ := poolN.same (by region) stores
      replace poolN := (now.commit poolN (stores.mono (by simp))).2
      obtain ⟨now, pools⟩ := now.commit pools (stores.mono (by simp))
      have length : es.length = os.length := by simpa using (congrArg List.length eq).symm
      have grow : Extends (S.keep heap new) (S.keep _ new) :=
        extends_more still now.world.still (fun s mem => ⟨s, mem, .refl⟩) more
      have grow' : Extends S (S.keep _ new) := extends_keep now.world.still
      have fresh₁ : ∀ s ∈ hs ++ cs', Fresh G m _ (hs ++ cs) s := fun s mem =>
        (List.mem_append.mp mem).elim
          (fun mem' => (fresh s (List.mem_append_left _ mem')).last (pools.held s mem))
          fun mem' => ((freshC s mem').more (by simp)).last (pools.held s mem)
      have fresh₂ : ∀ s ∈ new, Fresh G m _ [] s := fun s mem => (newN s mem).last (poolN.held s mem)
      have last := fun s mem => (fresh₂ s mem).lasting now.first fun _ mem => nomatch mem
      generalize Btcd.RiscV.storeLE 8 heap (r 2 + 18446744073709551584#64)
        (BitVec.ofNat 64 os.length) = base at *
      obtain ⟨own, pools, self, finish⟩ := now.own_run_more (r := r) (N := new)
        (pc := 0x2f2e80#64) (w' := [(r 2 + 18446744073709551536#64, 80), (r 2 + 8#64, 40)])
        (l' := [(r 2 + 18446744073709551536#64, 80), (r 2 + 8#64, 40), (r 10, 8)]) pools
        last (by region) (by region) (by region)
        (fun s mem t one => (poolN.away t one s (List.mem_append_left [(r 10, 8)] mem)).symm)
        fun s mem t one => (List.mem_append.mp mem).elim (fun mem => farN t one s mem |>.symm)
          fun mem => apart s mem t one
      refine Leads.mono ?_ fun t back => finish _ t back
      have rows := (grow.entries rows (by omega)).same fun s mem =>
        same s (List.mem_append_right _ mem)
      refine leads_loadEach (u := r) (N := n + os.length) (hs₀ := hs ++ cs') (k := 0) (ks := cs')
        (A := ⟨r 2, _, _, base⟩) (d := q 10) lib (grow'.coinInputs gl) (grow'.outPoints list) rows
        length cache.deep frame args view ?_ os.length 0 _ _ hs [] t n (Nat.zero_add _) le_rfl
        ⟨⟨jumps, reads, sigs,
          scripts, merkle, sizes, sanity, code⟩, own.cheaper (by unfold loadAllCost; omega),
          pools.split.1, pools.split.2, fun s one t two => (farC t two s one).symm,
          grow'.coinsIn (coins.same lib.maps fun s mem => same_trans (bytes s mem)
            (same s (List.mem_append_left _ mem))),
          fun s mem => pools.fresh _ s (List.mem_append_left _ mem), fun _ _ _ _ => rfl⟩
        kept ?_ ?_ ?_ ?_ ?_ ?_
      · region
      · simp only [↓readPut]
      · simp only [↓readPut]
      · simp only [↓readPut]
      · simp only [↓readPut]
        rw [Nat.mul_zero, BitVec.add_zero]
      · simp only [↓readPut]
      · clear jumps reads sigs scripts merkle sizes sanity code
        intro q' last' hs' new' state kept top thread'
        obtain ⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, own, pool, other, far',
          coins, fresh₃, same'⟩ := state
        have back := kept.back
        have live := now.live
        delta loadWrites loadHolds at *
        replace now := own
        have still := now.world.still
        have skirts := now.skirts
        go_run
        go_return
        refine ⟨trivial, trivial, ?_⟩
        have later : Extends (S.keep base new) (S.keep last' new) := ⟨fun _ => id, still⟩
        refine ⟨new, hs', cs', es, eq, later.coinsIn coins, cache.extend (cache.same
          (cache.extend (cache.same holds fun s mem => same s (List.mem_append_right _ mem)) grow)
            same') later, fun s mem => ?_, fun s mem => ?_, far',
            fun s mem t two x hit other' => ?_⟩
        · rcases List.mem_append.mp mem with mem | mem
          · exact (fresh₃ s mem).chain fresh₁ live
          · exact (fresh₁ s (List.mem_append_right _ mem)).last (other.held s mem)
        · exact (fresh₂ s mem).last ((now.world.lasting (keep_within mem)).held now.stack.high)
        · exact (List.mem_append.mp mem).elim
            (fun mem => (pool.able s mem x hit).2.2 (.inr ⟨t, two, other'⟩))
            fun mem => (other.able s mem x hit).2.2 (.inr ⟨t, two, other'⟩)
    case refine_1 =>
      refine now.ready_pool (qs := []) pool.split.2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ le_rfl ?_ ?_ <;>
        try go_side
      exact Nat.le_add_right _ _
    case refine_2 => exact pool.split.2.able
    case refine_4 =>
      exact cache.same holds (pool.split.2.same (w := [(r 2 + 18446744073709551536#64, 80),
        (r 2 + 8#64, 40)]) (by region) (by region))
    all_goals first | exact Nat.le_add_right _ _ | go_side

end BtcLean.Impl.ISA.RV64.Chain
