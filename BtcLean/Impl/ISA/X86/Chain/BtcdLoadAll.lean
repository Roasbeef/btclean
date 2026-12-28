import BtcLean.Impl.ISA.X86.Chain.BtcdLoadEach
import BtcLean.Impl.ISA.X86.Chain.CoinExtend

/-!
  # Loading coins into a view of btcd on x86-64

  Checked claims:
  * `leads_loadAll`: `fetchUtxosFromCache` asks the cache for the coins of some outpoints and
    stores a copy of each entry in the view.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Able CacheView CoinMapView CoinsIn Extends Fresh Given OutPointsAt
  extends_keep extends_more keep_within same_trans)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {C : CacheView} {r : Nat → Word}
  {m : Memory} {n n' : Nat} {p : Word} {hs cs : List (Word × Nat)} {t : CoinTable}
  {U : OutPoint → Option Coin} {os : List OutPoint}
  {g : Flags} {fs : Word}

/-- The result of loading the coins of the outpoints `os` from the cache at `c`. The scripts of
the new entries lie in the ranges `N`, which never change again. -/
def LoadAllResult (G : Program) (S : Given) (V : CoinMapView) (C : CacheView) (m : Memory)
    (p c : Word) (hs cs : List (Word × Nat)) (t : CoinTable) (n n' : Nat)
    (U : OutPoint → Option Coin) (os : List OutPoint) (heap : Memory) : Prop :=
  ∃ N hs' cs' es, os.map U = es.map coinOf ∧
    CoinsIn G.base (S.keep heap N) V heap p hs' (t.load (os.zip es)) (n + os.length) ∧
    C.holds (S.keep heap N) heap c cs' U (n' + os.length) ∧
    (∀ s ∈ hs' ++ cs', Fresh G.base m heap (hs ++ cs) s) ∧ (∀ s ∈ N, Fresh G.base m heap [] s) ∧
    (∀ s ∈ hs', Away s cs') ∧ ∀ s ∈ hs' ++ cs', Away s N

/-- Loading the coins takes at most this much from the heap. -/
def loadAllCost (G : Program) (V : CoinMapView) (C : CacheView) (n n' k : Nat) : Nat :=
  k * C.cost (n' + k) + k * (G.fee + V.total (n + k))

set_option maxRecDepth 65536 in
/-- The view is at RAX, the cache is at RBX, and the slice of outpoints is in RCX and RDI. -/
theorem leads_loadAll (lib : CoinRuntime G V) (cache : CacheLibrary G C) (gl : CoinInputs G S)
    (code : CoinCode G m)
    (ready : Ready G S r m [(r 4 + 8#64, 40)] ([(r 0, 8)] ++ (hs ++ cs)) (C.deep + 88)
      (loadAllCost G V C n n' os.length))
    (able : ∀ s ∈ hs ++ cs, Able G.base S s) (apart : ∀ s ∈ hs ++ cs, Away s [(r 4, 8), (r 0, 8)])
    (far : ∀ s ∈ hs, Away s cs)
    (args : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 40))
    (view : Shown (reads G.p) 8 (r 0, 8)) (map : readLE m (r 0) 8 = p)
    (coins : CoinsIn G.base S V m p hs t n) (holds : C.holds S m (r 3) cs U n')
    (list : OutPointsAt G.base S (r 1) os) (len_ : r 7 = BitVec.ofNat 64 os.length) :
    Leads G.p G.lib ⟨0x7c7ca0#64, r, g, m, fs⟩
      (Returned G ⟨0x7c7ca0#64, r, g, m, fs⟩ ([(r 4 + 8#64, 40)] ++ (hs ++ cs))
        (loadAllCost G V C n n' os.length) fun q heap => q 0 = 0#64 ∧ q 3 = 0#64 ∧
          LoadAllResult G S V C m p (r 3) hs cs t n n' U os heap) := by
  have pool := ready.pool able apart (n := 88) (by omega) rfl
  have ready' := ready.known
  have fresh : ∀ s ∈ hs ++ cs, Fresh G.base m m (hs ++ cs) s := pool.fresh m
  have few := list.few
  clear ready able apart
  have whole := code
  obtain ⟨sigs, scripts, merkle, sizes, code⟩ := code
  xgo_start 80
  replace now := now.widen (hs := hs ++ cs)
  simp only [subLiteral, List.cons_append, List.nil_append] at pool now
  xgo_run
  by_cases empty : os = []
  · subst empty
    simp only [List.length_nil, ite_true]
    xgo_run
    refine leads_name (fun heap => Changes [(r 4 + 18446744073709551528#64, 88), (r 4 + 8#64, 40)]
      m heap ∧ readLE heap (r 4) 8 = readLE m (r 4) 8 ∧
      readLE heap (r 4 + 18446744073709551608#64) 8 = r 5) ⟨by region, ?_, ?_⟩ ?onward
    case onward =>
      intro heap ⟨stores, back, saved⟩
      have same := pool.same (by region) stores
      have pool := (now.commit pool (stores.mono (by simp))).2
      have more : Extends S (S.keep heap []) := extends_keep (heap := heap) (rs := [])
        (now.stores (stores.mono (by simp))).world.still
      xgo_return
      exact ⟨trivial, trivial, [], hs, cs, [], rfl, more.coinsIn (coins.same lib.maps fun s mem =>
          same s (List.mem_append_left _ mem)), cache.extend (cache.same holds fun s mem =>
          same s (List.mem_append_right _ mem)) more, fun s mem => (fresh s mem).last
          (pool.held s mem), fun _ mem => (nomatch mem), far, fun _ _ => away_nil⟩
    all_goals simp only [readMemory]
  · have some : os.length ≠ 0 := by simpa using empty
    rw [ite_eq_right (by bv_omega)]
    xgo_run
    have before := now
    refine leads_renew now pool.split.2 pool.split.1 (fun s one t two => (far t two s one).symm)
      (cache.fetch S _ _ _ _ cs U n' os ?_ ?_ ?_ ?_ ?_ ?_ empty) ?_ ?_ ?_ ?_ ?_ ?_ ?onward
    case onward =>
      xgo_next q heap ⟨pool, other, bytes, count, good, cs', new, first, fresh', apart, holds,
        slice, es, eq, rows⟩
      obtain ⟨poolC, farC, freshC⟩ := pool cs' first
      obtain ⟨poolN, farN, -⟩ := pool new fun s mem => (fresh' s mem).more (by simp)
      have newN : ∀ s ∈ new, Fresh G.base m heap [] s := fun s mem =>
        (fresh' s mem).chain (fun _ mem => nomatch mem) (before.stores (by region)).live
      xgo_run 128
      refine leads_name (fun base => Changes [(r 4 + 18446744073709551528#64, 88)] heap base ∧
        CoinCode G base ∧ LoadKept r (r 0) (r 1) (q 0) os.length p base ∧
        readLE base (r 4) 8 = readLE m (r 4) 8 ∧
        readLE base (r 4 + 18446744073709551608#64) 8 = r 5)
        ⟨by region, ⟨sigs, scripts, merkle, sizes, code⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
        ?onward
      case onward =>
        clear sigs scripts merkle sizes code
        intro base ⟨stores, code, kept, back, saved⟩
        have pools := other.join poolC
        have same := pools.same (by region) stores
        have more : ∀ s ∈ new, Same s heap base := poolN.same (by region) stores
        replace poolN := (now.commit poolN (stores.mono (by simp))).2
        obtain ⟨now, pools⟩ := now.commit pools (stores.mono (by simp))
        have length : es.length = os.length := by simpa using (congrArg List.length eq).symm
        have grow : Extends (S.keep heap new) (S.keep base new) :=
          extends_more still now.world.still (fun s mem => ⟨s, mem, .refl⟩) more
        have grow' : Extends S (S.keep base new) := extends_keep now.world.still
        have fresh₁ : ∀ s ∈ hs ++ cs', Fresh G.base m base (hs ++ cs) s := fun s mem =>
          (List.mem_append.mp mem).elim
            (fun mem' => (fresh s (List.mem_append_left _ mem')).last (pools.held s mem))
            fun mem' => ((freshC s mem').more (by simp)).last (pools.held s mem)
        have fresh₂ : ∀ s ∈ new, Fresh G.base m base [] s := fun s mem =>
          (newN s mem).last (poolN.held s mem)
        have last := fun s mem => (fresh₂ s mem).lasting now.first fun _ mem => nomatch mem
        have alone : ∀ s ∈ [(r 4 + 8#64, 40)], Away s new := by
          intro s mem t one
          exact (poolN.away t one s (.tail _ (List.mem_singleton.mp mem ▸ .head _))).symm
        replace ready := ready'.again now back last alone
        obtain ⟨own, pools, self, finish⟩ := own_run (f := g) (fs := fs) (r := r) (N := new)
          (pc := 0x7c7ca0#64) (w' := [(r 4 + 18446744073709551528#64, 88), (r 4 + 8#64, 40)])
          (l' := [(r 4 + 18446744073709551528#64, 88), (r 4 + 8#64, 40), (r 4, 8), (r 0, 8)]) now
          pools last (by region) (by region) (by region)
          (fun s mem t one => (poolN.away t one s (List.mem_append_left [(r 4, 8), (r 0, 8)]
            mem)).symm)
          (fun s mem t one => (List.mem_append.mp mem).elim (fun mem => farN t one s mem |>.symm)
            fun mem => apart s mem t one) back
        refine Leads.mono ?_ fun t back => finish _ t back
        have rows := (grow.entries rows (by omega)).same fun s mem =>
          same s (List.mem_append_right _ mem)
        refine leads_loadEach (u := r) (N := n + os.length) (hs₀ := hs ++ cs') (k := 0)
          (ks := cs') (D := C.deep + 88) (d := q 0) lib (coinInputs_more grow' gl)
          (grow'.outPoints list) ready (by omega) rows length cache.deep args view os.length 0 _ _
          _ hs [] t n (Nat.zero_add _) le_rfl ⟨code,
            own.cheaper (by unfold loadAllCost; omega), pools.split.1, pools.split.2,
            fun s one t two => (farC t two s one).symm,
            grow'.coinsIn (coins.same lib.maps fun s mem => same_trans (bytes s mem)
              (same s (List.mem_append_left _ mem))),
            fun s mem => pools.fresh _ s (List.mem_append_left _ mem), fun _ _ _ _ => rfl⟩
          ?mid kept ?_ ?_ ?_ ?done
        case mid => xgo_midway
        case done =>
          have live := now.live
          clear now back saved stores bytes kept
          intro q' g' last' hs' new' state mid kept
          obtain ⟨⟨sigs, scripts, merkle, sizes, code⟩, now, pool, other, far', coins, fresh₃,
            same'⟩ := state
          delta loadWrites loadHolds at *
          have still := now.world.still
          xgo_resume 80
          xgo_run
          xgo_return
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
        all_goals simp only [↓readPut]
      all_goals simp only [readMemory]
    case refine_1 =>
      refine ready_pool now (qs := []) pool.split.2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ le_rfl
        ?_ ?_ <;>
        try xgo_side
      exact Nat.le_add_right _ _
    case refine_2 => exact pool.split.2.able
    case refine_4 =>
      exact cache.same holds (pool.split.2.same (w := [(r 4 + 18446744073709551528#64, 88),
        (r 4 + 8#64, 40)]) (by region) (by region))
    all_goals first | exact Nat.le_add_right _ _ | xgo_side

end BtcLean.Impl.ISA.X86.Chain
