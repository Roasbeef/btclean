import BtcLean.Impl.ISA.RV64.Chain.PeriodBlock
import BtcLean.Impl.ISA.X86.Chain.Go.PoolMeet
import BtcLean.Impl.ISA.X86.Chain.PeriodScratch
import BtcLean.Impl.ISA.X86.Chain.PeriodStates
import BtcLean.Impl.ISA.X86.Chain.ThresholdWalk

/-!
  # One more node in btcd's loop over the periods on x86-64

  The function stores the last block of a period in the slice. Then it goes to the last block
  of the period before.

  Checked claims:
  * `leads_periodStore`: the loop goes on with the period before. If there is none, then the
    pointer is nil.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64.Go
  (Able ChainAt Given IndexView Slots StateView back back_add word_owned word_part)
open BtcLean.Impl.ISA.RV64.Chain (PeriodBlock PeriodSite free_same)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus Wide Go BlockRules

variable {G : Program} {S : Given} {V : IndexView} {W : StateView} {J : PeriodSite}
  {t o j' e v fs : Word} {cap j k : Nat} {ms : List (Word × Nat)}
  {c : Finmap fun _ : List (BitVec 8) => Nat} {r q : Nat → Word} {m heap : Memory} {g : Flags}

set_option maxRecDepth 65536 in
/-- The function stores the node and goes to the period before. -/
theorem leads_periodStore (libs : PeriodLibs G S V W t o j') (facts : PeriodFacts G S V J r m)
    (run : PeriodRun G S W J e cap j ms c r q m heap k) (more : j < cap) (lt : j < J.count)
    (at0 : q 0 = 1#64) (at1 : q 1 = BitVec.ofNat 64 cap) (at2 : q 2 = BitVec.ofNat 64 (j + 1))
    (at7 : q 7 = e)
    (node : readLE heap (r 4 + 18446744073709551528#64) 8 = back S J.a (j * J.period))
    (begun : ∀ s ∈ J.F.start, s ≤ medianTimePast (J.chain.drop (j * J.period))) :
    Leads G.p G.lib ⟨0x7bff90#64, q, g, heap, fs⟩
      (PeriodHead G S W J (j + 1) ms c r m fs k) := by
  have run' := run
  xperiod_open facts libs run
  have small := facts.window.small.1
  have voted' : ∀ t < j + 1, ∀ s ∈ J.F.start,
      s ≤ medianTimePast (J.chain.drop (t * J.period)) := fun t lt => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | rfl
    · exact voted t lt
    · exact begun
  have part := word_part (n := cap) e more
  have item := word_owned list more
  have place : e + (BitVec.ofNat 64 (j + 1) <<< 3 + 18446744073709551608#64) =
      e + BitVec.ofNat 64 (8 * j) := by
    bv_omega
  obtain ⟨d, at_⟩ : ∃ d, e + BitVec.ofNat 64 (8 * j) = d := ⟨_, rfl⟩
  rw [at_] at part item place
  have far' : Away (d, 8) [(r 4 + 18446744073709551416#64, 144),
    (r 4 + 18446744073709551592#64, 24), (r 4 + 8#64, 40), (J.i + 40#64, 4), (r 4, 8),
    (r 7, 16)] := fun s mem => (far s mem).mono part
  have bare : Skirts S.I [(d, 8)] := List.forall_mem_singleton.mpr fun x own hit =>
    skirts (e, 8 * cap) (by simp) x own (part x hit)
  have full : j * J.period < J.chain.length := by
    rw [facts.len]
    exact Nat.mul_lt_mul_of_pos_right lt (by have := facts.two; omega)
  have chain := facts.nodes.drop full.le
  obtain ⟨x, rest, eq⟩ := List.exists_cons_of_ne_nil
    (List.ne_nil_of_length_pos (l := J.chain.drop (j * J.period)) (by rw [List.length_drop]; omega))
  rw [eq] at chain
  generalize node_eq : back S J.a (j * J.period) = v at node chain
  have own := chain.1.own
  have shown' : Shown (reads G.p) 8 (v, 120) := chain.1.shown
  have height := chain.1.height
  have low := chain.1.low
  xgo_run
  xgo_meet_keep pool 0x7bffb8 [0, 1, 2, 7, 9 ↦ v] with q₁ heap₁
  replace ask := ask.same (m' := heap₁) (by region)
  replace free := free_same (m' := heap₁) free (by region)
  have ret₁ := ((show Same (r 4, 8) heap heap₁ by region).read .refl).trans ret
  have saved₁ := ((show Same (r 4 - 8#64, 8) heap heap₁ by
    simp only [subLiteral]
    region).read .refl).trans saved
  xgo_run
  rw [place] at *
  have store : Changes [(e, 8 * cap)] heap₁ (storeLE 8 heap₁ d v) :=
    changes_store (fun _ _ => rfl) part (.head _) v
  have able := now.able
  replace now := now.stores (store.mono fun s mem => by
    rw [List.mem_singleton.mp mem]; simp)
  replace map := libs.states.same (libs.states.same map bytes)
    (pool.same (w := [(e, 8 * cap)]) (fun s mem => ⟨s, by rw [List.mem_singleton.mp mem]; simp,
      .refl⟩) store)
  replace pool := pool.stores (fun s mem => able s (by
    rw [List.mem_singleton.mp mem]; simp)) store
  replace picks : Slots (storeLE 8 heap₁ d v) e (j + 1) fun t => back S J.a (t * J.period) := by
    have old : Slots heap₁ e j fun t => back S J.a (t * J.period) := picks.same (by region)
    have := old.push (by have := room.2; omega)
    rwa [node_eq, at_] at this
  have length : rest.length + 1 = (J.count - (j + 1)) * J.period + J.period := by
    have cut := congrArg List.length eq
    rw [List.length_drop, List.length_cons, facts.len] at cut
    rw [← cut, ← Nat.succ_mul, ← Nat.sub_mul]
    congr 1
    omega
  have two := facts.two
  have few := facts.low
  have later : back S v J.period = back S J.a ((j + 1) * J.period) := by
    rw [← node_eq, ← back_add, Nat.succ_mul]
  have next : ∀ (u : Nat → Word) (g' : Flags),
      Midway G 192 r m u (storeLE 8 heap₁ d v) → u 0 = 1#64 → u 1 = BitVec.ofNat 64 cap →
      u 2 = BitVec.ofNat 64 (j + 1) → (u 6).setWidth 32 = BitVec.ofNat 32 J.period → u 7 = e →
      u 9 = back S J.a ((j + 1) * J.period) →
      Leads G.p G.lib ⟨0x7bfe9c#64, u, g', storeLE 8 heap₁ d v, fs⟩
        (PeriodHead G S W J (j + 1) ms c r m fs k) := by
    intro u g' mid u0 u1 u2 u6 u7 u9
    obtain ⟨top₁, base₁, thread₁, low₁, high₁, forward₁, ret₁, saved₁⟩ := mid
    xgo_run 230
    refine .done ⟨rfl, rfl, e, cap, 1#64, ⟨now, pool, fun s mem => (fresh s mem).last
      (pool.held s mem), ⟨jumps, header, index, work, time⟩, by dsimp only; xgo_midway, ?_, ?_, ?_,
      ?_, ask.same (by dsimp only; region), free_same free (by dsimp only; region), list, far,
      ⟨more, room.2⟩, picks, map, valid, voted'⟩, ?_, ?_, ?_, ?_, ?_, ?_, .inr rfl⟩
    case refine_8 =>
      simp only [↓readPut]
      rw [u6]
      exact wide_small (by omega)
    all_goals dsimp only
    all_goals xperiod_side
  have up : BitVec.setWidth 32 (BitVec.ofNat 64 rest.length) -
      BitVec.setWidth 32 (BitVec.ofNat 64 J.period) =
      BitVec.ofNat 32 rest.length - BitVec.ofNat 32 J.period := by
    rw [narrow_ofNat, narrow_ofNat]
  rw [up]
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt lt) with last | more'
  · have last : J.count - (j + 1) = 0 := by omega
    rw [last, Nat.zero_mul, Nat.zero_add] at length
    have negative : (BitVec.ofNat 32 rest.length - BitVec.ofNat 32 J.period).toInt < 0 := by
      rw [BitVec.toInt_sub, toInt_small32 (by omega), toInt_small32 (by omega),
        Int.bmod_def]
      split_ifs <;> omega
    rw [ite_eq_left negative]
    have none := chain.drop (k := J.period) (by rw [List.length_cons]; omega)
    rw [List.drop_of_length_le (by rw [List.length_cons]; omega), ChainAt, later] at none
    xgo_run 220
    refine next _ _ (by xgo_midway) ?_ ?_ ?_ ?_ ?_ ?_
    case refine_4 => simp only [↓readPut, narrow_wide, narrow_ofNat]
    case refine_6 => simp only [↓readPut, none]
    all_goals xperiod_side
  · have some : J.period ≤ (J.count - (j + 1)) * J.period :=
      Nat.le_mul_of_pos_left _ (by omega)
    have above : BitVec.ofNat 32 rest.length - BitVec.ofNat 32 J.period =
        BitVec.ofNat 32 (rest.length - J.period) :=
      BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega)
    rw [above, toInt_small32 (by omega), ite_eq_right (by omega)]
    xgo_run
    rw [narrow_ofNat (a := rest.length), toInt_small32 (by omega), toInt_small32 (by omega),
      ite_eq_left (by omega)]
    refine leads_backWalk jumps now.world.still (l := x :: rest) (t := rest.length - J.period)
      ?_ (by rw [List.length_cons]; omega) ?_ (by x_side) fun u g' at_u found kept clear => ?_
    · simpa only [↓readPut] using chain
    · simp only [↓readPut]
      exact wide_small (by omega)
    have prior : u 9 = back S J.a ((j + 1) * J.period) := by
      rw [at_u, ← later]
      simp only [↓readPut]
      congr 1
      rw [List.length_cons]
      omega
    have same (i : Nat) (mem : i ∈ [0, 1, 2, 4, 5, 7, 14, 46, 47]) : u i = q₁ i := by
      rw [kept i ?_]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [↓readPut] <;> first | rfl | assumption | (symm; assumption)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
        omega
    have six : u 6 = BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 J.period)) := by
      rw [kept 6 (by decide)]
      simp only [↓readPut]
    have home₁ : Same (r 4, 8) heap₁ (storeLE 8 heap₁ d v) := by region
    have base₁ : Same (r 4 - 8#64, 8) heap₁ (storeLE 8 heap₁ d v) := by
      simp only [subLiteral]
      region
    refine next _ _ ⟨?_, ?_, ?_, ?_, ?_, clear, (home₁.read .refl).trans ret₁,
      (base₁.read .refl).trans saved₁⟩ ?_ ?_ ?_ ?_ ?_ prior
    case refine_9 => rw [six, narrow_wide, narrow_ofNat]
    all_goals rw [same _ (by decide)]
    all_goals assumption

end BtcLean.Impl.ISA.X86.Chain
