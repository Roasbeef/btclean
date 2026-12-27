import BtcLean.Impl.ISA.RV64.Chain.BtcdPeriodBack
import BtcLean.Impl.ISA.RV64.Chain.BtcdPeriodRoom

/-!
  # One more node in btcd's loop over the periods on RV64

  The function stores the last block of a period in the slice. Then it goes to the last block
  of the period before.

  Checked claims:
  * `leads_periodStore`: the loop goes on with the period before. If there is none, then the
    pointer is nil.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BtcLean.Consensus BlockRules

variable {G : Program} {S : Given} {V : IndexView} {W : StateView} {J : PeriodSite}
  {t o g g' e v u : Word} {cap j k : Nat} {ms : List (Word × Nat)}
  {c : Finmap fun _ : List (BitVec 8) => Nat} {r q : Nat → Word} {m heap : Memory}

/-- The head of the loop that goes back. The slice has the last blocks of `j` periods, and the
next one is at X5. -/
def PeriodHead (G : Program) (S : Given) (W : StateView) (J : PeriodSite) (j : Nat)
    (ms : List (Word × Nat)) (c : Finmap fun _ : List (BitVec 8) => Nat) (r : Nat → Word)
    (m : Memory) (k : Nat) (s : State) : Prop :=
  s.pc = 0x2ecb36#64 ∧ ∃ e cap u, PeriodRun G S W J e cap j ms c r s.regs m s.mem k ∧
    s.regs 5 = back S J.a (j * J.period) ∧ s.regs 6 = u ∧ s.regs 7 = BitVec.ofNat 64 j ∧
    s.regs 8 = BitVec.ofNat 64 cap ∧ s.regs 9 = e ∧ s.regs 10 = BitVec.ofNat 64 J.period ∧
    (u = 0#64 ∧ j = 0 ∧ cap = 0 ∨ u = 1#64)

private theorem word_kept (x : Word) : BitVec.setWidth 64 (BitVec.setWidth 64 (x >>> 0)) = x := by
  simp

/-- One more word in an array. -/
theorem slots_push {p : Word} {f : Nat → Word} {n : Nat} (h : Slots m p n f) (small : n < 2 ^ 32) :
    Slots (storeLE 8 m (p + BitVec.ofNat 64 (8 * n)) (f n)) p (n + 1) f := fun i lt => by
  rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | rfl
  · refine (Same.read (r := (p + BitVec.ofNat 64 (8 * i), 8)) ?_ .refl).trans (h i lt)
    exact same_store same_refl
      (slots_apart (n := n + 1) (by omega) (by omega) (by omega) (by omega)) _
  · simp only [readMemory]
    exact word_kept _

set_option maxRecDepth 65536 in
/-- The function stores the node and goes to the period before. -/
theorem leads_periodStore (libs : PeriodLibs G S V W t o g g') (facts : PeriodFacts G S V J r)
    (run : PeriodRun G S W J e cap j ms c r q m heap k) (more : j < cap) (lt : j < J.count)
    (at5 : q 5 = 1#64) (at6 : q 6 = BitVec.ofNat 64 cap) (at9 : q 9 = e)
    (at11 : q 11 = BitVec.ofNat 64 (j + 1))
    (node : readLE heap (r 2 + 18446744073709551536#64) 8 = back S J.a (j * J.period))
    (begun : ∀ s ∈ J.F.start, s ≤ medianTimePast (J.chain.drop (j * J.period))) :
    Leads G.p G.lib ⟨0x2ecbda#64, q, heap⟩ (PeriodHead G S W J (j + 1) ms c r m k) := by
  period_open facts libs run
  have voted' : ∀ t < j + 1, ∀ s ∈ J.F.start,
      s ≤ medianTimePast (J.chain.drop (t * J.period)) := fun t lt => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | rfl
    · exact voted t lt
    · exact begun
  have part := word_part (n := cap) e more
  have item := word_owned list more
  have place : (BitVec.ofNat 64 (j + 1) + 18446744073709551615#64) <<< 3 + e =
      e + BitVec.ofNat 64 (8 * j) := by
    bv_omega
  obtain ⟨d, at_⟩ : ∃ d, e + BitVec.ofNat 64 (8 * j) = d := ⟨_, rfl⟩
  rw [at_] at part item place
  have far' : Away (d, 8) [(r 2 + 18446744073709551416#64, 152), (r 2 + 8#64, 40),
    (J.i + 40#64, 4), (r 13, 16)] := fun s mem => (far s mem).mono part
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
  have shown' := chain.1.shown
  have height := chain.1.height
  have low := chain.1.low
  go_run
  rw [place]
  go_meet_keep pool 0x2ecc06 [5, 6, 9, 11, 15 ↦ v, 8 ↦ d] with q₁ heap
  go_run
  have store : Changes [(e, 8 * cap)] heap (storeLE 8 heap d v) :=
    changes_store (fun _ _ => rfl) part (.head _) v
  have able := now.able
  replace now := now.stores (store.mono fun s mem => by
    rw [List.mem_singleton.mp mem]; simp)
  replace map := libs.states.same (libs.states.same map bytes)
    (pool.same (w := [(e, 8 * cap)]) (fun s mem => ⟨s, by rw [List.mem_singleton.mp mem]; simp,
      .refl⟩) store)
  replace pool := pool.stores (fun s mem => able s (by
    rw [List.mem_singleton.mp mem]; simp)) store
  replace picks : Slots (storeLE 8 heap d v) e (j + 1) fun t => back S J.a (t * J.period) := by
    have old : Slots heap e j fun t => back S J.a (t * J.period) :=
      picks.same (by region)
    have := slots_push old (by have := room.2; omega)
    rwa [node_eq, at_] at this
  have next : ∀ u : Nat → Word, u 2 = r 2 + 18446744073709551416#64 → u 27 = G.thread →
      u 5 = 1#64 → u 6 = BitVec.ofNat 64 cap → u 9 = e → u 11 = BitVec.ofNat 64 (j + 1) →
      u 14 = BitVec.ofNat 64 J.period → u 15 = back S J.a ((j + 1) * J.period) →
      Leads G.p G.lib ⟨0x2ecb2c#64, u, storeLE 8 heap d v⟩
        (PeriodHead G S W J (j + 1) ms c r m k) := by
    intro u at2 at27 at5 at6 at9 at11 at14 at15
    go_run 198
    refine .done ⟨rfl, e, cap, 1#64, ?_, ?_, ?_, ?_, ?_, ?_, ?_, .inr rfl⟩
    all_goals dsimp only
    · refine ⟨now, pool, fun s mem => (fresh s mem).last (pool.held s mem),
        ⟨jumps, votes, header, index, work, time⟩, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ask.same (by region), free_same free (by region), list, far, ⟨more, room.2⟩, picks,
        map, valid, voted'⟩
      all_goals period_side
    all_goals period_side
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
  rw [height_signed (by omega)]
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt lt) with last | more'
  · have last : J.count - (j + 1) = 0 := by omega
    rw [last, Nat.zero_mul, Nat.zero_add] at length
    have below : BitVec.ofNat 64 rest.length - BitVec.ofNat 64 J.period =
        18446744073709551615#64 := by
      bv_omega
    rw [below, ite_eq_left (by decide)]
    have none := chain.drop (k := J.period) (by rw [List.length_cons]; omega)
    rw [List.drop_of_length_le (by rw [List.length_cons]; omega), ChainAt, later] at none
    go_run 188
    refine next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp only [↓readPut, none]
  · have some : J.period ≤ (J.count - (j + 1)) * J.period :=
      Nat.le_mul_of_pos_left _ (by omega)
    have above : BitVec.ofNat 64 rest.length - BitVec.ofNat 64 J.period =
        BitVec.ofNat 64 (rest.length - J.period) :=
      BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega)
    rw [above, height_signed (by omega), ite_eq_right (by
      rw [BitVec.toInt_eq_toNat_of_lt (by rw [BitVec.toNat_ofNat]; omega)]
      omega)]
    go_run 438
    rw [ite_eq_left ((count_le (by omega) (by omega)).mpr (by omega))]
    refine leads_priorPeriod votes now.world.still (l := x :: rest) (t := rest.length - J.period)
      ?_ (by rw [List.length_cons]; omega) (by simp only [↓readPut]) fun u found kept => ?_
    · simpa only [↓readPut] using chain
    refine next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp only [↓readPut, readKnown]
    rw [← later]
    congr 1
    rw [List.length_cons]
    omega

end BtcLean.Impl.ISA.RV64.Chain
