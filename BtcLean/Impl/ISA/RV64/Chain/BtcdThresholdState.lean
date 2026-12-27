import BtcLean.Impl.ISA.RV64.Chain.BtcdPeriodCompute
import BtcLean.Impl.ISA.RV64.Chain.BtcdPeriodStart

/-!
  # The soft fork state of btcd on RV64

  `thresholdState` computes the state of a soft fork for the block behind a node. It keeps the
  states at the ends of the periods in a map.

  Checked claims:
  * `leads_thresholdState`: the function returns the state of the fork by the rules of btcd. The
    map has only right states after the call.
  * `leads_askThreshold`: the call from another function that owns the map.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BtcLean.Consensus BlockRules

variable {G : Program} {S : Given} {V : IndexView} {W : StateView}
  {t o g g' : Word} {T : Hash256 → List BlockHeader} {f : List (BitVec 8) → Word}
  {n period threshold cost depth : Nat} {F : SoftFork} {d b i p : Word} {l : List BlockHeader}
  {old : List (Word × Nat)} {r : Nat → Word} {m : Memory}
  {c : Finmap fun _ : List (BitVec 8) => Nat}

set_option maxRecDepth 65536 in
/-- The loops can rely on the inputs of the call. -/
theorem PeriodCall.facts (call : PeriodCall G S V T f n F d b i p period threshold l r m)
    (ready : Ready G S r m [(r 2 + 8#64, 40), (i + 40#64, 4)] ([(r 13, 16)] ++ old)
      (depth + 200) cost) (full : period ≤ l.length)
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 40)) :
    PeriodFacts G S V (periodSite S T f n F d b i p period threshold l old cost r) r := by
  have two := call.two
  have rem : l.length % period < period := Nat.mod_lt _ (by omega)
  have cut : (l.drop (l.length % period)).length = l.length / period * period := by
    rw [List.length_drop]
    have := Nat.div_add_mod' l.length period
    omega
  have low : l.length < 2 ^ 31 := by
    have chain := call.chain
    cases l with
    | nil => exact Nat.two_pow_pos 31
    | cons h l =>
      rw [List.length_cons]
      exact chain.1.low
  have owned := Stack.owned ready.stack (n := 200) (by omega) (by decide)
  simp only [subLiteral] at owned
  have ready' := ready.known
  have separate := ready'.separate
  have away := ready'.frame (n := 200) (by omega)
  simp only [subLiteral, List.cons_append, List.nil_append] at away
  simp only [Separate, List.cons_append, List.nil_append, and_true] at separate
  exact {
    site := call.site
    fork := call.fork
    window := call.window
    two := two
    nodes := call.chain.drop (by omega)
    len := cut
    few := call.few
    low := by
      change (l.drop (l.length % period)).length < 2 ^ 31
      rw [List.length_drop]
      omega
    known := fun s x t eq => call.known (l.take (l.length % period) ++ s) x t (by
      rw [List.append_assoc, ← eq]
      exact (List.take_append_drop _ _).symm)
    shown := call.shown
    own := call.own
    map := call.map
    spill := spill
    frame := owned
    away := away
    away₁ := separate.1
    away₂ := separate.2
    thread := ready.thread
    link := ready.link }

/-- `thresholdState` returns the state of the fork `F` for the block behind the chain `l`. -/
theorem leads_thresholdState (libs : PeriodLibs G S V W t o g g') (code : VoteCode G m)
    (call : PeriodCall G S V T f n F d b i p period threshold l r m)
    (states : StatesAt G W T F period threshold m p old c)
    (ready : Ready G S r m [(r 2 + 8#64, 40), (i + 40#64, 4)] ([(r 13, 16)] ++ old)
      (G.deep + 128 + 72 + 256 + 192 + 80 + 136 + 32 + 96 + 200) cost)
    (cheap : periodCost G W (l.length / period) c.keys.card ≤ cost)
    (able : ∀ s ∈ old, Able G S s) (apart : ∀ s ∈ old, Away s [(r 13, 16)])
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 40)) :
    Leads G.p G.lib ⟨btcdRV64ThresholdStateBase, r, m⟩
      (Returned G ⟨btcdRV64ThresholdStateBase, r, m⟩
        ([(r 2 + 8#64, 40), (i + 40#64, 4)] ++ old) cost fun q heap =>
          q 10 = BitVec.ofNat 64 (stateCode (F.state period threshold l)) ∧ q 11 = 0#64 ∧
          readLE heap (i + 40#64) 4 = 0#64 ∧
          ∃ ms c', StatesAt G W T F period threshold heap p ms c' ∧
            c'.keys.card ≤ c.keys.card + l.length / period ∧ ∀ s ∈ ms, Fresh G m heap old s) := by
  rw [periodCost] at cheap
  refine (leads_periodStart libs code call ready (by omega) states able apart spill).bind
    fun s next => ?_
  rcases next with back | ⟨⟨free, full⟩, head⟩
  · refine .done { back with out := ?_ }
    obtain ⟨one, two, three, same⟩ := back.out
    refine ⟨one, two, three, old, c, ⟨libs.states.same states.map same, states.valid⟩,
      Nat.le_add_right _ _, fun s mem x hit => ⟨(able s mem x hit).1, (able s mem x hit).2.1,
        back.live x ?_, fun _ => ⟨s, mem, hit⟩⟩⟩
    exact (ready.shown s (List.mem_append_right _ mem) x hit).live
  have facts := call.facts ready full spill
  refine (leads_periodCollect (rest := l.length / period *
    (36 * G.fee + 352 + W.total (c.keys.card + l.length / period))) libs facts (Nat.zero_le _)
    ?_ head).bind fun s stop => ?_
  · change (l.length / period - 0) * (16 * G.fee + 176 + 32 * (l.length / period)) +
      W.total c.keys.card + _ ≤ _
    rw [Nat.sub_zero]
    omega
  obtain ⟨j, ms', c', k', le, size, enough, stop⟩ := stop
  refine (leads_periodKnown libs facts le stop).bind fun s head => ?_
  refine (leads_periodCompute libs facts le le_rfl size ?_ head).mono fun s back => ?_
  · exact (Nat.mul_le_mul_right _ le).trans enough
  refine Returned.imp back fun q heap ⟨one, two, three, ms, c'', map, card, fresh, valid⟩ =>
    ⟨?_, two, three, ms, c'', ⟨map, valid⟩, card, fresh⟩
  rw [one, SoftFork.state, ite_eq_right free, deploymentState_last (by have := call.two; omega)]
  rfl

/-- A call of `thresholdState`. The caller owns the ranges `ms` of the map as a pool. The call
may give the map new ranges. -/
theorem leads_askThreshold {A : Activation} {sp : Word} {w ls new ms : List (Word × Nat)}
    {k : Nat} {m' : Memory} {post : State → Prop} (libs : PeriodLibs G S V W t o g g')
    (code : VoteCode G m') (call : PeriodCall G S V T f n F d b i p period threshold l r m')
    (states : StatesAt G W T F period threshold m' p ms c) (now : Now G S A sp depth w ls new k m)
    (pool : Pool G S A sp ls ms m) (stores : Changes w m m') (link : (r 1).toNat % 2 = 0)
    (top : r 2 = sp) (thread : r 27 = G.thread)
    (deep : G.deep + 128 + 72 + 256 + 192 + 80 + 136 + 32 + 96 + 200 ≤ depth)
    (sub : Covered [(sp + 8#64, 40), (i + 40#64, 4)] w)
    (use : Covered [(sp + 8#64, 40), (i + 40#64, 4)] ls) (inner : Covered w ls)
    (object : Covered [(r 13, 16)] ls)
    (separate : Separate [(sp + 8#64, 40), (i + 40#64, 4)] [(r 13, 16)])
    (cheap : periodCost G W (l.length / period) c.keys.card ≤ k)
    (spill : Owned G.p.readable G.p.writable 8 (sp + 8#64, 40))
    (next : ∀ q heap, q 2 = sp → q 27 = G.thread → Now G S A sp depth w ls new k m' →
      Now G S A sp depth w ls new (k - periodCost G W (l.length / period) c.keys.card) heap →
      Still S.I S.start heap → Spares ls [(sp + 8#64, 40), (i + 40#64, 4)] m' heap →
      (q 10 = BitVec.ofNat 64 (stateCode (F.state period threshold l)) ∧ q 11 = 0#64 ∧
        readLE heap (i + 40#64) 4 = 0#64 ∧ ∃ ms' c',
          StatesAt G W T F period threshold heap p ms' c' ∧
          c'.keys.card ≤ c.keys.card + l.length / period ∧ Pool G S A sp ls ms' heap ∧
          ∀ s ∈ ms', Fresh G A.mem heap ms s) → Frozen G.p m' heap →
      Leads G.p G.lib ⟨r 1, q, heap⟩ post) :
    Leads G.p G.lib ⟨btcdRV64ThresholdStateBase, r, m'⟩ post := by
  subst top
  have ready := now.ready_pool pool stores link rfl thread sub use object deep cheap separate
  refine leads_renew now pool (ks := []) .nil (fun _ _ _ mem => (nomatch mem))
    (leads_thresholdState libs code call states ready le_rfl pool.able (fun s mem u one => by
      obtain ⟨q, two, part⟩ := object u one
      exact fun x hit other => pool.away s mem q two x hit (part x other)) spill) stores rfl
    thread sub use inner cheap fun q heap top thread was after still spares out frozen => ?_
  obtain ⟨renew, -, -, state, error, free, ms', c', states, card, fresh⟩ := out
  obtain ⟨pool', -, fresh'⟩ := renew ms' fresh
  exact next q heap top thread was after still spares
    ⟨state, error, free, ms', c', states, card, pool', fresh'⟩ frozen

end BtcLean.Impl.ISA.RV64.Chain
