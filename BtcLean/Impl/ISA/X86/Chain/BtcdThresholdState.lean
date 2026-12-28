import BtcLean.Impl.ISA.RV64.Chain.PeriodCall
import BtcLean.Impl.ISA.X86.Chain.BtcdPeriodCollect
import BtcLean.Impl.ISA.X86.Chain.BtcdPeriodCompute
import BtcLean.Impl.ISA.X86.Chain.BtcdPeriodKnown
import BtcLean.Impl.ISA.X86.Chain.BtcdPeriodStart
import BtcLean.Impl.ISA.X86.Chain.Go.Weaken

/-!
  # The soft fork state of btcd on x86-64

  `thresholdState` computes the state of a soft fork for the block behind a node. It keeps the
  states at the ends of the periods in a map.

  Checked claims:
  * `leads_thresholdState`: the function returns the state of the fork by the rules of btcd,
    given that `thresholdStateTransition` answers right. The map has only right states after
    the call.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Able ChainAt Fresh Given IndexView StateView)
open BtcLean.Impl.ISA.RV64.Chain (StatesAt periodCost)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus Wide Go BlockRules

variable {G : Program} {S : Given} {V : IndexView} {W : StateView} {t o j : Word}
  {T : Hash256 → List BlockHeader} {f : List (BitVec 8) → Word}
  {n period threshold cost : Nat} {F : SoftFork} {d b i p : Word} {l : List BlockHeader}
  {old : List (Word × Nat)} {r : Nat → Word} {m : Memory} {g : Flags} {fs : Word}
  {c : Finmap fun _ : List (BitVec 8) => Nat}

set_option maxRecDepth 65536 in
/-- The loops can rely on the inputs of the call. -/
theorem ThresholdCall.facts (call : ThresholdCall G S V T f n F d b i p period threshold l r m)
    (ready : Ready G S r m [(r 4 + 8#64, 40), (i + 40#64, 4)] ([(r 7, 16)] ++ old)
      (G.deep + 1280) cost) (full : period ≤ l.length)
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 40)) :
    PeriodFacts G S V (periodSite S T f n F d b i p period threshold l old cost r) r m := by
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
  have owned := ready.owned (n := 200) (by omega) rfl
  have below := ready.below (n := 200) (by omega) (by omega)
  have ready' := ready.known
  have separate := ready'.separate
  have clear := ready'.clear
  have away := ready'.frame (n := 200) (by omega)
  simp only [subLiteral, List.cons_append, List.nil_append] at owned below away
  simp only [RV64.Go.Separate, List.cons_append, List.nil_append, and_true] at separate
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
    away := fun s mem => away s (by
      simp only [periodSite, List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
      rcases mem with rfl | rfl | rfl <;> simp)
    away₁ := separate.1
    away₂ := away_cons (clear _ (.tail _ (.head _))).symm separate.2
    zero := ready.zero
    thread := ready.thread
    home := ready.top
    link := ready.link
    below := below }

/-- `thresholdState` returns the state of the fork `F` for the block behind the chain `l`. -/
theorem leads_thresholdState (libs : PeriodLibs G S V W t o j)
    (step : ThresholdStep G V T f n F i period threshold l) (code : VoteCode G m)
    (call : ThresholdCall G S V T f n F d b i p period threshold l r m)
    (states : StatesAt G.base W T F period threshold m p old c)
    (ready : Ready G S r m [(r 4 + 8#64, 40), (i + 40#64, 4)] ([(r 7, 16)] ++ old)
      (G.deep + 1280) cost)
    (cheap : periodCost G.base W (l.length / period) c.keys.card ≤ cost)
    (able : ∀ s ∈ old, Able G.base S s) (apart : ∀ s ∈ old, Away s [(r 4, 8), (r 7, 16)])
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 40)) :
    Leads G.p G.lib ⟨btcdAMD64ThresholdStateBase, r, g, m, fs⟩
      (Returned G ⟨btcdAMD64ThresholdStateBase, r, g, m, fs⟩
        ([(r 4 + 8#64, 40), (i + 40#64, 4)] ++ old) cost fun q heap =>
          q 0 = BitVec.ofNat 64 (stateCode (F.state period threshold l)) ∧ q 3 = 0#64 ∧
          readLE heap (i + 40#64) 4 = 0#64 ∧
          ∃ ms c', StatesAt G.base W T F period threshold heap p ms c' ∧
            c'.keys.card ≤ c.keys.card + l.length / period ∧
            ∀ s ∈ ms, Fresh G.base m heap old s) := by
  have fee : G.base.fee = G.fee := rfl
  rw [periodCost, fee] at cheap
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
  have answers : ThresholdStep G V T f n F i period threshold (l.drop (l.length % period)) :=
    ⟨fun S r g m fs d b s h y older t o j libs logs logger code part =>
      step.step S r g m fs d b s h y older t o j libs logs logger code
        (part.trans (List.drop_suffix _ _))⟩
  refine (leads_periodCollect (rest := l.length / period *
    (36 * G.fee + 352 + W.total (c.keys.card + l.length / period))) libs facts (Nat.zero_le _)
    ?_ head).bind fun s known => ?_
  · change (l.length / period - 0) * (16 * G.fee + 176 + 32 * (l.length / period)) +
      W.total c.keys.card + _ ≤ _
    rw [Nat.sub_zero]
    omega
  obtain ⟨u, ms', c', k', le, size, enough, stop | forward⟩ := known
  all_goals
    have done : ∀ s, PeriodForward G S W (periodSite S T f n F d b i p period threshold l old
        cost r) u u ms' c' r m fs k' s → Leads G.p G.lib s
        (Returned G ⟨btcdAMD64ThresholdStateBase, r, g, m, fs⟩
          ([(r 4 + 8#64, 40), (i + 40#64, 4)] ++ old) cost fun q heap =>
            q 0 = BitVec.ofNat 64 (stateCode (F.state period threshold l)) ∧ q 3 = 0#64 ∧
            readLE heap (i + 40#64) 4 = 0#64 ∧
            ∃ ms c', StatesAt G.base W T F period threshold heap p ms c' ∧
              c'.keys.card ≤ c.keys.card + l.length / period ∧
              ∀ s ∈ ms, Fresh G.base m heap old s) := fun s head => by
      refine (leads_periodCompute (g := g) libs facts answers le le_rfl size ?_ head).mono
        fun s back => ?_
      · exact (Nat.mul_le_mul_right _ le).trans enough
      refine Returned.imp back fun q heap ⟨one, two, three, ms, c'', map, card, fresh, valid⟩ =>
        ⟨?_, two, three, ms, c'', ⟨map, valid⟩, card, fresh⟩
      rw [one, SoftFork.state, ite_eq_right free,
        deploymentState_last (by have := call.two; omega)]
      rfl
  · exact (leads_periodKnown libs facts stop).bind done
  · exact done _ forward

end BtcLean.Impl.ISA.X86.Chain
