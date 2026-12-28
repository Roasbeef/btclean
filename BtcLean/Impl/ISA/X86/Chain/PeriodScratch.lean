import BtcLean.Impl.ISA.RV64.Chain.PeriodBlock
import BtcLean.Impl.ISA.X86.Chain.PeriodTactic

/-!
  # The scratch words in the frame of btcd's loop over the periods on x86-64

  The function keeps its loop variables in one part of the frame. All other facts about the run
  stay true when it writes there.

  Checked claims:
  * `PeriodRun.next`: the run goes on after a call that keeps the frame.
  * `PeriodRun.scratch`: the run goes on with new loop variables.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Able Fresh Given IndexView Now Pool StateView hashKey)
open BtcLean.Impl.ISA.RV64.Chain (PeriodSite free_same)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Consensus Wide Go BlockRules

variable {G : Program} {S : Given} {V : IndexView} {W : StateView} {J : PeriodSite}
  {t o j' e : Word} {cap j k k' : Nat} {ms ms' : List (Word × Nat)}
  {c c' : Finmap fun _ : List (BitVec 8) => Nat} {r q u : Nat → Word} {m heap heap' : Memory}

/-- The run goes on with the memory `heap'`. -/
theorem PeriodRun.next (run : PeriodRun G S W J e cap j ms c r q m heap k)
    (now : Now G.base S ⟨r 4, [(r 4 + 8#64, 40), (J.i + 40#64, 4)] ++ J.old, J.cost, m⟩
      (r 4 + 18446744073709551416#64) (G.deep + 1080)
      [(r 4 + 18446744073709551416#64, 144), (r 4 + 18446744073709551560#64, 32),
        (r 4 + 18446744073709551592#64, 24), (r 4 + 8#64, 40), (J.i + 40#64, 4), (e, 8 * cap)]
      [(r 4 + 18446744073709551416#64, 144), (r 4 + 18446744073709551560#64, 32),
        (r 4 + 18446744073709551592#64, 24), (r 4 + 8#64, 40), (J.i + 40#64, 4), (e, 8 * cap),
        (r 4, 8), (r 7, 16)] [] k' heap')
    (pool : Pool G.base S ⟨r 4, [(r 4 + 8#64, 40), (J.i + 40#64, 4)] ++ J.old, J.cost, m⟩
      (r 4 + 18446744073709551416#64)
      [(r 4 + 18446744073709551416#64, 144), (r 4 + 18446744073709551560#64, 32),
        (r 4 + 18446744073709551592#64, 24), (r 4 + 8#64, 40), (J.i + 40#64, 4), (e, 8 * cap),
        (r 4, 8), (r 7, 16)] ms' heap')
    (map : W.holds heap' J.p ms' c') (fresh : ∀ s ∈ ms', Fresh G.base m heap' J.old s)
    (valid : ∀ b s, c'.lookup b = some s → ∃ H, b = hashKey H ∧ J.T H ≠ [] ∧ s = J.code H)
    (code : VoteCode G heap') (mid : Midway G 192 r m u heap')
    (free : readLE heap' (J.i + 40#64) 4 = 0#64)
    (spill : Same (r 4 + 24#64, 24) heap heap')
    (wide : Same (r 4 + 18446744073709551492#64, 4) heap heap')
    (ask : Same (r 7, 16) heap heap') (list : Same (e, 8 * cap) heap heap') :
    PeriodRun G S W J e cap j ms' c' r u m heap' k' where
  now := now
  pool := pool
  fresh := fresh
  code := code
  mid := mid
  methods := (spill.read (by region)).trans run.methods
  object := (spill.read (by region)).trans run.object
  cell := (spill.read (by region)).trans run.cell
  window := (wide.read .refl).trans run.window
  ask := run.ask.same ask
  free := free
  list := run.list
  far := run.far
  room := run.room
  picks := run.picks.same fun x hit => list x (Part.head (by have := run.room.1; omega) x hit)
  map := map
  valid := valid
  begun := run.begun

set_option maxRecDepth 65536 in
/-- The function has changed only its loop variables. -/
theorem PeriodRun.scratch (libs : PeriodLibs G S V W t o j') (facts : PeriodFacts G S V J r m)
    (run : PeriodRun G S W J e cap j ms c r q m heap k)
    (stores : Changes [(r 4 + 18446744073709551490#64, 2), (r 4 + 18446744073709551496#64, 64)]
      heap heap') (code : VoteCode G heap') (mid : Midway G 192 r m u heap') :
    PeriodRun G S W J e cap j ms c r u m heap' k := by
  have run' := run
  xperiod_open facts libs run
  have inner : Covered [(r 4 + 18446744073709551490#64, 2), (r 4 + 18446744073709551496#64, 64)]
      [(r 4 + 18446744073709551416#64, 144)] := by region
  have able : ∀ s ∈ [(r 4 + 18446744073709551490#64, 2), (r 4 + 18446744073709551496#64, 64)],
      Able G.base S s := fun s mem => by
    obtain ⟨q, one, part⟩ := inner s mem
    rw [List.mem_singleton.mp one] at part
    exact (now.able _ (.head _)).part part
  have pool' := pool.stores able stores
  refine run'.next (now.stores (by region)) pool'
    (libs.states.same map (pool.same (fun s mem => ?_) stores))
    (fun s mem => (fresh s mem).last (pool'.held s mem)) valid code mid
    (free_same free (by region)) ?_ ?_ ?_ ?_
  case refine_1 =>
    obtain ⟨q, one, part⟩ := inner s mem
    rw [List.mem_singleton.mp one] at part
    exact ⟨_, .head _, part⟩
  all_goals region

end BtcLean.Impl.ISA.X86.Chain
