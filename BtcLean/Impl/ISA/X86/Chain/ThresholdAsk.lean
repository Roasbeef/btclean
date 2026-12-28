import BtcLean.Impl.ISA.X86.Chain.BtcdThresholdState
import BtcLean.Impl.ISA.X86.Chain.Go.PoolCall

/-!
  # A call of `thresholdState` on x86-64

  The caller owns the ranges of the map of states as a pool. The call may give the map new
  ranges.

  Checked claims:
  * `leads_askThreshold`: given that `thresholdStateTransition` answers right, a caller gets
    the state of the fork and a pool with the new ranges of the map.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.RV64.Go
  (Activation Fresh Given IndexView Now Pool Separate StateView)
open BtcLean.Impl.ISA.RV64.Chain (StatesAt periodCost)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Wide (Keeps Frozen)
open BtcLean.Consensus Wide Go BlockRules

variable {G : Program} {S : Given} {A : Activation} {V : IndexView} {W : StateView}
  {T : Hash256 → List BlockHeader} {f : List (BitVec 8) → Word}
  {n period threshold depth k : Nat} {F : SoftFork} {d b i p sp fs t o j : Word}
  {l : List BlockHeader} {w ls new ms : List (Word × Nat)} {r : Nat → Word} {g : Flags}
  {m m' : Memory} {c : Finmap fun _ : List (BitVec 8) => Nat} {post : State → Prop}

set_option maxRecDepth 65536 in
/-- A call of `thresholdState` from a function that owns the map. -/
theorem leads_askThreshold (libs : PeriodLibs G S V W t o j)
    (step : ThresholdStep G V T f n F i period threshold l) (code : VoteCode G m')
    (call : ThresholdCall G S V T f n F d b i p period threshold l r m')
    (states : StatesAt G.base W T F period threshold m' p ms c)
    (now : Now G.base S A sp depth w ls new k m) (pool : Pool G.base S A sp ls ms m)
    (stores : Changes w m m') (link : Canonical (readLE m' sp 8)) (high : sp.toNat + 8 ≤ G.top)
    (clear : Away (sp, 8) [(sp + 8#64, 40), (i + 40#64, 4)]) (forward : Forward r)
    (low_zero : r 46 = 0#64) (high_zero : r 47 = 0#64) (top : r 4 = sp)
    (thread : r 14 = G.thread) (deep : G.deep + 1280 ≤ depth)
    (sub : Covered [(sp + 8#64, 40), (i + 40#64, 4)] w)
    (use : Covered [(sp + 8#64, 40), (i + 40#64, 4)] ls) (inner : Covered w ls)
    (object : Covered [(r 7, 16)] ls) (home : Covered [(sp, 8)] ls)
    (separate : Separate [(sp + 8#64, 40), (i + 40#64, 4)] [(r 7, 16)])
    (cheap : periodCost G.base W (l.length / period) c.keys.card ≤ k)
    (spill : Owned (reads G.p) (writes G.p) 8 (sp + 8#64, 40))
    (next : ∀ q g' heap, q 4 = r 4 + 8#64 → Keeps savedGo q r → Forward q →
      Now G.base S A sp depth w ls new k m' →
      Now G.base S A sp depth w ls new (k - periodCost G.base W (l.length / period) c.keys.card)
        heap →
      Still S.I S.start heap → Spares ls [(sp + 8#64, 40), (i + 40#64, 4)] m' heap →
      (q 0 = BitVec.ofNat 64 (stateCode (F.state period threshold l)) ∧ q 3 = 0#64 ∧
        readLE heap (i + 40#64) 4 = 0#64 ∧ ∃ ms' c',
          StatesAt G.base W T F period threshold heap p ms' c' ∧
          c'.keys.card ≤ c.keys.card + l.length / period ∧ Pool G.base S A sp ls ms' heap ∧
          ∀ s ∈ ms', Fresh G.base A.mem heap ms s) → Frozen (user G.p) m' heap →
      Leads G.p G.lib ⟨readLE m' (r 4) 8, q, g', heap, fs⟩ post) :
    Leads G.p G.lib ⟨btcdAMD64ThresholdStateBase, r, g, m', fs⟩ post := by
  subst top
  have ready := ready_pool now pool stores link high clear forward low_zero high_zero rfl thread
    sub use object deep cheap separate
  have apart : ∀ s ∈ ms, Away s [(r 4, 8), (r 7, 16)] := fun s mem u one => by
    obtain ⟨q, two, part⟩ : ∃ q ∈ ls, Part u q := by
      rcases List.mem_cons.mp one with rfl | one
      · exact home _ (.head _)
      · exact object u one
    exact fun x hit other => pool.away s mem q two x hit (part x other)
  refine leads_renew now pool (ks := []) .nil (fun _ _ _ mem => (nomatch mem))
    (leads_thresholdState libs step code call states ready le_rfl pool.able apart spill) stores rfl
    sub use inner cheap fun q g' heap top same forward was after still spares out frozen => ?_
  obtain ⟨renew, -, -, state, error, free, ms', c', states, card, fresh⟩ := out
  obtain ⟨pool', -, fresh'⟩ := renew ms' fresh
  exact next q g' heap top same forward was after still spares
    ⟨state, error, free, ms', c', states, card, pool', fresh'⟩ frozen

end BtcLean.Impl.ISA.X86.Chain
