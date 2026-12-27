import BtcLean.Impl.ISA.RV64.Chain.Tip.TipCalls
import BtcLean.Impl.ISA.RV64.Chain.Tip.TraceAt

/-!
  # What `ConnectTip` needs from other functions

  The fields are claims about functions of the binary and about the parts of the node, so each of
  them needs a proof. A block of the entry `e` can come after the chain `xs` if `fits xs e` holds.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)}

/-- The places of the counters for the time that the steps of `ConnectTip` take, after the start of
the `ChainstateManager`. -/
abbrev timeSlots : List Word :=
  [1744#64, 1760#64, 1768#64, 1776#64, 1784#64]

/-- The function has found that the block of the entry `e` does not fit. The entry has the flag of
a failed block and is no candidate. The other flags and candidates are the same. -/
def TipFailed (K : ChainPlace) (V : ChainView) (e : Word) (V' : ChainView) : Prop :=
  V'.active = V.active ∧ V'.tips.list.map V'.key = (V.tips.list.map V.key).filter (· ≠ e) ∧
    (∀ x ∈ K.known, x ≠ e → V'.status x &&& 104#64 = V.status x &&& 104#64) ∧
      V'.status e &&& 32#64 ≠ 0#64

/-- The functions that `ConnectTip` calls, and what it needs to know about the parts of the node.
The parts without the list of connected blocks are `B xs` if this list has the records `xs`. -/
structure ApplyCalls (p : Permissions) (lib : Library) (H : Heap (Data p)) (C : TipRest H)
    (B : List TipBlock → TipRest H) (K : ChainPlace) (T : TipPlace)
    (fits : List Word → Word → Prop) (m0 : Memory) (c : Nat) : Prop
    extends TipCalls p lib H C K T m0 c where
  /-- The function adds a reference to the block of the caller. The node has some references to this
  block, and there is a bound for their number. -/
  joins : ∀ {f i V R r m}, TipReady p H C K m0 c f i V R [] r m → f.held = none →
    i.refs ≤ 2 ^ 30 → T.control ≠ 0#64 → r 10 = T.control + 48#64 → r 11 = 1#64 →
      TipDoes p lib H C K c { f with held := some ⟨T.most, T.block, T.control, 1⟩ } i V R []
        8744824#64 r m (Again [])
  /-- `ConnectBlock` checks the block in hand and applies it to the view. -/
  checks : ∀ {f h v d i V R r m ts}, TipReady p H C K m0 c f i V R (verdictParts T.verdict ts) r m →
    VerdictAt p H T.verdict 0#64 0#64 ts m → f.held = some h → f.coins = V.active →
      f.layer = some ⟨v, some V.active⟩ → V.active.getLast? = some d → h.entry ∈ K.known →
        K.tree.prev h.entry = d → r 10 = K.state → r 11 = h.block → r 12 = T.verdict →
          r 13 = h.entry → r 14 = v → r 15 = 0#64 →
            TipTurns p lib H C K c i V R (verdictParts T.verdict ts) 3048126#64 r m
              fun f' q E heap => ∃ us, E = verdictParts T.verdict us ∧
                (q 10 ≠ 0#64 ∧ fits V.active h.entry ∧
                    f' = { f with layer := some ⟨v, some (V.active ++ [h.entry])⟩ } ∧
                      VerdictAt p H T.verdict 0#64 0#64 us heap ∨
                  q 10 = 0#64 ∧ ¬fits V.active h.entry ∧
                    f' = { f with layer := some ⟨v, none⟩ } ∧
                      ∃ code, code ≠ 5#64 ∧ VerdictAt p H T.verdict 1#64 code us heap)
  /-- `BlockChecked` tells other parts of the program about the verdict. -/
  tells : ∀ {f h i V R r m ts mode code}, TipReady p H C K m0 c f i V R
      (verdictParts T.verdict ts) r m → VerdictAt p H T.verdict mode code ts m → f.held = some h →
    T.signals ≠ 0#64 → r 10 = T.signals → r 11 = h.block → r 12 = T.verdict →
      TipDoes p lib H C K c f i V R (verdictParts T.verdict ts) 3163268#64 r m fun _ E heap =>
        ∃ us, E = verdictParts T.verdict us ∧ VerdictAt p H T.verdict mode code us heap
  /-- `InvalidBlockFound` marks the entry of the block as a failed one. -/
  fails : ∀ {f h v i V R r m ts code}, TipReady p H C K m0 c f i V R (verdictParts T.verdict ts) r
      m → VerdictAt p H T.verdict 1#64 code ts m → code ≠ 5#64 → f.held = some h →
    f.layer = some ⟨v, none⟩ → h.entry ∈ K.known → r 10 = K.state → r 11 = h.entry →
      r 12 = T.verdict →
        Performs p lib H (C.at f) K c 1044480 V R (verdictParts T.verdict ts) 2970852#64 r m
          fun _ i' V' _ E heap => i' = i ∧ TipFailed K V h.entry V' ∧
            ∃ us, E = verdictParts T.verdict us ∧ VerdictAt p H T.verdict 1#64 code us heap
  /-- `CTxMemPool::removeForBlock` removes the transactions of the block, and those that do not fit
  them, from the pool of waiting transactions. -/
  clears : ∀ {f h i V R r m}, TipReady p H C K m0 c f i V R [] r m → f.held = some h →
    T.waiting ≠ 0#64 → r 10 = T.waiting → r 11 = h.block + 80#64 →
      r 12 = BitVec.signExtend 64 (BitVec.setWidth 32 (K.tree.height h.entry)) →
        TipDoes p lib H C K c f i V R [] 2818392#64 r m (Again [])
  /-- `DisconnectedBlockTransactions::removeForBlock` removes the transactions of the block from the
  pool for the transactions of disconnected blocks. -/
  forgets : ∀ {f h i V R r m}, TipReady p H C K m0 c f i V R [] r m → f.held = some h →
    i.pool = true → r 10 = T.pool → r 11 = h.block + 80#64 →
      TipDoes p lib H C K c f i V R [] 3598506#64 r m (Again [])
  /-- `ActiveChainstate` returns this `Chainstate`. -/
  actives : ∀ {f i V R r m}, TipReady p H C K m0 c f i V R [] r m → r 10 = K.chainman →
    TipDoes p lib H C K c f i V R [] 2910182#64 r m (Again [] fun q => q 10 = K.state)
  /-- The counters for times are parts of the node, and the program may change them. -/
  timers : ∀ {f i V R Q m o}, o ∈ timeSlots → FullNode p H (C.at f) K i V R Q m →
    Owned p.readable p.writable 8 (K.chainman + o, 8) ∧ ∃ s ∈ R, Part (K.chainman + o, 8) s
  /-- Another value of such a counter does not matter. -/
  ticks : ∀ {f i V R Q m heap o}, o ∈ timeSlots → FullNode p H (C.at f) K i V R Q m →
    Changes [(K.chainman + o, 8)] m heap → C.Holds f i V R heap
  /-- The number of connected blocks is positive if the view has a block more than the coins. -/
  counted : ∀ {f v e i V R Q m}, FullNode p H (C.at f) K i V R Q m →
    f.layer = some ⟨v, some (f.coins ++ [e])⟩ → Shown p.readable 8 (K.chainman + 1752#64, 8) ∧
      0 < (readLE m (K.chainman + 1752#64) 8).toInt
  /-- The node has a list of connected blocks. -/
  lends : ∀ {f i V R m}, C.Holds f i V R m → ∃ xs b cap Q, xs.length = i.news ∧
    R.Perm (traceParts T.trace b cap ++ Q) ∧ TraceAt p H T.trace b cap xs m ∧
      (∀ s ∈ traceParts T.trace b cap, ∀ q ∈ Q, Apart s q) ∧ (B xs).Holds f i V Q m
  /-- The program adds the block in hand to this list. The reference to the block now belongs to
  the list. -/
  takes : ∀ {f h xs b cap i V Q m}, (B xs).Holds f i V Q m → f.held = some h → h.refs = 1 →
    TraceAt p H T.trace b cap (xs ++ [h]) m →
      C.Holds { f with held := none } { i with news := i.news + 1 } V
        (traceParts T.trace b cap ++ Q) m

end BtcLean.Impl.ISA.RV64.Chain
