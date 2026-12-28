import BtcLean.Impl.ISA.RV64.Chain.Tip.ApplyCalls
import BtcLean.Impl.ISA.X86.Chain.Tip.TipCalls

/-!
  # What `ConnectTip` needs from other functions on x86-64

  The fields are claims about functions of the binary and about the parts of the node, so each of
  them needs a proof. A block of the entry `e` can come after the chain `xs` if `fits xs e` holds.
  The x86-64 build adds a reference to a block with an instruction of its own, so that step is a
  claim about the memory of the node.

  Checked claims:
  * `ApplyCalls` states the assumptions. It has no proof of its own.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain hiding callStack CallReady TipReady TipTurns TipDoes TipCalls
  ApplyCalls
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The functions that `ConnectTip` calls, and what it needs to know about the parts of the node.
The parts without the list of connected blocks are `B xs` if this list has the records `xs`. -/
structure ApplyCalls (p : Permissions) (lib : Library) (H : Heap (UserData p)) (C : TipRest H)
    (B : List TipBlock → TipRest H) (K : ChainPlace) (T : TipPlace)
    (fits : List Word → Word → Prop) (fs : Word) (m0 : Memory) (c : Nat) : Prop
    extends TipCalls p lib H C K T fs m0 c where
  /-- The program can add a reference to the block of the caller. The node has some references to
  this block, and there is a bound for their number. -/
  joins : ∀ {f i V R Q m}, FullNode (user p) H (C.at f) K i V R Q m → f.held = none →
    i.refs ≤ 2 ^ 30 → T.control ≠ 0#64 →
      Owned (reads p) (writes p) 8 (T.control + 8#64, 8) ∧
        (∃ s ∈ R, Part (T.control + 8#64, 8) s) ∧
          ∀ {heap}, Changes [(T.control + 8#64, 4)] m heap →
            readLE heap (T.control + 8#64) 4 =
              ((readLE m (T.control + 8#64) 4).setWidth 32 + 1#32).setWidth 64 →
                (C.at { f with held := some ⟨T.most, T.block, T.control, 1⟩ }).Holds i V R heap
  /-- `ConnectBlock` checks the block in hand and applies it to the view. -/
  checks : ∀ {f h v d i V R r g m ts}, TipReady p H C K m0 c f i V R
      (verdictParts T.verdict ts) r m → VerdictAt (user p) H T.verdict 0#64 0#64 ts m →
    f.held = some h → f.coins = V.active → f.layer = some ⟨v, some V.active⟩ →
      V.active.getLast? = some d → h.entry ∈ K.known → K.tree.prev h.entry = d → r 7 = K.state →
        r 6 = h.block → r 2 = T.verdict → r 1 = h.entry → r 8 = v → r 9 = 0#64 →
          TipTurns p lib H C K c i V R (verdictParts T.verdict ts) 4290624#64 r g m fs
            fun f' q E heap => ∃ us, E = verdictParts T.verdict us ∧
              ((q 0).setWidth 8 ≠ 0#8 ∧ fits V.active h.entry ∧
                  f' = { f with layer := some ⟨v, some (V.active ++ [h.entry])⟩ } ∧
                    VerdictAt (user p) H T.verdict 0#64 0#64 us heap ∨
                (q 0).setWidth 8 = 0#8 ∧ ¬fits V.active h.entry ∧
                  f' = { f with layer := some ⟨v, none⟩ } ∧
                    ∃ code, code ≠ 5#64 ∧ VerdictAt (user p) H T.verdict 1#64 code us heap)
  /-- `BlockChecked` tells other parts of the program about the verdict. -/
  tells : ∀ {f h i V R r g m ts mode code}, TipReady p H C K m0 c f i V R
      (verdictParts T.verdict ts) r m → VerdictAt (user p) H T.verdict mode code ts m →
    f.held = some h → T.signals ≠ 0#64 → r 7 = T.signals → r 6 = h.block → r 2 = T.verdict →
      TipDoes p lib H C K c f i V R (verdictParts T.verdict ts) 4406064#64 r g m fs
        fun _ E heap => ∃ us, E = verdictParts T.verdict us ∧
          VerdictAt (user p) H T.verdict mode code us heap
  /-- `InvalidBlockFound` marks the entry of the block as a failed one. -/
  fails : ∀ {f h v i V R r g m ts code}, TipReady p H C K m0 c f i V R
      (verdictParts T.verdict ts) r m → VerdictAt (user p) H T.verdict 1#64 code ts m →
    code ≠ 5#64 → f.held = some h → f.layer = some ⟨v, none⟩ → h.entry ∈ K.known →
      r 7 = K.state → r 6 = h.entry → r 2 = T.verdict →
        Performs p lib H (C.at f) K c 1044480 V R (verdictParts T.verdict ts) 4166032#64 r g m
          fs fun _ i' V' _ E heap => i' = i ∧ TipFailed K V h.entry V' ∧
            ∃ us, E = verdictParts T.verdict us ∧ VerdictAt (user p) H T.verdict 1#64 code us heap
  /-- `CTxMemPool::removeForBlock` removes the transactions of the block, and those that do not fit
  them, from the pool of waiting transactions. -/
  clears : ∀ {f h i V R r g m}, TipReady p H C K m0 c f i V R [] r m → f.held = some h →
    T.waiting ≠ 0#64 → r 7 = T.waiting → r 6 = h.block + 80#64 →
      (r 2).setWidth 32 = (K.tree.height h.entry).setWidth 32 →
        TipDoes p lib H C K c f i V R [] 4013008#64 r g m fs (Again [])
  /-- `DisconnectedBlockTransactions::removeForBlock` removes the transactions of the block from the
  pool for the transactions of disconnected blocks. -/
  forgets : ∀ {f h i V R r g m}, TipReady p H C K m0 c f i V R [] r m → f.held = some h →
    i.pool = true → r 7 = T.pool → r 6 = h.block + 80#64 →
      TipDoes p lib H C K c f i V R [] 4980080#64 r g m fs (Again [])
  /-- `ActiveChainstate` returns this `Chainstate`. -/
  actives : ∀ {f i V R r g m}, TipReady p H C K m0 c f i V R [] r m → r 7 = K.chainman →
    TipDoes p lib H C K c f i V R [] 4135456#64 r g m fs (Again [] fun q => q 0 = K.state)
  /-- The counters for times are parts of the node, and the program may change them. -/
  timers : ∀ {f i V R Q m o}, o ∈ timeSlots → FullNode (user p) H (C.at f) K i V R Q m →
    Owned (reads p) (writes p) 8 (K.chainman + o, 8) ∧ ∃ s ∈ R, Part (K.chainman + o, 8) s
  /-- Another value of such a counter does not matter. -/
  ticks : ∀ {f i V R Q m heap o}, o ∈ timeSlots → FullNode (user p) H (C.at f) K i V R Q m →
    Changes [(K.chainman + o, 8)] m heap → (C.at f).Holds i V R heap
  /-- The number of connected blocks is positive if the view has a block more than the coins. -/
  counted : ∀ {f v e i V R Q m}, FullNode (user p) H (C.at f) K i V R Q m →
    f.layer = some ⟨v, some (f.coins ++ [e])⟩ →
      Shown (reads p) 8 (K.chainman + 1752#64, 8) ∧
        0 < (readLE m (K.chainman + 1752#64) 8).toInt
  /-- The node has a list of connected blocks. -/
  lends : ∀ {f i V R m}, (C.at f).Holds i V R m → ∃ xs b cap Q, xs.length = i.news ∧
    R.Perm (traceParts T.trace b cap ++ Q) ∧ TraceAt (user p) H T.trace b cap xs m ∧
      (∀ s ∈ traceParts T.trace b cap, ∀ q ∈ Q, Apart s q) ∧ ((B xs).at f).Holds i V Q m
  /-- The program adds the block in hand to this list. The reference to the block now belongs to
  the list. -/
  takes : ∀ {f h xs b cap i V Q m}, ((B xs).at f).Holds i V Q m → f.held = some h → h.refs = 1 →
    TraceAt (user p) H T.trace b cap (xs ++ [h]) m →
      (C.at { f with held := none }).Holds { i with news := i.news + 1 } V
        (traceParts T.trace b cap ++ Q) m

end BtcLean.Impl.ISA.X86.Chain
