import BtcLean.Impl.ISA.X86.Chain.BtcdBlockContextStates
import BtcLean.Impl.ISA.X86.Chain.BtcdDeploymentStates

/-!
  # btcd's checkBlockContext on x86-64 with its votes about soft forks

  The function asks `deploymentState` about two soft forks. Here the code of that function is
  loaded, too. It reads the answers from maps or asks `thresholdState`, and it remembers
  them. The code of `thresholdState` is loaded as well. What `thresholdStateTransition`
  returns is a premise.

  Checked claims:
  * `leads_contextVotes`: checkBlockContext returns an answer that `BlockContextOutcome` allows,
    if the votes give the activation heights of the two soft forks. The maps are still right.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go
  (Able Caches Fresh Given IndexView NetworkAt NewCaches StateView VersionsAt WindowAt boxCells
    flagWord)
open BtcLean.Impl.ISA.RV64.Chain (ContextVerdict MapsAt VotePlace VoteSite)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus BtcLean.Consensus.Pow
open Wide Go BlockRules

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {bs : List Word}
  {hs ds : List (Word × Nat)} {csv segwit n : Nat} {b : BtcLean.Block} {V : IndexView}
  {W : StateView} {N : VotePlace} {w₁ w₂ t o a : Word} {j : Word} {k : List (BitVec 8) → Word}
  {P : HeaderChainParams} {fast : Bool} {h' : BlockHeader} {l : List BlockHeader}
  {good : Nat → Hash256 → Bool} {last : Option Nat → Prop} {f : Flags} {fs : Word}

/-- checkBlockContext and the functions below it, together with the answers about soft forks.
The premises `delay` and `witness` say that the votes give the heights `csv` and `segwit`. The
premise `step` is about `thresholdStateTransition`. -/
theorem leads_contextVotes (libs : BlockContextLibs G S) (code : BlockContextCode G m)
    (libs' : PeriodLibs G S V W t o j)
    (step : ∀ id < 6, ∀ l, ThresholdStep G V N.T k n (N.F id) N.i N.period N.threshold l)
    (mono : Monotone W.total) (code' : VoteInput G S)
    (site : VoteSite G.base S V N.T (r 0) N.i k n)
    (window : WindowAt G.base S (r 0) N.period N.threshold)
    (forks : DeploymentsAt G S (r 0) a N.F N.p) (two : 2 ≤ N.period)
    (few : N.size / N.period < 2 ^ 24) (small : N.Small) (known : N.Known (h' :: l))
    (delay : N.Active 2#64 (h' :: l) ↔ csv ≤ l.length + 1)
    (witness : N.Active 3#64 (h' :: l) ↔ segwit ≤ l.length + 1) {ms : Nat → List (Word × Nat)}
    (maps : MapsAt G.base W N ms m ds)
    (ready : Ready G S r m ([(r 4 + 8#64, 32), (r 0 + 240#64, 16)] ++ boxCells bs)
      (hs ++ ds) (max (deploymentView G W N).deep (G.deep + 832) + 216)
      (contextStatesCost G (deploymentView G W N) b.txs.val))
    (args : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 32)) (box : BlockBoxAt G S (r 3) b)
    (at_bs : ∀ i < b.txs.val.length,
      bs[i]? = some (S.data (S.data (r 3 + 72#64) + BitVec.ofNat 64 (8 * i))))
    (size : b.size < 2 ^ 31) (caches : List.Forall₂ (Caches G.base m hs) bs b.txs.val)
    (able : ∀ s ∈ ds, Able G.base S s) (far : ∀ s ∈ ds, Away s hs)
    (slot : ∀ s ∈ ds, Apart s (r 4, 8)) {tx : Tx} {rest : List Tx}
    (txs : b.txs.val = tx :: rest) (base : tx.Coinbase) (null : ¬S.I 0#64)
    (chain : CtxAt G S nodeTable (r 1) (h' :: l)) (flags : r 7 &&& 1#64 = flagWord fast)
    (net : NetworkAt G.base S (r 0) P.pow) (unsigned : Unsigned G S (r 0))
    (versions : VersionsAt S (readLE S.start (r 0 + 48#64) 8) P.version)
    (checks : Checkpoints G S (r 0) w₁ w₂ good last) (word : readLE m (r 0 + 240#64) 8 = w₁)
    (word' : readLE m (r 0 + 248#64) 8 = w₂) (some : 0 < P.pow.powLimit)
    (bounds : P.pow.RetargetArithmeticBounded)
    (valid : ∀ x ∈ h' :: l, (P.pow.deriveTarget x.bits).isSome)
    (fixed : P.pow.noRetargeting = true → ∀ x ∈ h' :: l, x.bits = P.pow.powLimitCompact) :
    Leads G.p G.lib ⟨btcdAMD64BlockContextBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64BlockContextBase, r, f, m, fs⟩
        ([(r 4 + 8#64, 32), (r 0 + 240#64, 16)] ++ boxCells bs ++ ds)
          (contextStatesCost G (deploymentView G W N) b.txs.val)
          fun q heap => BlockContextOutcome
            (ContextVerdict P fast false (.onTop (h' :: l) b.header)
              (good (l.length + 1) b.header.hash) last)
            (ContextRules fast b (l.length + 1)
              (if csv ≤ l.length + 1 then medianTimePast (h' :: l) else b.header.time.toNat)
              P.version.bip34Height segwit)
            (∃ new, NewCaches G.base m hs bs b.txs.val new heap) (q 0) ∧
              ∃ ds' ms', MapsAt G.base W N ms' heap ds' ∧
                ∀ s ∈ ds', Fresh G.base m heap ds s) := by
  have states := deploymentStates libs' step mono code' site window forks two few small
  exact (leads_contextStates libs code libs'.logger (states.on chain.1 known (by decide) delay)
    (states.on chain.1 known (by decide) witness) ready args box at_bs size caches ⟨ms, maps⟩ able
    far slot txs base null chain flags net unsigned versions checks word word' some bounds
      valid fixed).mono
      fun s back => { back with
        out := by
          obtain ⟨verdict, ds', ⟨ms', maps'⟩, fresh⟩ := back.out
          exact ⟨verdict, ds', ms', maps', fresh⟩ }

end BtcLean.Impl.ISA.X86.Chain
