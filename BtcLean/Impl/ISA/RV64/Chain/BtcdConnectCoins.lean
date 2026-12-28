import BtcLean.Impl.ISA.BlockRules.SpendCount
import BtcLean.Impl.ISA.RV64.Chain.BestConnect
import BtcLean.Impl.ISA.RV64.Chain.BtcdConnectDone

/-!
  # Connecting a block in btcd's connectBestChain

  Checked claims:
  * `spendCount_small`: a block that passes the first checks spends few coins.
  * `leads_bestCoins`: the function changes the coins and appends the block to the best
    chain. If a coin is missing, then it returns an error that is no RuleError.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages BtcLean.Impl.ISA.BlockRules
open Wide Go

variable {G : Program} {S : Given} {V : IndexView} {C : CoinView} {u q : Nat → Word}
  {m m₀ : Memory} {i v t g f : Word} {s : BestStore} {l : List BlockHeader}
  {W : Word → Word} {c : CoinState} {B : BtcLean.Block} {rs old : List (Word × Nat)}
  {cost e depth : Nat}

/-- A block that passes the first checks spends fewer than 2^20 coins. -/
theorem spendCount_small {st : Consensus.ChainState}
    (passes : BlockPasses C.pow C.params st B) : spendCount B < 2 ^ 20 := by
  have some := spendCount_le B
  have size := passes.body.length.2.2
  unfold Consensus.witnessScaleFactor Consensus.maxBlockWeight at size
  omega

/-- The cost of the calls that connect a block of the size `b`. -/
def connectCost (G : Program) (V : IndexView) (C : CoinView) (n : Nat) (B : BtcLean.Block) :
    Nat :=
  3 * C.cost (n + 3 * B.size) + (G.fee + 80 * spendCount B) + (V.total 0 + 3 * G.fee)

/-- The result for a block on top of the best chain whose checks have passed. The new
count is at most `b`. -/
inductive BestConnected (G : Program) (V : IndexView) (C : CoinView) (S : Given) (m : Memory)
    (old : List (Word × Nat)) (u : Nat → Word) (i v : Word) (ks : List (Word × Nat))
    (l : List BlockHeader) (W : Word → Word) (c : CoinState) (B : BtcLean.Block)
    (b : Nat) (q : Nat → Word) (heap : Memory) : Prop
  /-- The block is the new tip. -/
  | connected (p : Word) (k : Nat) (hs cs : List (Word × Nat)) (n : Nat)
      (exist : C.exist (C.after c.chain) B) (yes : q 10 = 1#64) (nil : q 11 = 0#64)
      (le : n ≤ b)
      (after : BestAfter G V C S m heap old (u 10) i v ⟨p, k, ks, ∅, hs, cs⟩ (u 11) (B.header :: l)
        (withFlag W (u 11) 2#64) { c with
          chain := B :: c.chain
          ahead := none
          view := none
          inputs := none
          count := n })
  /-- The cache misses a coin. -/
  | missing (exist : ¬C.exist (C.after c.chain) B) (no : q 10 = 0#64) (some : q 11 ≠ 0#64)
      (other : q 11 ≠ ruleErrorTable)

set_option maxRecDepth 65536 in
/-- The function changes the coins and appends the block to the best chain. -/
theorem leads_bestCoins (rt : Runtime G) (lib : IndexLibrary G V)
    (coins : CoinLibrary G V C (u 10)) (db : Database G V S i g) (works : ¬V.fails)
    (type : Constant S btcdRV64FlushClosureTypeBase btcdRV64FlushClosureType)
    (type' : Constant S btcdRV64SpentOutputTypeBase btcdRV64SpentOutputType)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (locks : Linked G.p BtcdLockRV64.image m)
    (code : Linked G.p BtcdIndexRV64.image m) (coinCode : Linked G.p C.code m)
    (parts : Linked G.p ConnectPart.image m) (deep : G.deep + 512 ≤ depth)
    (deep' : C.deep ≤ depth) (mem : (u 11 + 112#64, 1) ∈ s.status)
    (tip : l = (C.after c.chain).headers) (chain : ChainAt G S (u 11) (B.header :: l))
    (settled : c.ahead = none) (block : c.blocks (u 12) B (c.chain.length + 1))
    (tall : c.chain.length + 1 < 2 ^ 31)
    (cache : Shown G.p.readable 8 (u 10 + 184#64, 8)) (cache' : Within S.I (u 10 + 184#64, 8))
    (passes : BlockPasses C.pow C.params (C.after c.chain) B)
    (known : readLE m (bestFlag u) 8 = f)
    (valid : f = 0#64 ∧ W (u 11) &&& 2#64 ≠ 0#64 ∨ f = 1#64)
    (run : BestRun G V C S ⟨u 2, rs, cost, m₀⟩ old u i v s t l W c depth e q m)
    (cheap : connectCost G V C c.count B ≤ e) :
    Leads G.p G.lib ⟨0x2e116a#64, q, m⟩ (Returned G ⟨btcdRV64BestConnectBase, u, m₀⟩ rs cost
      (BestConnected G V C S m₀ old u i v s.status l W c B (c.count + 3 * B.size))) := by
  obtain ⟨link', thread', site, off, frame, spill, away, away₁, away₂, away₃⟩ := run.rest
  have mono (n : Nat) (le : n ≤ c.count + 3 * B.size) := coins.mono le
  have small := spendCount_small passes
  unfold connectCost at cheap
  delta bestRanges at away
  delta bestFlag at known
  best_facts
  have one := mono (c.count + B.size) (by omega)
  go_run
  best_turn (run.scratch lib coins (fun _ _ => rfl) ?_ ?_).count lib coins coinCode deep' (B := B)
    (n := c.chain.length + 1) ?_ passes.body.length.1 ?_ ?_ with
      s₁ c₁ q₁ heap ⟨count, cs, k₁, le₁, rfl, rfl⟩
  replace known := (same.read (by region)).trans known
  clear same
  go_run
  best_turn (run.scratch lib coins (by region) ?_ ?_).slice rt lib coins type' (n := spendCount B)
    deep ?_ ?_ ?_ ?_ ?_ ?_ with s₂ c₂ q₂ heap ⟨rfl, rfl, own⟩
  replace known : readLE heap (u 2 + 18446744073709551456#64) 8 = f :=
    (same.read (by region)).trans (by simp only [readMemory])
  have counted : readLE heap (u 2 + 18446744073709551448#64) 8 =
      BitVec.ofNat 64 (spendCount B) :=
    (same.read (by region)).trans (by simp only [readMemory])
  clear same
  have two := mono (k₁ + B.size) (by omega)
  go_run
  best_turn (run.scratch lib coins (by region) ?_ ?_).store lib coins coinCode deep' (B := B)
    (d := q₂ 10) cache' ?_ ?_ settled ?_ tall passes ?_ ?_ ?_ ?_ own ?_ ?_ ?_ with
    s₃ c₃ q₃ heap ⟨exist, nil, cs, k₂, le₂, rfl, rfl⟩
  case refine_6 =>
    delta bestSpent
    simp only [readMemory]
  case refine_9 => exact .head _
  case refine_12 =>
    clear run
    intro q₃ heap exist some other state frozen
    rv_transport frozen
    obtain ⟨now, pool, -, -, top, thread, ⟨back, chain, node, block, previous, slow⟩, -⟩ := state
    delta bestRanges at now pool
    go_run
    rw [ite_eq_right some]
    go_run
    go_return
    exact .missing exist rfl some other
  case refine_13 =>
    delta bestFlag at same
    replace known : readLE heap (u 2 + 18446744073709551456#64) 8 = f :=
      (same.read (by region)).trans (by simp only [readMemory])
    clear same
    have three := mono (k₂ + B.size) (by omega)
    go_run
    best_turn (run.scratch lib coins (fun _ _ => rfl) ?_ ?_).connect coins coinCode deep' (B := B)
      ?_ ?_ tip chain rfl ?_ ?_ passes exist ?_ ?_ with
        s₄ c₄ q₄ heap ⟨nil, p, k, hs, cs, n, le₄, rfl, rfl⟩
    · exact .inr ⟨trivial, trivial⟩
    replace known := (same.read (by region)).trans known
    clear same
    go_run
    refine (leads_bestDone (s := ⟨p, k, s.status, ∅, hs, cs⟩) rt lib coins db works type jumps locks
      code parts deep mem rfl chain known valid run ?_).mono ?_
    · dsimp only
      omega
    exact fun x back => back.imp fun q heap ⟨yes, nil, hs, after⟩ =>
        .connected p k hs cs n exist yes nil (by omega) { after with
          coins := coins.forget after.coins rfl rfl (fun _ _ _ h => h) (fun _ _ h => .inl h)
            (.inl ⟨rfl, rfl⟩) rfl rfl }
  all_goals simp only [readMemory]

end BtcLean.Impl.ISA.RV64.Chain
