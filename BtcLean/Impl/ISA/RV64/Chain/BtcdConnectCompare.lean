import BtcLean.Impl.ISA.RV64.Chain.BtcdConnectSide

/-!
  # The comparison of two chains in btcd's connectBestChain

  Checked claims:
  * `leads_bestCompare`: if the chain of the block does not have more work, then the
    function returns and the best chain stays. Otherwise the function goes on.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus.Pow
open Wide Go

variable {G : Program} {S : Given} {V : IndexView} {C : CoinView} {u q : Nat → Word}
  {m m₀ : Memory} {i v t g o f : Word} {s : BestStore} {l a : List BlockHeader}
  {W : Word → Word} {c : CoinState} {h : BlockHeader} {rs old : List (Word × Nat)}
  {cost e depth : Nat}

set_option maxRecDepth 65536 in
/-- The block is not on top of the best chain, and it is not below a checkpoint. -/
theorem leads_bestCompare (rt : Runtime G) (big : BigLibrary G) (blocks : BlockLibrary G)
    (lib : IndexLibrary G V) (coins : CoinLibrary G V C (u 10))
    (jumps : Linked G.p BtcdJumpsRV64.image m) (views : Linked G.p BtcdViewRV64.image m)
    (parts : Linked G.p ConnectPart.image m) (types : BtcdTypes S) (logs : LogTypes S)
    (logger : InfoLogger G S 0xa77560#64 g o f) (deep : G.deep + 512 ≤ depth)
    (chain : ChainAt G S (u 11) (h :: a))
    (root : back S (u 11) a.length = back S t (l.length - 1))
    (previous : Text G S (S.data (u 12) + 4#64) h.prevBlockHash.bytes)
    (run : BestRun G V C S ⟨u 2, rs, cost, m₀⟩ old u i v s t l W c depth e q m)
    (cheap : 5 * G.fee ≤ e) :
    Leads G.p G.lib ⟨0x2dec5c#64, q, m⟩ fun x =>
      chainWork (h :: a) ≤ chainWork l ∧ Returned G ⟨btcdRV64BestConnectBase, u, m₀⟩ rs cost
        (fun q heap => q 10 = 0#64 ∧ q 11 = 0#64 ∧
          BestAfter G V C S m₀ heap old (u 10) i v s t l W c) x ∨
      chainWork l < chainWork (h :: a) ∧ x.pc = 0x2dee82#64 ∧
        BestRun G V C S ⟨u 2, rs, cost, m₀⟩ old u i v s t l W c depth e x.regs x.mem := by
  obtain ⟨link, thread', site, off, frame, spill, away, away₁, away₂, away₃⟩ := run.rest
  obtain ⟨siteShown, siteOwn, siteIndex, siteView, object, object'⟩ := site
  delta bestRanges at away
  have tip := run.index.view.chain
  obtain ⟨y, l', eq⟩ := List.exists_cons_of_ne_nil run.index.some
  rw [eq] at tip
  obtain ⟨node₁, _, _, d₁, len₁, cap₁, sum₁⟩ := id chain
  obtain ⟨node₂, _, _, d₂, len₂, cap₂, sum₂⟩ := tip
  rw [← eq] at sum₂
  have shown₁ := node₁.shown
  have own₁ := node₁.own
  have shown₂ := node₂.shown
  have own₂ := node₂.own
  best_facts
  go_run
  best_call (run.scratch lib coins (fun _ _ => rfl) ?_ ?_).tip lib coins views deep ?_ ?_ with
    q₁ heap place
  go_run
  best_call (run.scratch lib coins (fun _ _ => rfl) ?_ ?_).compare lib coins big deep sum₁ sum₂ ?_
    with q₂ heap order
  go_run
  by_cases more : chainWork l < chainWork (h :: a)
  · rw [ite_eq_left ((orderWord_pos _ _).mpr (by exact_mod_cast more))]
    exact .done (.inr ⟨more, rfl, run⟩)
  · rw [ite_eq_right ((orderWord_pos _ _).not.mpr (by exact_mod_cast more))]
    exact (leads_bestSide rt blocks lib coins jumps views parts types logs logger deep chain root
      previous run cheap).mono fun x back => .inl ⟨Nat.le_of_not_lt more, back⟩

end BtcLean.Impl.ISA.RV64.Chain
