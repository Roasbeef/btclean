import BtcLean.Impl.ISA.RV64.Chain.BtcdConnectExtend
import BtcLean.Impl.ISA.RV64.Chain.BtcdConnectOther
import BtcLean.Impl.ISA.RV64.Chain.BtcdConnectStart

/-!
  # btcd's connectBestChain

  Before the call, the best chain is the first choice among all chains in the block index
  except the chain of the new block. Behind the call, the new block is not an exception.

  Checked claims:
  * `leads_connectBest`: the function returns, and it keeps the rule `ChainChoice`. If the chain of
    the new block has more work than the best one, then checkConnectBlock must accept all of its
    blocks. If it refuses one, then the function calls resetBestHeaderIfInvalid, which is not
    proved. `leads_bestCheck` goes up to this call for a block on top of the best chain.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus.Pow
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given}
  {u : Nat → Word} {i v t g g' k g₁ o₁ f₁ : Word} {s : BestStore}
  {bs : List BtcLean.Block} {B : BtcLean.Block} {W : Word → Word}
  {c : CoinState} {depth cost : Nat} {m : Memory}

/-- The function connectBestChain, from its call to its return. The premise `connects` says that
the chain of the new block connects if it has more work than the best one. -/
theorem leads_connectBest (rt : Runtime G) (big : BigLibrary G) (blocks : BlockLibrary G)
    (lib : IndexLibrary G V) (coins : CoinLibrary G V C (u 10)) (undo : UndoLibrary G V C (u 10) g)
    (db : Database G V S i g') (works : ¬V.fails) (types : SwitchTypes S) (types' : BtcdTypes S)
    (logs : LogTypes S) (list : Constant S btcdRV64ListTypeBase btcdRV64ListType)
    (elem : Constant S btcdRV64ElementTypeBase btcdRV64ElementType)
    (closure : Constant S btcdRV64FlushClosureTypeBase btcdRV64FlushClosureType)
    (output : Constant S btcdRV64SpentOutputTypeBase btcdRV64SpentOutputType)
    (logger : InfoLogger G S 0xa87720#64 g₁ o₁ f₁)
    (code : Linked G.p BtcdBestRV64.image m) (jumps : Linked G.p BtcdJumpsRV64.image m)
    (locks : Linked G.p BtcdLockRV64.image m) (index : Linked G.p BtcdIndexRV64.image m)
    (views : Linked G.p BtcdViewRV64.image m) (parts : Linked G.p ConnectPart.image m)
    (starts : Linked G.p SwitchPart.image m) (checks : Linked G.p VerifyPart.image m)
    (coinCode : Linked G.p C.code m) (deep : G.deep + 1176 ≤ depth) (deep' : C.deep + 664 ≤ depth)
    (ready : Ready G S u m (bestRanges u i v) s.ranges (depth + 288) cost)
    (able : ∀ r ∈ s.ranges, Able G S r)
    (spill : Owned G.p.readable G.p.writable 8 (u 2 + 8#64, 24)) (site : BestSite G S (u 10) i v)
    (off : Off G (v, 32)) (store : StoreSite G S (u 10) g)
    (cache : Shown G.p.readable 8 (u 10 + 184#64, 8)) (cache' : Within S.I (u 10 + 184#64, 8))
    (heap : BestIndex G V S m i v s t (C.after c.chain).headers W)
    (held : C.holds S m (u 10) s.coins c)
    (choice : ChainChoice G C S s.status c.stored k W (u 11) t c.chain)
    (known : KnownAt G C S s.status c.stored k (u 11) (B :: bs)) (settled : c.ahead = none)
    (block : c.blocks (u 12) B (bs.length + 1))
    (complete : ∀ l B, C.accepts (C.after l) B → C.exist (C.after l) B)
    (limit : C.pow.powLimit < 2 ^ 256) (few : bs.length + 1 < 2 ^ 27)
    (few' : c.chain.length < 2 ^ 27) (shown : Shown G.p.readable 8 (u 12, 8))
    (own : Within S.I (u 12, 8)) (shown' : Shown G.p.readable 1 (S.data (u 12), 1))
    (previous : Text G S (S.data (u 12) + 4#64) B.header.prevBlockHash.bytes)
    (slow : u 13 &&& 1#64 = 0#64)
    (connects : chainWork (C.after c.chain).headers < chainWork (C.after (B :: bs)).headers →
      Accepted C (B :: bs))
    (cheap : chosenCost G V C c.count s.dirty.card (B :: bs) c.chain ≤ cost) :
    Leads G.p G.lib ⟨btcdRV64BestConnectBase, u, m⟩ (Returned G ⟨btcdRV64BestConnectBase, u, m⟩
      (bestRanges u i v ++ s.ranges) cost fun q heap => ∃ s' t' W' c',
        BestChosen G V C S m s.ranges u i v k s c W (B :: bs)
          (chosenCount C c.count (B :: bs) c.chain) q heap s' t' W' c') := by
  obtain ⟨y, l, eq, -⟩ := after_cons C c.chain
  refine ((leads_bestStart blocks lib coins jumps views parts (by omega) ready able spill site off
    (eq ▸ heap) held shown own shown' previous slow).frozen G.keep).bind ?_
  rintro ⟨at₁, q₁, heap₁⟩ ⟨⟨run, here⟩, frozen⟩
  dsimp only at here run frozen
  rv_transport frozen
  subst here
  rw [← eq] at run
  have link := (known.block 0 B rfl).link
  rw [show (B :: bs).drop (0 + 1) = bs from rfl] at link
  by_cases top : B.header.prevBlockHash = y.hash
  · rw [ite_eq_left top]
    obtain rfl : bs = c.chain := (known.drop (k := 1) (by simp)).same choice.tip (by
      rw [show (B :: bs).drop 1 = bs from rfl, link, eq, top]
      rfl)
    have first := known.block 0 B rfl
    refine (leads_bestExtend rt lib coins db works closure output types.view jumps locks index
      coinCode parts (by omega) (by omega) (known.status 0 (Nat.zero_le _)) rfl known.chain
      (by rw [eq]; rfl) top settled block (by omega) previous cache cache' first.passes
      first.start (connects (known.work_lt limit (k := 1) (by decide) (by simp)) 0 B rfl) run
      ?_).mono fun x back => back.imp fun q heap result => ?_
    · unfold chosenCost at cheap
      rw [List.headD_cons] at cheap
      omega
    · refine result.chosen choice known complete ?_
      unfold chosenCount
      simp only [switchCount, List.map_cons, List.sum_cons]
      omega
  · rw [ite_eq_right top]
    exact leads_bestOther rt big blocks lib coins undo db works types types' logs list elem closure
      output logger code jumps locks index views parts starts checks coinCode deep deep' choice
      known settled complete limit few few' (by
        rw [eq]
        exact fun same => top (Option.some.inj same).symm) previous store cache cache'
          connects run cheap

end BtcLean.Impl.ISA.RV64.Chain
