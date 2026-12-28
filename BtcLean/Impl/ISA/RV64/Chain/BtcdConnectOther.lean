import BtcLean.Impl.ISA.RV64.Chain.BestChosen
import BtcLean.Impl.ISA.RV64.Chain.BtcdConnectCompare
import BtcLean.Impl.ISA.RV64.Chain.WholeCost

/-!
  # A block behind another block than the tip in btcd's connectBestChain

  Checked claims:
  * `leads_bestOther`: the function compares the work of the two chains. It changes the best chain
    if the other one has more work and is not known to be invalid. This is for a chain that
    checkConnectBlock accepts if it has more work.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus.Pow
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given}
  {rs old : List (Word × Nat)} {u q : Nat → Word} {i v t g g' k g₁ o₁ f₁ : Word} {s : BestStore}
  {bs : List BtcLean.Block} {B : BtcLean.Block} {W : Word → Word}
  {c : CoinState} {depth e cost : Nat} {m m₀ : Memory}

/-- The new block is not on top of the best chain. The premise `connects` says that
checkConnectBlock accepts its chain if this chain has more work. -/
theorem leads_bestOther (rt : Runtime G) (big : BigLibrary G) (blocks : BlockLibrary G)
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
    (choice : ChainChoice G C S s.status c.stored k W (u 11) t c.chain)
    (known : KnownAt G C S s.status c.stored k (u 11) (B :: bs)) (settled : c.ahead = none)
    (complete : ∀ l B, C.accepts (C.after l) B → C.exist (C.after l) B)
    (limit : C.pow.powLimit < 2 ^ 256) (few : (B :: bs).length < 2 ^ 27)
    (few' : c.chain.length < 2 ^ 27)
    (other : (C.after c.chain).headers.head?.map BlockHeader.hash ≠ some B.header.prevBlockHash)
    (previous : Text G S (S.data (u 12) + 4#64) B.header.prevBlockHash.bytes)
    (store : StoreSite G S (u 10) g) (cache : Shown G.p.readable 8 (u 10 + 184#64, 8))
    (cache' : Within S.I (u 10 + 184#64, 8))
    (connects : chainWork (C.after c.chain).headers < chainWork (C.after (B :: bs)).headers →
      Accepted C (B :: bs))
    (run : BestRun G V C S ⟨u 2, rs, cost, m₀⟩ old u i v s t (C.after c.chain).headers W c depth e
      q m)
    (cheap : chosenCost G V C c.count s.dirty.card (B :: bs) c.chain ≤ e) :
    Leads G.p G.lib ⟨0x2e13b0#64, q, m⟩ (Returned G ⟨btcdRV64BestConnectBase, u, m₀⟩ rs cost
      fun q heap => ∃ s' t' W' c', BestChosen G V C S m₀ old u i v k s c W (B :: bs)
        (chosenCount C c.count (B :: bs) c.chain) q heap s' t' W' c') := by
  have bound := chosenCount_switch C c.count (B :: bs) c.chain
  have room : c.count ≤ chosenCount C c.count (B :: bs) c.chain := by
    unfold chosenCount
    omega
  unfold chosenCost at cheap
  generalize eq : B :: bs = xs at *
  generalize chosenCount C c.count xs c.chain = T at *
  have size := after_length C xs
  have size' := after_length C c.chain
  have headers : (C.after xs).headers = B.header :: (C.after bs).headers := by rw [← eq]; rfl
  have chain := known.chain
  rw [headers] at chain
  refine ((leads_bestCompare rt big blocks lib coins jumps views parts types' logs logger (by omega)
    chain ?_ previous run (by omega)).frozen G.keep).bind ?_
  · have base := known.base
    have same : (C.after bs).headers.length = xs.length := by
      rw [after_length, ← eq, List.length_cons]
    rw [size', Nat.add_sub_cancel, same, base, choice.tip.base]
  clear run
  rintro ⟨at₁, q₁, heap₁⟩ ⟨⟨less, back⟩ | ⟨more, here, run⟩, frozen⟩
  · refine .done (back.imp fun q heap ⟨r₁₀, r₁₁, after⟩ => ⟨s, t, W, c, after, ?_, rfl, rfl,
      fun _ _ _ => id, settled, room, r₁₁, .inl rfl, .refl, id⟩)
    exact choice.stay known (headers ▸ less)
  · dsimp only at here run frozen
    rv_transport frozen
    subst here
    rw [← headers] at more
    obtain ⟨j, pos, fork⟩ := known.fork choice.tip
    have low := choice.below known fork pos more
    have mono := bestSwitchCost_mono (C := C) (T := T) (N := s.dirty.card + (xs.length + 1))
      (d := s.dirty.card) lib (show c.chain.length + 1 - j ≤ c.chain.length + 1 by omega)
      (show xs.length + 1 - j ≤ xs.length + 1 by omega)
    refine (leads_bestSwitch (T := T) (N := s.dirty.card + (xs.length + 1))
      (xs := c.chain.take (c.chain.length + 1 - j)) (ys := (xs.take (xs.length + 1 - j)).reverse)
      (F := c.chain.drop (c.chain.length + 1 - j))
      (P := (c.chain.drop (c.chain.length + 1 - j)).headD C.params.genesis) rt blocks lib coins
      undo db works types types' logs list elem closure output logger code jumps locks index views
      parts starts checks coinCode deep deep' known.chain fork pos (by omega) (by omega)
      (fun i lt => known.status i (by omega)) (fun clean => ?_) rfl settled store cache cache'
      (by omega) (bound _ _)
      (by rw [List.length_drop, List.length_reverse, List.length_take]; omega)
      (fun i B' at_ => (fun yes => ⟨yes, complete _ _ yes⟩) (?_ : C.accepts _ B')) run
      (by rw [size, size']; omega)).mono fun x back => back.imp
        fun q heap result => ?_
    · rw [size] at clean
      rw [size, size']
      exact choice.plan known fork pos complete low (choice.above known limit fork pos more
        (fun B' l same => by
          obtain ⟨rfl, -⟩ := List.cons_eq_cons.mp (eq.trans same)
          exact other) clean) rfl settled few few'
    · have whole := known.below choice.tip fork pos
      rw [← whole]
      exact (connects more).upward (by omega) at_
    · rw [size] at result
      exact result.chosen choice known settled fork pos low more.le room

end BtcLean.Impl.ISA.RV64.Chain
