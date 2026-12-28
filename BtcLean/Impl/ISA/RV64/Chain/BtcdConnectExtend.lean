import BtcLean.Impl.ISA.RV64.Chain.BestExtended
import BtcLean.Impl.ISA.RV64.Chain.BtcdConnectCheck
import BtcLean.Impl.ISA.RV64.Chain.BtcdConnectKnown
import BtcLean.Impl.ISA.RV64.Chain.BtcdConnectView

/-!
  # A block on top of the best chain in btcd's connectBestChain

  Checked claims:
  * `leads_bestExtend`: the function checks the block unless it is known to be valid, and
    connects it. This is for a block that checkConnectBlock accepts. For a refused block see
    `leads_bestCheck`.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages BtcLean.Impl.ISA.BlockRules
open Wide Go

variable {G : Program} {S : Given} {V : IndexView} {C : CoinView} {u q : Nat → Word}
  {m m₀ : Memory} {i v t g : Word} {s : BestStore} {l : List BlockHeader}
  {W : Word → Word} {c : CoinState} {B : BtcLean.Block} {rs old : List (Word × Nat)}
  {cost e depth : Nat} {y : BlockHeader}

/-- The cost for a block on top of the best chain. The index has `d` changed nodes. -/
def extendCost (G : Program) (V : IndexView) (C : CoinView) (n d : Nat) (B : BtcLean.Block) :
    Nat :=
  4 * C.cost (n + 4 * B.size) + 80 * spendCount B + V.total d + V.total 0 + 9 * G.fee

set_option maxRecDepth 65536 in
/-- The function connects a block on top of the best chain. The premise `yes` says that
checkConnectBlock accepts the block. -/
theorem leads_bestExtend (rt : Runtime G) (lib : IndexLibrary G V)
    (coins : CoinLibrary G V C (u 10)) (db : Database G V S i g) (works : ¬V.fails)
    (type : Constant S btcdRV64FlushClosureTypeBase btcdRV64FlushClosureType)
    (type' : Constant S btcdRV64SpentOutputTypeBase btcdRV64SpentOutputType)
    (type'' : Constant S btcdRV64ViewpointTypeBase btcdRV64ViewpointType)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (locks : Linked G.p BtcdLockRV64.image m)
    (code : Linked G.p BtcdIndexRV64.image m) (coinCode : Linked G.p C.code m)
    (parts : Linked G.p ConnectPart.image m) (deep : G.deep + 512 ≤ depth)
    (deep' : C.deep ≤ depth) (mem : (u 11 + 112#64, 1) ∈ s.status)
    (tip : l = (C.after c.chain).headers) (chain : ChainAt G S (u 11) (B.header :: l))
    (head : (C.after c.chain).headers.head? = some y) (same : B.header.prevBlockHash = y.hash)
    (settled : c.ahead = none) (block : c.blocks (u 12) B (c.chain.length + 1))
    (tall : c.chain.length + 1 < 2 ^ 31)
    (previous : Text G S (S.data (u 12) + 4#64) B.header.prevBlockHash.bytes)
    (cache : Shown G.p.readable 8 (u 10 + 184#64, 8)) (cache' : Within S.I (u 10 + 184#64, 8))
    (passes : BlockPasses C.pow C.params (C.after c.chain) B)
    (genesis : B.header.hash ≠ C.params.genesis.header.hash)
    (yes : C.accepts (C.after c.chain) B)
    (run : BestRun G V C S ⟨u 2, rs, cost, m₀⟩ old u i v s t l W c depth e q m)
    (cheap : extendCost G V C c.count s.dirty.card B ≤ e) :
    Leads G.p G.lib ⟨0x2e0fe6#64, q, m⟩ (Returned G ⟨btcdRV64BestConnectBase, u, m₀⟩ rs cost
      (BestExtended G V C S m₀ old u i v s t l W c B)) := by
  have mono (n : Nat) (le : n ≤ c.count + 4 * B.size) := coins.mono le
  have one := mono (c.count + B.size) (by omega)
  have three := mono (c.count + 3 * B.size) (by omega)
  unfold extendCost at cheap
  refine ((leads_bestKnown lib coins code parts deep mem run).frozen G.keep).bind ?_
  rintro ⟨at_, q₁, heap⟩ ⟨⟨here, known, run⟩, frozen⟩
  dsimp only at here known run frozen
  rv_transport frozen
  subst here
  by_cases valid : W (u 11) &&& 2#64 = 0#64
  · rw [ite_eq_left valid] at known ⊢
    refine ((leads_bestView rt lib coins jumps code parts type'' deep previous head same settled run
      (by omega) known).frozen G.keep).bind ?_
    clear run known
    rintro ⟨at_, q₂, heap⟩ ⟨⟨p, hs, here, a₀, a₁, a₂, a₃, a₄, link, known, run⟩, frozen⟩
    dsimp only at here known a₀ a₁ a₂ a₃ a₄ link run frozen
    rv_transport frozen
    subst here
    refine ((leads_bestCheck (s := { s with coins := (p, 40) :: (hs ++ s.coins) })
      (c := { c with view := some (p, c.chain), inputs := none }) rt lib coins db works type jumps
      locks code coinCode parts deep deep' mem (tip ▸ chain) settled block rfl passes genesis a₀ a₁
      a₂ a₃ a₄ link known run ?_).frozen G.keep).bind ?_
    · dsimp only
      omega
    clear run known
    rintro ⟨at_, q₃, heap⟩ ⟨⟨hs, cs, n, le, ⟨ok, here, known, run⟩ | ⟨no, -⟩⟩, frozen⟩
    · dsimp only at here known run frozen le
      rv_transport frozen
      subst here
      have four := mono (n + 3 * B.size) (by omega)
      refine (leads_bestCoins (s := ⟨s.array, s.room, s.status, ∅, hs, cs⟩)
        (c := { c with view := some (p, B :: c.chain), inputs := none, count := n }) rt lib coins
        db works type type' jumps locks code coinCode parts deep deep' mem tip chain settled block
        tall cache cache' passes known (.inl ⟨rfl, ?_⟩) run ?_).mono fun x back => back.imp
          fun q heap result => .passed (.inr ok) (result.checked.more ?_)
      · exact withFlag_valid W (u 11)
      · unfold connectCost
        dsimp only
        omega
      · dsimp only
        omega
    · exact absurd yes no
  · rw [ite_eq_right valid] at known ⊢
    refine (leads_bestCoins rt lib coins db works type type' jumps locks code coinCode parts deep
      deep' mem tip chain settled block tall cache cache' passes known (.inr rfl) run ?_).mono
      fun x back => back.imp fun q heap result => .passed (.inl valid) ?_
    · unfold connectCost
      omega
    · exact result.more (by omega)

end BtcLean.Impl.ISA.RV64.Chain
