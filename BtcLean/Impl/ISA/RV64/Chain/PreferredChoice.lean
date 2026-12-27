import BtcLean.Consensus.ValidChain
import BtcLean.Impl.ISA.RV64.Chain.ChainChoice

/-!
  # The best chain of btcd is the preferred valid chain of the consensus rules

  The candidates are the chains in btcd's block index. The function checkConnectBlock has to
  decide the consensus rules for their blocks, which have passed all other checks before.

  Checked claims:
  * `accepted_iff`: btcd accepts all blocks of a known chain if and only if the chain is valid.
  * `ChainChoice.preferred`: the best chain is a preferred valid chain.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.BlockRules
open BtcLean.Consensus BtcLean.Consensus.Pow
open Go

variable {G : Program} {C : CoinView} {S : Given} {ks : List (Word × Nat)}
  {stored : Hash256 → Option BtcLean.Block} {g t x : Word} {W : Word → Word}
  {bs cs : List BtcLean.Block}

/-- The function checkConnectBlock decides the consensus rules for each stored block that has
passed the other checks. -/
def Decides (C : CoinView) (stored : Hash256 → Option BtcLean.Block) : Prop :=
  ∀ (l : List BtcLean.Block) (B : BtcLean.Block), KnownBlock C stored (C.after l) B →
    (C.accepts (C.after l) B ↔ BlockConnects C.pow C.params (C.after l) B)

/-- The blocks of a chain from the genesis block on. -/
def fromGenesis (C : CoinView) (bs : List BtcLean.Block) : List BtcLean.Block :=
  C.params.genesis :: bs.reverse

/-- The chains in the block index. -/
def knownBlockChains (G : Program) (C : CoinView) (S : Given) (ks : List (Word × Nat))
    (stored : Hash256 → Option BtcLean.Block) (g : Word) : Set (List BtcLean.Block) :=
  {chain | ∃ x bs, KnownAt G C S ks stored g x bs ∧ chain = fromGenesis C bs}

/-- The headers of the chain. -/
theorem headers_fromGenesis (C : CoinView) (bs : List BtcLean.Block) :
    blockChainHeaders (fromGenesis C bs) = (C.after bs).headers := by
  rw [show C.after bs = _ from stateAfter_eq bs, ChainState.headers_successors, fromGenesis,
    blockChainHeaders, List.map_cons, List.reverse_cons]
  rfl

/-- The function accepts all blocks of a known chain if and only if the chain is valid. -/
theorem accepted_iff (rule : Decides C stored)
    (known : ∀ (j : Nat) (B : BtcLean.Block), bs[j]? = some B →
      KnownBlock C stored (C.after (bs.drop (j + 1))) B) :
    Accepted C bs ↔ ValidChain C.pow C.params (fromGenesis C bs) := by
  refine Iff.trans ?_ (and_iff_right rfl).symm
  induction bs with
  | nil => exact ⟨fun _ => trivial, fun _ j B at_ => (nomatch at_)⟩
  | cons B bs ih =>
    rw [blocksConnect_reverse, ← ih fun j => known (j + 1)]
    have first := rule bs B (known 0 B rfl)
    constructor
    · exact fun all => ⟨fun j => all (j + 1), first.mp (all 0 B rfl)⟩
    · rintro ⟨all, last⟩ (_ | j) B' at_
      · obtain rfl : B = B' := Option.some.inj at_
        exact first.mpr last
      · exact all j B' at_

/-- The best chain is a preferred valid chain among the chains in the block index. -/
theorem ChainChoice.preferred (h : ChainChoice G C S ks stored g W 0#64 t cs)
    (rule : Decides C stored) :
    PreferredBlockChain C.pow C.params (knownBlockChains G C S ks stored g) (fromGenesis C cs) := by
  refine ⟨⟨t, cs, h.tip, rfl⟩, (accepted_iff rule h.tip.block).mp h.valid, ?_⟩
  rintro _ ⟨x, bs, known, rfl⟩ valid
  unfold blockChainWork
  rw [headers_fromGenesis, headers_fromGenesis]
  refine h.best known ?_ ((accepted_iff rule known.block).mpr valid)
  obtain ⟨y, l, eq, -⟩ := after_cons C bs
  have node := known.chain
  rw [eq] at node
  exact node.1.some

end BtcLean.Impl.ISA.RV64.Chain
