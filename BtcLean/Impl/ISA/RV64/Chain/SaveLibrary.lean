import BtcLean.Impl.ISA.RV64.Chain.BestIndex
import BtcLean.Impl.ISA.RV64.Chain.Go.BlockCells
import BtcLean.Impl.ISA.RV64.Chain.Go.BlockBoxAt
import BtcLean.Impl.ISA.RV64.Chain.Go.BestSite
import BtcLean.Impl.ISA.RV64.Chain.Go.Boxes
import BtcLean.Impl.ISA.RV64.Chain.Go.Coins
import BtcLean.Impl.ISA.RV64.Chain.Go.SaveSite

/-!
  # The functions of btcd that save a new block

  The function maybeAcceptBlock saves a block that has passed the first checks. It tells the
  subscribers of the BlockChain about the block at the end. Each field of the structure is the
  theorem that a proof of the machine code of the function would give. The addresses are those
  of the linked binary.

  The fields assume that the database works, so `Update` returns no error.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockRules
open Wide Go

/-- The ranges of the block at `x` that can change. The structures btcutil.Tx are at `bs`, and
the ranges `hs` have the stored hashes. -/
abbrev blockRanges (x : Word) (bs : List Word) (hs : List (Word × Nat)) : List (Word × Nat) :=
  (x + 8#64, 64) :: (boxCells bs ++ hs)

/-- The functions for the coins can use the block at `x`. They may write its ranges, and the
ranges `cs` of the coins get more ranges. -/
def Lends (G : Program) (C : CoinView) (S : Given) (b x : Word) (B : BtcLean.Block) : Prop :=
  ∀ (m : Memory) (cs hs : List (Word × Nat)) (bs : List Word) (c : CoinState) (n : Nat),
    C.holds S m b cs c → BlockBoxAt G S x B → BlockCells G S m hs x B n →
    (∀ i < B.txs.val.length,
      bs[i]? = some (S.data (S.data (x + 72#64) + BitVec.ofNat 64 (8 * i)))) →
    List.Forall₂ (Caches G m hs) bs B.txs.val → (blockRanges x bs []).Pairwise Apart →
    (∀ r ∈ blockRanges x bs [], Away r hs) → (∀ r ∈ blockRanges x bs hs, Away r cs) →
    C.holds S m b (blockRanges x bs hs ++ cs) { c with
      blocks := fun y B' n' => c.blocks y B' n' ∨ y = x ∧ B' = B ∧ n' = n }

/-- The functions that save a block. The BlockChain is at `b`, and the method `Update` of its
database starts at `f`. -/
structure SaveLibrary (G : Program) (V : IndexView) (C : CoinView) (b f : Word) : Prop where
  /-- `Update` runs the closure at X11, which saves the block whose address is in the
  closure. The database does not have a block with this hash. -/
  save : ∀ (S : Given) (r : Nat → Word) (m : Memory) (x : Word) (cs : List (Word × Nat))
      (c : CoinState) (B : BtcLean.Block) (n : Nat),
    Ready G S r m [(r 2 + 8#64, 24)] ((r 11, 16) :: cs) C.deep (C.cost (c.count + B.size)) →
    (∀ s ∈ cs, Able G S s) → Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 24) →
    SaveSite G S b f → r 10 = readLE S.start (b + 40#64) 8 → Shown G.p.readable 8 (r 11, 16) →
    readLE m (r 11) 8 = 0x2d9e30#64 → readLE m (r 11 + 8#64) 8 = x → C.holds S m b cs c →
    c.blocks x B n → c.stored B.header.hash = none → Linked G.p C.code m →
    Leads G.p G.lib ⟨f, r, m⟩
      (Returned G ⟨f, r, m⟩ ((r 2 + 8#64, 24) :: cs) (C.cost (c.count + B.size)) fun q heap =>
        q 10 = 0#64 ∧ Coins G C S b cs (c.count + B.size) m heap { c with
          stored := Function.update c.stored B.header.hash (some B) })
  /-- `sendNotification` calls the functions of the subscribers with the block at X13. They may
  take the locks of the BlockChain, of the index and of the view. The objects of the
  subscribers are in the ranges of the coins. -/
  notice : ∀ (S : Given) (r : Nat → Word) (m : Memory) (i v t : Word) (s : BestStore)
      (W : Word → Word) (c : CoinState) (B : BtcLean.Block) (n : Nat),
    Ready G S r m [(r 2 + 8#64, 32), (b + 124#64, 24), (i + 24#64, 24), (v, 4)] s.ranges C.deep
      (C.cost (c.count + B.size)) →
    (∀ r ∈ s.coins, Able G S r) → Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 32) →
    r 10 = b → r 11 = 0#64 → r 12 = 0x544360#64 → BestSite G S b i v →
    LockAt m (b + 124#64) 0#64 0#64 0#64 →
    BestIndex G V S m i v s t (C.after c.chain).headers W → C.holds S m b s.coins c →
    c.ahead = none → c.blocks (r 13) B n → Linked G.p C.code m →
    Leads G.p G.lib ⟨0x2e9b38#64, r, m⟩
      (Returned G ⟨0x2e9b38#64, r, m⟩
        ([(r 2 + 8#64, 32), (b + 124#64, 24), (i + 24#64, 24), (v, 4)] ++ s.coins)
        (C.cost (c.count + B.size)) fun _ heap => LockAt heap (b + 124#64) 0#64 0#64 0#64 ∧
          LockAt heap (i + 24#64) 0#64 0#64 0#64 ∧ readLE heap v 4 = 0#64 ∧
          Coins G C S b s.coins (c.count + B.size) m heap c)

end BtcLean.Impl.ISA.RV64.Chain
