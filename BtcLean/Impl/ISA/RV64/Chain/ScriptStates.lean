import BtcLean.Impl.ISA.BlockRules.CoinScripts
import BtcLean.Impl.ISA.RV64.Chain.Go.BlockBoxAt
import BtcLean.Impl.ISA.RV64.Chain.Go.DeploymentStates
import BtcLean.Impl.ISA.RV64.Chain.Go.Verdict
import BtcLean.Impl.ISA.RV64.Chain.JoinState
import BtcLean.Impl.ISA.Spend.ConsensusFlags

/-!
  # The scripts of a block in btcd on RV64

  `checkBlockScripts` starts goroutines that check the scripts of a block. They use two caches of
  the BlockChain. The structure of this file is an assumption about the function.

  Checked claims: none, this file has only definitions.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide Go BlockRules

/-- `checkBlockScripts` with the caches of the BlockChain at `chain` returns no error exactly if
all scripts pass. The caches and the deployments lie in the same ranges. The function needs `deep`
bytes of stack and takes at most `cost` from the heap. -/
structure ScriptStates (G : Program) (S : Given) (V : CoinMapView) (D : DeploymentView)
    (chain : Word) (deep : Nat) (cost : BtcLean.Block → Nat) : Prop where
  /-- The call. X10 has the block, X11 the view and X12 the flags. -/
  check : ∀ (r : Nat → Word) (m : Memory) (p : Word) (bs : List Word)
      (hs ds : List (Word × Nat)) (t : CoinTable) (n : Nat) (b : BtcLean.Block)
      (flags : Script.Flags),
    SequenceCode G.p m → r 13 = S.data (chain + 72#64) → r 14 = S.data (chain + 96#64) →
    BlockBoxAt G S (r 10) b →
    (∀ i < b.txs.val.length,
      bs[i]? = some (S.data (S.data (r 10 + 72#64) + BitVec.ofNat 64 (8 * i)))) →
    JoinTxs b.txs.val → (∀ tx ∈ b.txs.val, ∀ o ∈ spentBy tx, (t.entry o).isSome) →
    Shown G.p.readable 8 (r 11, 8) → readLE m (r 11) 8 = p →
    BlockCoins G S V m p bs b.txs.val hs t n → D.holds m ds →
    (flags.witness = true → flags.p2sh = true) → (flags.taproot = true → flags.witness = true) →
    r 12 = (Spend.btcdFlagWord flags).zeroExtend 64 →
    Ready G S r m [(r 2 + 8#64, 40)] ([(r 11, 8)] ++ (hs ++ ds)) deep (cost b) →
    (∀ s ∈ hs ++ ds, Able G S s) → (∀ s ∈ hs ++ ds, Away s [(r 11, 8)]) →
    (∀ s ∈ ds, Away s hs) → Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 40) →
    Leads G.p G.lib ⟨0x2eb9c0#64, r, m⟩
      (Returned G ⟨0x2eb9c0#64, r, m⟩ ([(r 2 + 8#64, 40)] ++ (hs ++ ds)) (cost b) fun q heap =>
        Verdict (t.ScriptsPass flags b.txs.val) (q 10) ∧ ∃ hs' ds',
          BlockCoins G S V heap p bs b.txs.val hs' t n ∧ D.holds heap ds' ∧
          (∀ s ∈ ds', Away s hs') ∧ (∀ s ∈ hs', Fresh G m heap hs s) ∧
          ∀ s ∈ ds', Fresh G m heap ds s)

end BtcLean.Impl.ISA.RV64.Chain
