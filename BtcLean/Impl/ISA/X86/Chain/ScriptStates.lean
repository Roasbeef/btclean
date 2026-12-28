import BtcLean.Impl.ISA.BlockRules.CoinScripts
import BtcLean.Impl.ISA.RV64.Chain.JoinTxs
import BtcLean.Impl.ISA.Spend.ConsensusFlags
import BtcLean.Impl.ISA.X86.Chain.CheckConnectCode
import BtcLean.Impl.ISA.X86.Chain.Go.BlockBoxAt
import BtcLean.Impl.ISA.X86.Chain.Go.DeploymentStates
import BtcLean.Impl.ISA.X86.Chain.Go.Verdict

/-!
  # The scripts of a block in btcd on x86-64

  `checkBlockScripts` starts goroutines that check the scripts of a block. They use two caches of
  the BlockChain. The structure of this file is an assumption about the function.

  Checked claims: none, this file has only definitions.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (BlockCoins CoinMapView Fresh Given)
open BtcLean.Impl.ISA.RV64.Chain (JoinTxs)
open BtcLean.Impl.ISA.Symbolic
open Wide Go BlockRules

/-- `checkBlockScripts` with the caches of the BlockChain at `chain` returns no error exactly if
all scripts pass. The caches and the deployments lie in the same ranges. The function needs `deep`
bytes of stack and takes at most `cost` from the heap. -/
structure ScriptStates (G : Program) (S : Given) (V : CoinMapView) (D : DeploymentView)
    (chain : Word) (deep : Nat) (cost : BtcLean.Block → Nat) : Prop where
  /-- The call. RAX has the block, RBX the view, RCX the flags and RDI and RSI the caches. -/
  check : ∀ (r : Nat → Word) (g : Flags) (m : Memory) (fs p : Word) (bs : List Word)
      (hs ds : List (Word × Nat)) (t : CoinTable) (n : Nat) (b : BtcLean.Block)
      (flags : Script.Flags),
    CheckConnectCode G m → r 7 = S.data (chain + 72#64) → r 6 = S.data (chain + 96#64) →
    BlockBoxAt G S (r 0) b →
    (∀ i < b.txs.val.length,
      bs[i]? = some (S.data (S.data (r 0 + 72#64) + BitVec.ofNat 64 (8 * i)))) →
    JoinTxs b.txs.val → (∀ tx ∈ b.txs.val, ∀ o ∈ spentBy tx, (t.entry o).isSome) →
    Shown (reads G.p) 8 (r 3, 8) → readLE m (r 3) 8 = p →
    BlockCoins G.base S V m p bs b.txs.val hs t n → D.holds m ds →
    (flags.witness = true → flags.p2sh = true) → (flags.taproot = true → flags.witness = true) →
    (r 1).setWidth 32 = Spend.btcdFlagWord flags →
    Ready G S r m [(r 4 + 8#64, 40)] ([(r 3, 8)] ++ (hs ++ ds)) deep (cost b) →
    (∀ s ∈ hs ++ ds, RV64.Go.Able G.base S s) → (∀ s ∈ hs ++ ds, Away s [(r 3, 8)]) →
    (∀ s ∈ ds, Away s hs) → Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 40) →
    Leads G.p G.lib ⟨0x7bcc80#64, r, g, m, fs⟩
      (Returned G ⟨0x7bcc80#64, r, g, m, fs⟩ ([(r 4 + 8#64, 40)] ++ (hs ++ ds)) (cost b)
        fun q heap =>
          Verdict (t.ScriptsPass flags b.txs.val) (q 0) ∧ ∃ hs' ds',
            BlockCoins G.base S V heap p bs b.txs.val hs' t n ∧ D.holds heap ds' ∧
            (∀ s ∈ ds', Away s hs') ∧ (∀ s ∈ hs', Fresh G.base m heap hs s) ∧
            ∀ s ∈ ds', Fresh G.base m heap ds s)

end BtcLean.Impl.ISA.X86.Chain
