import BtcLean.Impl.ISA.RV64.Chain.Connect.ConnectLoop
import BtcLean.Impl.ISA.RV64.Chain.Connect.EndMarks
import BtcLean.Impl.ISA.RV64.Chain.Connect.EndReward

/-!
# What a call of `ConnectBlock` can do

The function connects the block, or only checks it, or fails to write its undo data, or rejects the
block. It rejects at four places. Each place belongs to a rule that the block does not pass.

Checked claims: none, this module has definitions only.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus (ChainParams ChainState ConnectContext TxsPass bip30Rule blockFees
  coinbaseValueOut)
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H} {B : BestView V}
  {K : ScriptCaches p H} {r : Nat → Word} {cell n c : Word} {pow : Consensus.PowParams}
  {s : ChainState} {b : BtcLean.Block} {e : Word × BlockHeader} {rest : Branch} {t : FlagTree}
  {F F' : List (Word × Nat)} {coins : UtxoSet} {total : Nat} {m : Memory}

/-- The function has returned `v` to its caller. The view stands for `coins`. Only the view, the
stack and the objects of the caller have changed, and no block of the function stays behind. -/
def BlockReturned (_ : ConnectSite B K r pow s b e rest n c t F m) (coins : UtxoSet)
    (total : Nat) (v : Word) (F' : List (Word × Nat)) (out : State) : Prop :=
  out.pc = r 1 ∧ out.regs 2 = r 2 ∧ Keeps CoreSha.saved out.regs r ∧ out.regs 10 = v ∧
    K.holds out.mem ∧ ∃ spent ≤ total,
      HandingOver V (connectStack r :: (K.ranges ++ connectOutside r n)) (r 14) coins F m spent
        F' [] out.mem

/-- The block is connected. The function returns true, the state has no rejection, the best block
of the view is this block and the status of its entry is raised. -/
def BlockStored (site : ConnectSite B K r pow s b e rest n c t F m) (total : Nat) (out : State) :
    Prop :=
  ∃ F', BlockReturned site (s.utxos.applyTxsCore s.height b.txs.val) total 1#64 F' out ∧
    FreshState p H (r 12) out.mem ∧ B.best (r 14) b.header.hash F' out.mem ∧
      Raised (readLE out.mem (r 13 + 88#64) 4)

/-- The caller only wants the checks. The function returns true and the state has no rejection. -/
def BlockChecked (site : ConnectSite B K r pow s b e rest n c t F m) (total : Nat) (out : State) :
    Prop :=
  ∃ F', BlockReturned site (s.utxos.applyTxsCore s.height b.txs.val) total 1#64 F' out ∧
    FreshState p H (r 12) out.mem

/-- The write of the undo data has failed. The function returns false, and the state is in the mode
for errors. -/
def BlockUnwritten (site : ConnectSite B K r pow s b e rest n c t F m) (total : Nat)
    (out : State) : Prop :=
  ∃ F', BlockReturned site (s.utxos.applyTxsCore s.height b.txs.val) total 0#64 F' out ∧
    readLE out.mem (r 12) 4 = 2#64

/-- The function is at one of its four places for a rejection, and the rule for this place does not
hold. -/
def BlockRejecting (site : ConnectSite B K r pow s b e rest n c t F m) (lib : Library)
    (cell : Word) (total : Nat) (out : State) : Prop :=
  BadBlock site lib cell out ∨
    (EarlyAt site lib cell none 1032#64 (startRoom V b) [] (EarlyHeld r c b.header.hash) out ∧
      ¬(bip30Rule ChainParams.mainnet).Holds (s.headers, s.utxos, b)) ∨
    (BadRun site lib cell total out ∧
      ¬∃ spent, TxsPass (mainContext s b) s.utxos 0 0 b.txs.val spent) ∨
    ∃ spent, TxsPass (mainContext s b) s.utxos 0 0 b.txs.val spent ∧
      blockReward s (blockFees spent b.txs.val) < coinbaseValueOut b ∧
        ∃ used o len, used ≤ total ∧
          EndAt site lib cell none (s.utxos.applyTxsCore s.height b.txs.val) used o len 3844#64
            (AtReward site (blockFees spent b.txs.val)) out

end BtcLean.Impl.ISA.RV64.Chain
