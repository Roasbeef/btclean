import BtcLean.Impl.ISA.RV64.Chain.BtcdSpentCopy
import BtcLean.Impl.ISA.RV64.Chain.CoinCode
import BtcLean.Impl.ISA.RV64.Chain.Go.BlockCoins
import BtcLean.Impl.ISA.RV64.Chain.Go.SpentAt

/-!
  # The state of btcd's connectTransaction between two inputs on RV64

  Checked claims: none, this file has only definitions.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

/-- The state of `connectTransaction` between two inputs. The view has the entries of `t`. The
slice of spent coins has the coins `l` and room for `e` more. -/
structure SpendState (G : Program) (S : Given) (V : CoinMapView) (A : Activation) (x v : Word)
    (depth : Nat) (new : List (Word × Nat)) (k : Nat) (p : Word) (bs : List Word) (txs : List Tx)
    (hs zs : List (Word × Nat)) (h : Word) (n : Nat) (t : CoinTable) (l : List Coin) (e : Nat)
    (heap : Memory) : Prop where
  /-- The code. -/
  code : CoinCode G.p heap
  /-- The run goes on. -/
  now : Now G S A (x + 18446744073709551432#64) depth (connectTxWrites x) (connectTxHolds x v) new k
    heap
  /-- The function owns the coins, the ids and the slice. -/
  pool : Pool G S A (x + 18446744073709551432#64) (connectTxHolds x v) (hs ++ zs) heap
  /-- The coins and the ids. -/
  coins : BlockCoins G S V heap p bs txs hs t n
  /-- The slice. -/
  spent : SpentAt G S heap h zs l e

end BtcLean.Impl.ISA.RV64.Chain
