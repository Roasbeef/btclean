import BtcLean.Impl.ISA.RV64.Chain.BtcdCoinSpend
import BtcLean.Impl.ISA.X86.Chain.BtcdCoinLost
import BtcLean.Impl.ISA.X86.Chain.BtcdSpendMark
import BtcLean.Impl.ISA.X86.Chain.BtcdSpentPush
import BtcLean.Impl.ISA.X86.Chain.Go.Scaled

/-!
  # The state of btcd's connectTransaction between two inputs on x86-64
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64.Go (Activation BlockCoins CoinMapView Given Now Pool SpentAt)
open BtcLean.Impl.ISA.RV64.Chain (connectTxWrites)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

/-- The state of `connectTransaction` between two inputs. The view has the entries of `t`. The
slice of spent coins has the coins `l` and room for `e` more. -/
structure SpendState (G : Program) (S : Given) (V : CoinMapView) (A : Activation) (x v : Word)
    (depth : Nat) (new : List (Word × Nat)) (k : Nat) (p : Word) (bs : List Word) (txs : List Tx)
    (hs zs : List (Word × Nat)) (h : Word) (n : Nat) (t : CoinTable) (l : List Coin) (e : Nat)
    (heap : Memory) : Prop where
  /-- The code. -/
  code : CoinCode G heap
  /-- The run goes on. -/
  now : Now G.base S A (x + 18446744073709551432#64) depth (connectTxWrites x) (connectTxHolds x v)
      new
    k heap
  /-- The function owns the coins, the ids and the slice. -/
  pool : Pool G.base S A (x + 18446744073709551432#64) (connectTxHolds x v) (hs ++ zs) heap
  /-- The coins and the ids. -/
  coins : BlockCoins G.base S V heap p bs txs hs t n
  /-- The slice. -/
  spent : SpentAt G.base S heap h zs l e

end BtcLean.Impl.ISA.X86.Chain
