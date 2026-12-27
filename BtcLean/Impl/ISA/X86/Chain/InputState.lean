import BtcLean.Impl.ISA.BlockRules.CoinInputs
import BtcLean.Impl.ISA.RV64.Chain.Go.PoolBox
import BtcLean.Impl.ISA.X86.Chain.ConnectCode
import BtcLean.Impl.ISA.X86.Chain.Go.BlockCoinCalls
import BtcLean.Impl.ISA.X86.Chain.Go.Midway
import BtcLean.Impl.ISA.X86.Chain.Go.PrintId
import BtcLean.Impl.ISA.X86.Chain.Go.RuleVerdict

/-!
  # The state of btcd's CheckTransactionInputs on x86-64
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64.Go (Activation BlockCoins CoinMapView Given Now Pool)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

/-- What `CheckTransactionInputs` writes besides the ids. -/
abbrev inputWrites (x : Word) : List (Word × Nat) :=
  [(x + 18446744073709551272#64, 344), (x + 8#64, 32)]

/-- What it relies on. The view is at `v`. -/
abbrev inputHolds (x v : Word) : List (Word × Nat) :=
  [(x + 18446744073709551272#64, 344), (x + 8#64, 32), (x, 8), (v, 8)]

/-- The state of `CheckTransactionInputs`. -/
structure InputState (G : Program) (S : Given) (V : CoinMapView) (A : Activation) (x v : Word)
    (depth : Nat) (new : List (Word × Nat)) (k : Nat) (p : Word) (bs : List Word) (txs : List Tx)
    (hs : List (Word × Nat)) (t : CoinTable) (n : Nat) (heap : Memory) : Prop where
  /-- The code. -/
  code : ConnectCode G heap
  /-- The run goes on. -/
  now : Now G.base S A (x + 18446744073709551272#64) depth (inputWrites x) (inputHolds x v) new
    k heap
  /-- The function owns the ids. -/
  pool : Pool G.base S A (x + 18446744073709551272#64) (inputHolds x v) hs heap
  /-- The coins and the ids. -/
  coins : BlockCoins G.base S V heap p bs txs hs t n

end BtcLean.Impl.ISA.X86.Chain
