import BtcLean.Impl.ISA.X86.Chain.BtcdCoinAddAll
import BtcLean.Impl.ISA.X86.Chain.Go.BlockCoins
import BtcLean.Impl.ISA.X86.Chain.Go.ErrorLibrary
import BtcLean.Impl.ISA.X86.Chain.Go.HashLibrary

/-!
  # The code of btcd's functions on coins on x86-64
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Memory)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

/-- The code of the functions that change the coins. -/
structure CoinCode (G : Program) (m : Memory) : Prop where
  /-- The tokenizer. -/
  sigs : Linked G.p BtcdSigOpsAMD64.image m
  /-- The functions for scripts. -/
  scripts : Linked G.p BtcdScriptAMD64.image m
  /-- The functions for the ids. -/
  merkle : Linked G.p BtcdMerkleAMD64.image m
  /-- The functions for the sizes. -/
  sizes : Linked G.p BtcdSizesAMD64.image m
  /-- The functions for the coins. -/
  coins : Linked G.p BtcdCoinsAMD64.image m

end BtcLean.Impl.ISA.X86.Chain
