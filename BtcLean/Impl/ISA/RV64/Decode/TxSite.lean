import BtcLean.Impl.ISA.RV64.Decode.OwnMove
import BtcLean.Impl.ISA.RV64.Decode.ReaderLibrary
import BtcLean.Impl.ISA.RV64.Decode.TxFrame

/-!
  # What does not change while btcd reads a transaction

  Checked claims: this module only has definitions.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open Go

/-- The libraries, the arguments and the ranges. The function started with the
registers `r` and the memory `start`. It may write `ws`, and its caller gave the
ranges `old` to it. -/
structure TxSite (G : Program) (S : Given) (pool r : Nat → Word) (start : Memory)
    (ws old : List (Word × Nat)) : Prop where
  /-- The functions and the constants of the binary. -/
  lib : ReaderLibrary G S pool
  /-- The arguments. -/
  args : TxArgs G r
  /-- The function can run. -/
  ready : Ready G S r start (txRanges r) [] (txDepth G + 480) 0
  /-- The function writes its frame, its arguments and the ranges of the caller. -/
  writes : Inside ws ((txFrame r :: txRanges r) ++ old)

end BtcLean.Impl.ISA.RV64.Decode
