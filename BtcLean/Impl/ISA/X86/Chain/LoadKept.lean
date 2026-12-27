import BtcLean.Impl.ISA.RV64.Chain.Go.CoinLink
import BtcLean.Impl.ISA.X86.Chain.CoinRuntime
import BtcLean.Impl.ISA.X86.Chain.Go.CoinCache
import BtcLean.Impl.ISA.X86.Chain.Go.Midway
import BtcLean.Impl.ISA.X86.Chain.Go.Scaled
import BtcLean.Impl.ISA.X86.Chain.Go.Commit

/-!
  # What btcd's fetchUtxosFromCache keeps on its stack on x86-64
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

/-- What `fetchUtxosFromCache` writes besides the coins. -/
abbrev loadWrites (x : Word) : List (Word × Nat) :=
  [(x + 18446744073709551528#64, 88), (x + 8#64, 40)]

/-- What it relies on. -/
abbrev loadHolds (x v : Word) : List (Word × Nat) :=
  [(x + 18446744073709551528#64, 88), (x + 8#64, 40), (x, 8), (v, 8)]

/-- What the function keeps on its stack. The pointers to the entries start at `d`, and the
outpoints are at `z`. -/
structure LoadKept (u : Nat → Word) (v z d : Word) (len : Nat) (p : Word) (m : Memory) : Prop where
  /-- The number of entries. -/
  count : readLE m (u 4 + 18446744073709551576#64) 8 = BitVec.ofNat 64 len
  /-- The entries. -/
  rows : readLE m (u 4 + 18446744073709551600#64) 8 = d
  /-- The view. -/
  view : readLE m (u 4 + 8#64) 8 = v
  /-- The outpoints. -/
  list : readLE m (u 4 + 24#64) 8 = z
  /-- Their number. -/
  total : readLE m (u 4 + 32#64) 8 = BitVec.ofNat 64 len
  /-- The map of the view. -/
  map : readLE m v 8 = p

end BtcLean.Impl.ISA.X86.Chain
