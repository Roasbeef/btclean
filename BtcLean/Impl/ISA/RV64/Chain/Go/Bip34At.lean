import BtcLean.Consensus.Bip30
import BtcLean.Impl.ISA.RV64.Chain.Go.Slice
import BtcLean.Impl.ISA.RV64.Chain.Go.Text

/-!
  # The parameters for BIP34 in btcd's memory

  The parameters of the chain have the height and the hash of the first block that follows BIP34.

  Checked claims: none, this file has only definitions.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Consensus

/-- The parameters at `a` say from which block on the coinbase has the height. -/
structure Bip34At (G : Program) (S : Given) (a : Word) (P : ChainParams) : Prop where
  /-- The pointer is not nil. -/
  some : a ≠ 0#64
  /-- The fields can be read. -/
  shown : Shown G.p.readable 8 (a + 120#64, 16)
  /-- No function changes them. -/
  own : Within S.I (a + 120#64, 16)
  /-- The height. -/
  height : readLE S.start (a + 120#64) 4 = BitVec.ofNat 64 P.bip34Height
  /-- It is a positive 32-bit integer. -/
  low : P.bip34Height < 2 ^ 31
  /-- There is a hash. -/
  known : S.data (a + 128#64) ≠ 0#64
  /-- The hash. -/
  hash : Text G S (S.data (a + 128#64)) P.bip34Hash.bytes
  /-- The blocks that repeat a coinbase. -/
  repeats : P.bip30Repeats =
    [(91842, ChainParams.bip30RepeatHash91842), (91880, ChainParams.bip30RepeatHash91880)]
  /-- The height from which on a block may repeat a coinbase again. -/
  limit : P.bip34ImpliesBip30Limit = 1983702

end BtcLean.Impl.ISA.RV64.Go
