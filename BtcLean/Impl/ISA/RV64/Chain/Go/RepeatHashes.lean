import BtcLean.Consensus.Bip30
import BtcLean.Impl.ISA.RV64.Chain.Go.Slice
import BtcLean.Impl.ISA.RV64.Chain.Go.Text

/-!
  # The two blocks that repeat a coinbase in btcd's memory

  Two blocks repeat the coinbase of an earlier block. Their hashes are global variables.

  Checked claims: none, this file has only definitions.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Consensus

/-- The global variables with the hashes of the two blocks. -/
structure RepeatHashes (G : Program) (S : Given) : Prop where
  /-- They can be read. -/
  shown : Shown G.p.readable 8 (0xa86f70#64, 16)
  /-- No function changes them. -/
  own : Within S.I (0xa86f70#64, 16)
  /-- The first variable is set. -/
  one : S.data 0xa86f70#64 ≠ 0#64
  /-- The second one, too. -/
  two : S.data 0xa86f78#64 ≠ 0#64
  /-- The first hash. -/
  first : Text G S (S.data 0xa86f70#64) ChainParams.bip30RepeatHash91842.bytes
  /-- The second hash. -/
  second : Text G S (S.data 0xa86f78#64) ChainParams.bip30RepeatHash91880.bytes

end BtcLean.Impl.ISA.RV64.Go
