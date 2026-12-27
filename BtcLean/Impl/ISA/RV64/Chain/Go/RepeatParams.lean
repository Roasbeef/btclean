import BtcLean.Consensus.Bip30
import BtcLean.Impl.ISA.RV64.Chain.Go.Slice
import BtcLean.Impl.ISA.RV64.Chain.Go.Text

/-!
  # The parameters for the coins in btcd on RV64

  Two blocks repeat the coinbase of an earlier block. Their hashes are global variables. The
  parameters of the chain have the height and the hash of the first block that follows BIP34.

  Checked claims:
  * `Bip34At`: the parameters of the consensus model are in memory.
  * `RepeatHashes`: the two hashes are in memory.
  * `MaturityAt`: a coinbase can be spent after 100 blocks.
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
  shown : Shown G.p.readable 8 (a + 96#64, 16)
  /-- No function changes them. -/
  own : Within S.I (a + 96#64, 16)
  /-- The height. -/
  height : readLE S.start (a + 96#64) 4 = BitVec.ofNat 64 P.bip34Height
  /-- It is a positive 32-bit integer. -/
  low : P.bip34Height < 2 ^ 31
  /-- There is a hash. -/
  known : S.data (a + 104#64) ≠ 0#64
  /-- The hash. -/
  hash : Text G S (S.data (a + 104#64)) P.bip34Hash.bytes
  /-- The blocks that repeat a coinbase. -/
  repeats : P.bip30Repeats =
    [(91842, ChainParams.bip30RepeatHash91842), (91880, ChainParams.bip30RepeatHash91880)]
  /-- The height from which on a block may repeat a coinbase again. -/
  limit : P.bip34ImpliesBip30Limit = 1983702

/-- The global variables with the hashes of the two blocks. -/
structure RepeatHashes (G : Program) (S : Given) : Prop where
  /-- They can be read. -/
  shown : Shown G.p.readable 8 (0xa76db0#64, 16)
  /-- No function changes them. -/
  own : Within S.I (0xa76db0#64, 16)
  /-- The first variable is set. -/
  one : S.data 0xa76db0#64 ≠ 0#64
  /-- The second one, too. -/
  two : S.data 0xa76db8#64 ≠ 0#64
  /-- The first hash. -/
  first : Text G S (S.data 0xa76db0#64) ChainParams.bip30RepeatHash91842.bytes
  /-- The second hash. -/
  second : Text G S (S.data 0xa76db8#64) ChainParams.bip30RepeatHash91880.bytes

/-- The parameters at `a` say how old a coinbase must be. -/
structure MaturityAt (G : Program) (S : Given) (a : Word) : Prop where
  /-- The field can be read. -/
  shown : Shown G.p.readable 2 (a + 120#64, 2)
  /-- No function changes it. -/
  own : Within S.I (a + 120#64, 2)
  /-- The number of blocks. -/
  value : readLE S.start (a + 120#64) 2 = BitVec.ofNat 64 coinbaseMaturity

end BtcLean.Impl.ISA.RV64.Go
