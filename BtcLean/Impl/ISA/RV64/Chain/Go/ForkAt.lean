import BtcLean.Impl.ISA.BlockRules.SoftFork
import BtcLean.Impl.ISA.RV64.Chain.Go.TimerAt

/-!
  # The parameters of a soft fork in btcd's memory

  The structure chaincfg.ConsensusDeployment has 48 bytes: the bit of the version, three
  32-bit numbers and two interface values for the start and the end of the vote.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.Symbolic
open BlockRules

/-- The object at `a` has the parameters `F`. The chain at `b` is the clock of the vote. -/
structure ForkAt (G : Program) (S : Given) (a b : Word) (F : SoftFork) : Prop where
  /-- The pointer is not nil. -/
  some : a ≠ 0#64
  /-- The object can be read. -/
  shown : Shown G.p.readable 8 (a, 48)
  /-- No function changes it. -/
  own : Within S.I (a, 48)
  /-- The bit of the version. -/
  bit : readLE S.start a 1 = BitVec.ofNat 64 F.bit
  /-- The version has 32 bits. -/
  few : F.bit < 32
  /-- The lowest height. -/
  lowest : readLE S.start (a + 4#64) 4 = BitVec.ofNat 64 F.lowest
  /-- The number of votes. -/
  votes : readLE S.start (a + 8#64) 4 = BitVec.ofNat 64 F.votes
  /-- The height from which on the rules hold without a vote. -/
  always : readLE S.start (a + 12#64) 4 = BitVec.ofNat 64 F.always
  /-- The numbers have 32 bits. -/
  small : F.lowest < 2 ^ 32 ∧ F.votes < 2 ^ 32 ∧ F.always < 2 ^ 32
  /-- The methods of the start. -/
  starter : readLE S.start (a + 16#64) 8 = BlockImages.btcdRV64StarterTableBase
  /-- The start of the vote. -/
  start : TimerAt G S (readLE S.start (a + 24#64) 8) b F.start
  /-- The methods of the end. -/
  ender : readLE S.start (a + 32#64) 8 = BlockImages.btcdRV64EnderTableBase
  /-- The end of the vote. -/
  stop : TimerAt G S (readLE S.start (a + 40#64) 8) b F.stop

end BtcLean.Impl.ISA.RV64.Go
