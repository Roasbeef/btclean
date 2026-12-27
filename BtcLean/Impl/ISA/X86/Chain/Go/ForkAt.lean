import BtcLean.Impl.ISA.BlockRules.SoftFork
import BtcLean.Impl.ISA.X86.Chain.Go.TimerAt

/-!
  # A soft fork of btcd in memory on x86-64

  The parameters of a network list its soft forks. Each one is a structure
  chaincfg.ConsensusDeployment with the bit that the miners set, the numbers of the rules
  and two interface values that say when the vote starts and ends.

  Checked claims:
  * `ForkAt.more`: more inputs keep the soft fork.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.RV64.Go (Given Extends)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockRules
open Wide

/-- The structure at `a` is the soft fork `F` for the chain at `b`. -/
structure ForkAt (G : Program) (S : Given) (a b : Word) (F : SoftFork) : Prop where
  /-- The pointer is not nil. -/
  some : a ≠ 0#64
  /-- The object can be read. -/
  shown : Shown (reads G.p) 8 (a, 48)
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
  starter : readLE S.start (a + 16#64) 8 = BlockImages.btcdAMD64StarterTableBase
  /-- The start of the vote. -/
  start : TimerAt G S (readLE S.start (a + 24#64) 8) b F.start
  /-- The methods of the end. -/
  ender : readLE S.start (a + 32#64) 8 = BlockImages.btcdAMD64EnderTableBase
  /-- The end of the vote. -/
  stop : TimerAt G S (readLE S.start (a + 40#64) 8) b F.stop

variable {G : Program} {S S' : Given} {a b : Word} {F : SoftFork}

/-- An input with a soft fork. -/
theorem ForkAt.more (h : ForkAt G S a b F) (e : Extends S S') : ForkAt G S' a b F := by
  have read {x : Word} {n : Nat} (part : Part (x, n) (a, 48)) :
      readLE S'.start x n = readLE S.start x n := e.read (h.own.part part)
  exact
    { h with
      own := e.within h.own
      bit := (read (by region)).trans h.bit
      lowest := (read (by region)).trans h.lowest
      votes := (read (by region)).trans h.votes
      always := (read (by region)).trans h.always
      starter := (read (by region)).trans h.starter
      start := by rw [read (by region)]; exact h.start.more e
      ender := (read (by region)).trans h.ender
      stop := by rw [read (by region)]; exact h.stop.more e }

end BtcLean.Impl.ISA.X86.Go
