import BtcLean.Consensus.ChainParams
import BtcLean.Impl.ISA.RV64.Chain.Go.Slice

/-!
  # What btcd's checkConnectBlock reads from the BlockChain on RV64

  The function reads the height of the last checkpoint. From the chain parameters it reads the
  heights of two soft forks and the number of blocks between two halvings of the subsidy.

  Checked claims: none, this file has only definitions.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.Symbolic

/-- The chain parameters at `a` have these numbers. -/
structure RulesAt (G : Program) (S : Given) (a : Word) (P : ChainParams) : Prop where
  /-- The fields can be read. -/
  shown : Shown G.p.readable 4 (a + 112#64, 16)
  /-- No function changes them. -/
  own : Within S.I (a + 112#64, 16)
  /-- `BIP0065Height`. -/
  bip65 : readLE S.start (a + 112#64) 4 =
    BitVec.ofNat 64 P.scriptFlags.checkLockTimeVerifyHeight
  /-- `BIP0066Height`. -/
  bip66 : readLE S.start (a + 116#64) 4 = BitVec.ofNat 64 P.scriptFlags.derSigHeight
  /-- `SubsidyReductionInterval`. -/
  interval : readLE S.start (a + 124#64) 4 = BitVec.ofNat 64 P.subsidyHalvingInterval
  /-- The first height fits a signed number of 32 bits. -/
  low65 : P.scriptFlags.checkLockTimeVerifyHeight < 2 ^ 31
  /-- The second height does. -/
  low66 : P.scriptFlags.derSigHeight < 2 ^ 31
  /-- The interval does. -/
  small : P.subsidyHalvingInterval < 2 ^ 31

/-- The BlockChain at `b` starts with the slice of its checkpoints, and `last` is the height of
the last one. -/
structure LastCheckpointAt (G : Program) (S : Given) (b : Word) (last : Option Nat) : Prop where
  /-- The slice can be read. -/
  shown : Shown G.p.readable 8 (b, 16)
  /-- No function changes it. -/
  own : Within S.I (b, 16)
  /-- The slice is empty, or its last element has this height. -/
  value : (last = none ∧ S.data (b + 8#64) = 0#64) ∨
    ∃ n len, last = some n ∧ n < 2 ^ 31 ∧ len < 2 ^ 32 ∧
      S.data (b + 8#64) = BitVec.ofNat 64 (len + 1) ∧
      S.data b + BitVec.ofNat 64 (16 * len) ≠ 0#64 ∧
      Shown G.p.readable 8 (S.data b + BitVec.ofNat 64 (16 * len), 8) ∧
      Within S.I (S.data b + BitVec.ofNat 64 (16 * len), 8) ∧
      readLE S.start (S.data b + BitVec.ofNat 64 (16 * len)) 4 = BitVec.ofNat 64 n

end BtcLean.Impl.ISA.RV64.Go
