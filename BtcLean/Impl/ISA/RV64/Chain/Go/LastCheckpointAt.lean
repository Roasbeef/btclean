import BtcLean.Impl.ISA.RV64.Chain.Go.Slice

/-!
  # The last checkpoint of a BlockChain of btcd on RV64

  The function `checkConnectBlock` reads the height of the last checkpoint.

  Checked claims: none, this file has only definitions.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.Symbolic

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
