import BtcLean.Impl.ISA.RV64.Chain.ContextualCheckBlockHeader
import BtcLean.Impl.ISA.RV64.Chain.HeaderIndex

/-!
  # The reasons of `AcceptBlockHeader` for a rejection in Core on RV64
-/

namespace BtcLean.Impl.ISA.RV64.Chain.AcceptHeader

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)

/-- The code stands for a reason to reject the header `x`. The index `I` was in the memory `m`.
The clock may show the seconds that satisfy `shows`. The caller says in `enough` if it saw enough
work. Status flags 32 and 64 mark a failed block and a block after a failed one. -/
inductive Refusal (P : HeaderChainParams) (I : HeaderIndex) (x : BlockHeader)
    (shows : Nat → Prop) (enough : Word) (m : Memory) : Word → Prop
  /-- `BLOCK_CACHED_INVALID`: the index has the header, and its block failed. -/
  | known (y : Word) (mem : y ∈ I.nodes) (named : I.name y = x.hash)
      (failed : readLE m (y + 128#64) 4 &&& 96#64 ≠ 0#64) : Refusal P I x shows enough m 3#64
  /-- `BLOCK_INVALID_HEADER`: the header has not enough proof of work for its target, or its
  target is out of range. -/
  | work (bad : P.pow.checkProofOfWork x.hash x.bits ≠ true) : Refusal P I x shows enough m 4#64
  /-- `BLOCK_INVALID_HEADER`: the header breaks a rule for its place in the chain. -/
  | context (y : Word) (mem : y ∈ I.nodes) (named : I.name y = x.prevBlockHash)
      (bad : ¬ContextRules P (I.branch y).headers x) : Refusal P I x shows enough m 4#64
  /-- `BLOCK_MISSING_PREV`: the index does not have the previous header. -/
  | missing (none : ¬I.Has x.prevBlockHash) : Refusal P I x shows enough m 6#64
  /-- `BLOCK_INVALID_PREV`: the previous block failed. -/
  | previous (y : Word) (mem : y ∈ I.nodes) (named : I.name y = x.prevBlockHash)
      (failed : readLE m (y + 128#64) 4 &&& 96#64 ≠ 0#64) : Refusal P I x shows enough m 7#64
  /-- `BLOCK_INVALID_PREV`: a block before failed. -/
  | ancestor (y : Word) (mem : y ∈ I.nodes) (named : I.name y = x.prevBlockHash) (n : Word)
      (failed : n ∈ I.failed.list) (e : Word × BlockHeader) (on : e ∈ I.branch y)
      (same : e.1 = I.failedKey n) : Refusal P I x shows enough m 7#64
  /-- `BLOCK_TIME_FUTURE`: the time is too far after the clock. -/
  | time (now : Nat) (clock : shows now) (bad : ¬futureTimeRule.Holds (now, x)) :
      Refusal P I x shows enough m 8#64
  /-- `BLOCK_HEADER_LOW_WORK`: the caller did not see enough work. -/
  | total (none : enough = 0#64) : Refusal P I x shows enough m 10#64

end BtcLean.Impl.ISA.RV64.Chain.AcceptHeader
