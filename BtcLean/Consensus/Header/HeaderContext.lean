import BtcLean.Block.BlockHeader
/-!
  # Header evaluation context

  What Bitcoin Core v28.0's `ContextualCheckBlockHeader`
  (`src/validation.cpp:4159-4211`) reads besides the header itself: the
  height the header would have, `pindexPrev->nHeight + 1`, and the parent
  entry `pindexPrev` with its ancestors. Here the parent and its ancestors
  are a tip-first header list.

  The context is supplied by the caller and is not authenticated. Nothing
  here checks that `previous` is hash-linked (`IsChain` in
  `Block/Chain.lean` does that), that the header's `prevBlockHash` is the
  hash of the head of `previous`, or that `height` is the number of headers
  above genesis. The rules stated over this context are correct for a
  context that does describe the header's position; for any other context
  they decide something about that other position. Core never evaluates the
  function with no parent (it asserts `pindexPrev != nullptr`), because the
  genesis block is fixed by the chain parameters and not validated.

  The local clock that `time-too-new` reads is deliberately not a field: it
  is a property of the node, not of the chain, so the rule that reads it
  takes it as a separate input (`Header/Timestamp.lean`).
-/

namespace BtcLean.Consensus

/-- The chain position a header is validated at: the height it would have,
the header, and its parent with the parent's ancestors, tip-first. -/
structure HeaderContext where
  /-- The height the header would have, `pindexPrev->nHeight + 1`. -/
  height : Nat
  /-- The parent header followed by its ancestors, newest first. Only the
  first `medianTimeSpan` are read by the timestamp rule; a rule computing the
  required `nBits` may read more. -/
  previous : List BlockHeader
  /-- The header being validated. -/
  header : BlockHeader
  deriving DecidableEq

end BtcLean.Consensus
