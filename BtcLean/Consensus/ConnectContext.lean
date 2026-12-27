import BtcLean.Consensus.ConnectBlock

/-!
# What `ConnectBlock` checks a transaction against

The loop of `ConnectBlock` checks each transaction of a block against the same few facts: the height
of the block, the headers before it, and the script flags. `ConnectContext` holds them, and
`ConnectContext.ofBlock` gives them for a block on top of a chain state.

Checked claims: none, this module has definitions only.
-/

namespace BtcLean.Consensus

open Script

/-- What a transaction is checked against. -/
structure ConnectContext where
  /-- The relative locks count. -/
  enforce : Bool
  /-- The height of the block. -/
  height : Nat
  /-- The headers before the block. -/
  previous : List BlockHeader
  /-- The script flags of the block. -/
  flags : Flags

/-- What the loop checks a block against. -/
def ConnectContext.ofBlock (p : ChainParams) (s : ChainState) (b : Block) : ConnectContext where
  enforce := decide (p.scriptFlags.checkSequenceVerifyHeight ≤ s.height)
  height := s.height
  previous := s.headers
  flags := p.scriptFlags.blockScriptFlags s.height b.header.hash

end BtcLean.Consensus
