# Core's block reader on x86-64

The pinned x86-64 binary of Bitcoin Core turns the bytes of a `block` message into a `CBlock` with
`CBlock::Unserialize`. This directory proves that its machine code agrees with the decoder of the
specification, `Codec.decode (α := Block)`. [The RV64 directory](../../RV64/Parse/README.md) does
the same for the RV64 binary.

Checked claims:

* [`leads_readBlock`](ReadBlock.lean): if the bytes start with a block, the function returns and
  the block is in memory, with all transactions, their txids and their wtxids. The stream has the
  bytes behind the block left. For all other bytes the function throws a
  `std::ios_base::failure`.
* [`leads_readTxs`](ReadTxs.lean), [`leads_readTx`](ReadTx.lean): the same for the list of
  transactions and for one transaction, with and without witness data.
* [`leads_takeTx`](TakeTx.lean): the constructor of a transaction stores the double SHA-256 of
  the two encodings.
* [`exists_readBlock`](Model/RunsReadBlock.lean), [`runs_readBlock`](Model/RunsReadBlock.lean):
  one memory, one library and one allocator meet all assumptions of the theorem, for every message
  of up to 4,000,000 bytes.

What the theorem assumes:

* contracts for `memcpy`, `memmove`, `memset`, the allocator, the hasher and the three functions
  that build an exception. The search for the handler of an exception is outside the proof.
* a message of at most 4,000,000 bytes, the limit of Core for a message from a peer.
* an allocator with enough room, and a heap in the lower half of the addresses.
* a new `CBlock` whose vector of transactions is empty.
* a caller that follows the calling convention. The direction flag is clear, and the guard of the
  stack is 40 bytes behind the thread base.

Why it matters: the block rules are statements about blocks as values. A node sees bytes. This
proof is the step from the bytes of a peer to the value that the block rules judge, now for the
processor that most nodes use.
