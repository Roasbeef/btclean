# btcd's block reader on RV64

The pinned RV64 binary of btcd turns the bytes of a `block` message into a `wire.MsgBlock` with
`MsgBlock.BtcDecode`. This directory proves that its machine code agrees with the decoder of the
specification, `Codec.decode (α := Block)`.

Checked claims:

* [`leads_blockDecode`](BlockDecode.lean): the function returns no error exactly if the bytes start
  with a block in which every transaction has inputs. Then this block is in memory, and the reader
  has the bytes behind it left.
* [`leads_validBlock`](ValidBlock.lean): the function returns no error for a block that passes
  `CheckBlock`.
* [`leads_txDecode`](TxDecode.lean): the same for one transaction, with and without witness data.
* [`leads_readHeader`](ReadHeader.lean), [`leads_readTxIn`](ReadTxIn.lean),
  [`leads_readTxOut`](ReadTxOut.lean), [`leads_readScript`](ReadScript.lean) and
  [`leads_readVarInt`](ReadVarInt.lean): the parts of the format.
* [`leads_alloc`](ArenaAlloc.lean), [`leads_rewind`](ArenaRewind.lean) and
  [`leads_release`](ArenaRelease.lean): the buffer that btcd shares between the scripts of a block.
  No script overlaps another one, and no chunk goes back to its pool twice.
* [`runs_blockDecode`](Model/Runs.lean), [`runs_block`](Model/Runs.lean): one program and one memory
  meet all assumptions of the theorem, for every input of up to 200 bytes.

What the theorem assumes:

* contracts for the Go runtime, `fmt.Sprintf`, the pools of the package `sync` and the channels.
  [`ScriptPools`](ScriptPools.lean) and [`DecodeLibrary`](DecodeLibrary.lean) state the new ones.
* a reader that is a `*bytes.Buffer` with at most 4,000,000 bytes, and the witness encoding.
* a heap with enough room. [`blockCost`](BlockDecode.lean) gives the number of bytes.
* the global variables of the package `wire` have the values from the start of the program.

Where btcd differs from Core: the bytes of a transaction without inputs start with a zero count.
btcd takes this zero for the marker of the witness encoding and returns an error. Core reads the
transaction if it has no outputs either, and rejects the block later in `CheckTransaction`. The
block rules reject such a block, so the difference changes no verdict.
[`leads_validBlock`](ValidBlock.lean) proves that btcd reads every block that passes `CheckBlock`.

Why it matters: the block rules are statements about blocks as values. A node sees bytes. This
proof is the step from the bytes of a peer to the value that the block rules judge.
