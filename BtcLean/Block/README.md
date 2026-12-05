# BtcLean/Block

The block: its data model and codecs, the block hash, the merkle commitment
condition, and the chain type where a tip hash commits to the whole history.

## The data model and codecs

`BlockHeader` and `Block` complete the syntactic hierarchy: every byte of a
block is parsed by a verified codec, from CompactSize counts up through
transactions to the block itself. Both structures agree with the wire on
field order, so both codecs come by composition (`Codec.ofEquiv` over the
product codec) with no hand-written proofs — a header is its six fields in
wire order, and a block is its header followed by its CompactSize-counted
transactions.

Checked claims:

- `instCodecBlockHeader`: the header codec satisfies round-trip and
  canonicality, inherited field by field.
- `BlockHeader.encode_length`: every header encodes to exactly 80 bytes — the
  fixed proof-of-work preimage size.
- `instCodecBlock`: the block codec satisfies round-trip and canonicality.

`BlockHeader.lean` and `Block.lean` also contain their packed codec instances
and agreement proofs, in separate `BtcLean.Packed` sections. See the
[packed-codec overview](../Packed/README.md) for the executable transport
and its end-to-end claims.

The golden vectors decode the genesis block and block 170 (the first block with
a non-coinbase transaction) from real mainnet bytes, spot-check the headers and
coinbases, and re-encode byte-for-byte; block 170's embedded payment must
re-encode to exactly the standalone first-payment vector. A fixture check
(`lake test`) does the same for all 989,323 bytes of block 481824 — the SegWit
activation block, whose 1866 transactions mix both serialization eras in one
block — and requires its coinbase and the first SegWit spend to match the
standalone transaction vectors byte-for-byte. The block is public chain data,
so it is fetched by hash on first run and cached locally rather than
committed.

Why it matters: the block is the unit proof of work covers and fork choice
weighs. With its syntax verified end to end, the next layers — txid/merkle
commitments, header-hash targets, cumulative work — can be stated about a
structure whose byte-level meaning is already pinned down.

## The merkle commitment

`Block.merkleCommits` (`Commitment.lean`) ties a block's body to its header:
a canonical txid list whose merkle root is the header's. It is a consequence
of the consensus condition, not the condition itself. Core's
`CheckMerkleRoot` also rejects a block when its merkle computation finds an
equal adjacent pair at any level, which a canonical list can still have
(`[a, a]`); that rule is `Block.MerkleChecked` in
[`Consensus/BlockMerkle.lean`](../Consensus/README.md#the-merkle-rule), and
`Block.merkleCommits_of_merkleChecked` proves it implies `merkleCommits`. The
tree spec `merkleCommits` is stated over, and its binding theorems, live in
`../Crypto/` (see that README's `BtcLean.Merkle` section).

## The witness commitment

SegWit moves witness data outside the txid preimage, so the txid tree no
longer covers it; BIP141 restores the commitment through the coinbase.
`Block.witnessCommits` (`WitnessCommitment.lean`) is the condition: the
wtxids form a second merkle tree — the coinbase's leaf zeroed, since its own
witness sits beneath the commitment it carries — and the coinbase records
the double-SHA-256 of that root and the 32-byte witness reserved value (its
input's single witness item) in the last output opening `6a24aa21a9ed` with
32 bytes behind the header. The extracted values are typed `Bytes 32` — 32
raw bytes, with no hash semantics claimed — while the witness root and the
computed commitment are digests; `Hash256` being definitionally `Bytes 32`
makes the commitment preimage exactly a merkle node's, so the commitment
*is* `Merkle.combine`. Unlike the txid tree, no canonicality condition is needed:
the transaction count is already pinned by the txid tree, and between
equal-length lists the merkle root binds outright.

Checked claims:

- `witnessCommitment_binding`: equal commitments imply equal witness roots
  and equal reserved values — or the two root-and-reserved-value inputs
  collide under double-SHA-256;
  definitionally `Merkle.combine_binding`.
- `Block.witnessRoot_binding`: between blocks with equally many
  transactions, equal witness roots imply equal transactions beyond the
  coinbase, witnesses included — or a collision at a common witness-tree
  path or non-coinbase transaction index.
- `Block.witnessCommits_binding`: two blocks satisfying the condition that
  record the same commitment and have equally many transactions agree on
  every transaction beyond the coinbase — or a collision at the outer
  commitment, a common witness-tree path, or a common non-coinbase transaction
  index.
- Golden vectors: the SegWit activation coinbase's real commitment output
  and reserved value, the recognition rules (minimum length, exact header,
  trailing bytes, last-match-wins), and `witnessCommits` itself over all
  1866 transactions of block 481824 in the `lake test` fixture — which now
  authenticates every byte of the fixture download, up to double-SHA-256
  collisions.

Why it matters: the txid tree binds every transaction body and misses
exactly the witnesses; the witness tree binds every witness and misses
exactly the coinbase's own — the reserved value, which sits in the
commitment preimage. Together the two commitments make a block's header
(plus its coinbase) a binding commitment to every byte of the block, which
is what block validity will demand of witness-carrying blocks.

## Size and weight

`Weight.lean` measures a block the two ways Core does
([Bitcoin Core v28.0, `consensus/validation.h` lines
145–156](https://github.com/bitcoin/bitcoin/blob/v28.0/src/consensus/validation.h#L145-L156)):
`Block.strippedSize` is the length of the serialization without witness data
(the header, the CompactSize count, and each transaction's `TxBody`
encoding), `Block.size` is the length of the block codec's serialization,
and `Block.weight` is `3 · strippedSize + size`. Both serializations come
from the existing codecs; nothing is encoded by hand. The limits and the
rules that compare against them are in
[`Consensus/BlockStateless.lean`](../Consensus/README.md#block-size-coinbase-and-transaction-rules).

Checked claims:

- `Tx.encode_body_length_le`: a transaction's witness-free serialization is
  at most as long as its full serialization.
- `Block.strippedSize_eq` and `Block.size_eq`: each size is 80 header bytes,
  the CompactSize count, and the sum of the transactions' sizes.
- `Block.strippedSize_le_size`: the stripped size is at most the total size.
- `Block.length_le_strippedSize`: the stripped size is at least the number of
  transactions.
- Fixture (`lake test`): block 481824 has a stripped size of 988,519 bytes,
  a total size of 989,323 bytes (the fixture's byte count) and a weight of
  3,954,880, within the 4,000,000 limit.

Why it matters: the weight is the block's resource bound since SegWit, and
fork choice only weighs blocks that respect it. Defining it over the
verified codecs means the bound is stated about the same bytes the codecs
parse.

## Block hashes and the chain

`BlockHeader.hash` — the double-SHA-256 of a header's 80-byte encoding, the
same digest `prevBlockHash` links commit to and a proof-of-work target is
checked against (the target check is `PowParams.checkProofOfWork` in
`Consensus/Pow/CheckProofOfWork.lean`). Promoted from the
ad hoc expression the fixture tests computed inline, the same move `Tx.txid`
made for transactions.

On top of it, `Chain`: a structurally linked sequence of block headers,
tip-first (the newest header is the outermost constructor) and hash-anchored
at both ends — `Chain anchor tip` is a segment reaching from the block hash
`anchor` (exclusive) up to the tip hash `tip`, with the linkage carried by
the indices themselves: extending demands the rest's tip hash be the new
header's `prevBlockHash`. Carrying both endpoints in the type is what lets
segments compose (`Chain.append`, with the empty segment as identity) — the
algebra the block tree's branch paths will reuse — while the full Bitcoin
chain stays the plain genesis instantiation `Chain 0 tip` (the zero hash is
the genesis header's own `prevBlockHash`), not a special case. This is the
*linear* chain only: proof of work, cumulative work, and the block tree
(fork detection) are later leaves built on the same linkage relation.

Checked claims:

- `BlockHeader.hash_binding`: equal block hashes mean equal headers, or
  their two 80-byte encodings collide under double-SHA-256.
- `Chain.toList_append`: stacking chain segments concatenates their header
  lists — composition is compatible with the plain-list view.
- `Chain.isChain_toList`: a chain's list-of-headers view satisfies `IsChain`,
  the decidable linkage predicate over an anchor and a plain list, so real
  header lists can be checked directly, without constructing a `Chain` term
  (`Chain.tipHash_toList` recovers the tip index from the list).
- `Chain.tip_commits_prefix`: of two chains sharing a tip hash, the one with
  no more headers carries a prefix (tip-first) of the other's header list —
  or a collision between header encodings at the same depth from the tip,
  within the shorter chain. Nothing relates the anchors: a shorter chain
  anchored higher up the same history is exactly this prefix situation.
- `Chain.tip_commits`: two chains of equal length sharing a tip hash carry
  the same header list — or a collision between header encodings at the same
  depth from the tip. The tip hash commits to
  the entire history, proved in the same peel-and-recurse,
  collision-disjunct style as `Merkle.root_binding_of_length_eq`.
- Golden vector: block 1's raw 80 header bytes decode, re-encode, and hash
  to the well-known block 1 hash; the decoded header extends the decoded
  genesis header (`BlockHeader.Extends`); and the two headers form an
  `IsChain 0` chain — the genesis instantiation on real mainnet data.

Why it matters: fork choice compares branches, and a branch has to *be*
something before validity or cumulative work can be stated over it. This is
that structural layer — a tip hash commits to an entire history — and every
later layer (proof of work, the block tree, validity, fork choice) is a
refinement of this type, not a rewrite.
