# Proving btcd's SHRINCS package against the Lean spec

btcd PR 2707 adds `shrincs`, a Go implementation of the SHRINCS hash-based
signature scheme (Roasbeef/btcd branch `shrincs`, commit
`d9681dc004b46e1e959136a6adc5630b62b5000f`). The Lean spec is
[`BtcLean/Crypto/Shrincs`](../../../BtcLean/Crypto/Shrincs). This directory
proves, with Goose and Perennial, that pieces of the Go package compute what
the spec computes, bottom-up to the exported `GenerateKey`, `Sign` and
`Verify`.

## Snapshot

[`generate_shrincs.py`](../generate_shrincs.py) translates the package at the
pinned commit with the pinned Goose (Perennial
`4b18a8f4bb14e57a2eec31007f881afa45711f2e`, Go 1.26.11, `-tags purego`) and
writes [`ShrincsGoose/`](../ShrincsGoose). Without `--write` it regenerates
into a temporary directory and compares;
`check.sh <perennial> <btcd> <btcd-shrincs>` runs it alongside the other
replays, where the third argument is a checkout of the btcd branch `shrincs`.
Goose translates every declaration of the
package's `purego` build except two statements it refuses at this commit:
`roots[j] = rows[0][0]` in `newBalancedCache` and `sk.pub.sfRoot = c.root` in
`generateKey`. The generator expects exactly those refusals (`REFUSED`) and
drops the two bodies. `prfMsgSL` and `prfMsgSF` call `crypto/hmac`, which
[`generate_hmac.py`](../generate_hmac.py) translates on the path
`hmac.New(sha256.New, key)` takes
([`HmacGoose.lean`](../Txscript/Crypto/Hash/HmacGoose.lean)). The generator
drops the package initialiser and the package `Assumptions` class, which name
`crypto/hmac`'s own initialiser and `Assumptions`
([`Dropped.txt`](../ShrincsGoose/Dropped.txt)). The package's `init`, which
fills `chainEnds`, is translated, but the dropped initialiser is what runs
it, so the WOTS key recovery and everything above it take the filled
`chainEnds` as a precondition, `chainEndsState` (see [Not proved
yet](#not-proved-yet)).

## Assumptions

Every theorem takes the hypothesis `K : ShrincsCode`
([Code.lean](Code.lean)). Its fields say which code runs, not what it
computes: each package function the proofs call unfolds to Goose's
translation of its body (`FuncUnfold`), the package types satisfy their
snapshot `TypeAssumptions`, and the package variable `binary.BigEndian` has
a non-null address. They replace the dropped package `Assumptions` class.
The theorems through the WOTS-TW indexes rest on nothing else. The hasher
theorems below also take the Script proofs' SHA-256 hypotheses
(`Sha256Code`, `GenericSha256Executed`, `RecordApprovedSpec`; see
[the Script crypto README](../Txscript/Crypto/README.md)) and
`UnmarshalContract`, a contract on `(*sha256.Digest).UnmarshalBinary`,
which [Sha256Marshal.lean](Sha256Marshal.lean) proves for the concrete
relation `marshaledSha256` under `Sha256MarshalCode`. From the WOTS public
keys on, the theorems also take up to three hypotheses about Go steps the
pinned Perennial semantics leaves open (`SliceU32Semantics`,
`SliceToNodeContract`, `ArrayEqSemantics`); they do not follow from
`go.Semantics` but are consistent with it, as [Consistency of the semantics
hypotheses](#consistency-of-the-semantics-hypotheses) states exactly. They
also take up to three contracts for Go conversions that have no Perennial
step: `SliceToNodePtrContract` for `(*node)(s)`, and `SliceToBytesContract
560` and `SliceToBytesContract 512` for `[n]byte(s)`
([GoSemantics.lean](GoSemantics.lean)). These are Go's documented behavior
but have no consistency proof yet. Their preconditions also hold
`chainEndsState`, the package variable `chainEnds` as the unproved package
initialiser leaves it.

[Audit.lean](Audit.lean), when it builds (see Not proved yet), checks that
every theorem below depends only on
`propext`, `Classical.choice` and `Quot.sound`, plus the natively checked
`bv_decide` certificate that `Hasher.lean`'s `andNot63` records.

## Big-endian encoding

[StdBigEndian.lean](StdBigEndian.lean) proves `binary.BigEndian`'s value
methods from Perennial's translation of `encoding/binary`, in the style of
the Script proofs' `LittleEndian` file, and states them with the spec's
`toBytesBE` and `fromBytesBE`. [Std.lean](Std.lean) cuts a window `a[lo:hi]`
out of an array points-to, as the slice Go's `a[lo:hi]` builds.

Checked claims:
- `wpPutUint16`, `wpPutUint32`, `wpPutUint64`: each overwrites the first 2,
  4 or 8 bytes of a slice with `toBytesBE` of the value.
- `wpUint16`, `wpUint32`, `wpUint64`: each returns `fromBytesBE` of the
  first bytes.
- `wpPutUint16At`, `wpPutUint32At`, `wpPutUint64At`: the same writes into a
  window of a byte array, stated on the array.
- `array_window`: an array splits into a window slice and a wand that puts
  new window contents back.

## Addresses

[Address.lean](Address.lean): for every Go input, each address constructor
returns the 22 bytes of `Address.toBytes` of the matching spec `Address`.
The only hypothesis is `ShrincsCode`.

Checked claims:
- `wpNewAddress`: `newAddress(h, i, t, w1, w2, w3)` returns
  `Address.pack h i t w1 w2 w3`.
- `wpWotsTWHashAddr`, `wpWotsTWPRFAddr`, `wpWotsTWPKAddr`, `wpXmssTreeAddr`,
  `wpForsTreeAddr`, `wpForsRootsAddr`, `wpForsPRFAddr`, `wpWotsCHashAddr`,
  `wpWotsCPRFAddr`, `wpWotsCPKAddr`, `wpWotsCGrindAddr`, `wpFxmssTreeAddr`:
  each returns `Address.toBytes` of its `Address` constructor.

Why it matters: every tweakable hash in SHRINCS is keyed by an address, so
the hash proofs above this layer reduce to the spec's `Address.toBytes`
without re-deriving the byte layout.

## `base2b`

[Base2b.lean](Base2b.lean): `base2b(x, b, out)` writes the spec's
`base2b x b len(out)` into `out`, for `1 ≤ b ≤ 32` (the Go doc comment's
`b <= 32`; the callers pass `wotsTWChainBits`, `wotsCChainBits` and
`sphxFORSHeight`, which are 4, 4 and 13) and fewer than `2 ^ 58`
digits. The proof matches Go's byte-at-a-time inner refill loop to the
spec's `ceilDiv (b - bits) 8`-byte refill, and shows that no Go word
operation wraps.

Checked claims:
- `wpBase2b`: the output slice holds `BtcLean.Shrincs.base2b x b len(out)`,
  each digit as a 32-bit word, and the input slice is given back.
- `refill_step`: one byte of Go's inner loop leaves the spec's pending
  refill, final byte position and final bit count unchanged.

Why it matters: `base2b` maps a message digest to WOTS-TW chain indexes and
to FORS leaf indexes, so every signature check above it reads its digits
through this triple.

## WOTS-TW message indexes

[WotsIndexes.lean](WotsIndexes.lean): `wotsTWIndexes(msg)` returns the
spec's `wotsTwMessageToIndexes` of the 16-byte message: 32 four-bit digits
from `base2b`, then the three four-bit digits of the checksum
`480 - sum`. The proof shows the Go checksum's 32-bit subtraction never
wraps, because each digit is below 16.

Checked claims:
- `wpWotsTWIndexes`: the returned 35-word array is
  `wotsTwMessageToIndexes msg`, each index as a 32-bit word, and the message
  array is given back.
- `checksum_step`: one step of the checksum loop does not wrap.

Why it matters: the WOTS-TW chain positions a verifier walks to are exactly
these indexes, so the WOTS-TW public-key recovery reads them through this
triple.

## The hasher: `finish`, `tweak`, `f`, `h2`, `prf`

[Hasher.lean](Hasher.lean): `(*hasher).finish(size)` restores the saved
SHA-256 state, absorbs the padded `buf[:size]` and returns the first 16
bytes of the chaining words, which `AppendBinary` serializes into `t.state`
after the magic. `Write` is the Script proofs' proved SHA-256 triple and
`AppendBinary` is the hypothesis `AppendContract`, so the result is BtcLean's
`Sha256.sha256`. The restore step is stated as the
hypothesis `UnmarshalContract`, which says that unmarshaling bytes `ms` with
`marshaled pre ms`, for a relation `marshaled`, into a SHA-256 digest returns
`nil` and leaves a digest that has absorbed `pre`; `unmarshalContract_of`
below proves it for `marshaledSha256`.

Checked claims:
- `wpFinish`: `finish(size)`, for `0 ≤ size ≤ 582`, returns the first 16
  bytes of `SHA-256(pre ++ buf[:size])` and changes no field of the hasher
  but `buf` past `size` and `state`; the digest is left in some state.
- `wpSumIntoWindow`: `h.Sum(a[lo:lo])` writes the 32-byte digest into
  `a[lo:lo+32]`.
- `wpTweak`: `tweak(adrs, m)`, for a message of at most 560 bytes, returns
  the first 16 bytes of `SHA-256(pre ++ adrs ++ m)`.
- `wpF`, `wpH2`, `wpPrf`: when the midstate holds `pk_seed ++ 0^48`,
  `f(adrs, m)` returns the spec's `hashF pkSeed adrs m`,
  `h2(adrs, left, right)` returns `hashH pkSeed adrs (left ++ right)` and
  `prf(adrs, skSeed)` returns `prf pkSeed skSeed adrs`.

Why it matters: FORS signing calls `f` for its leaves, the secret
derivations call `prf`, the XMSS and FXMSS climbs call `h2`, and `T_sl`,
`T_sf` and `T_k` call `tweak`, so the root triples above this layer reduce to
these. The WOTS chains and FORS verification instead run through the lanes
of [Compress.lean](Compress.lean), which reuse `finish`'s contracts.

## A hasher keyed to `pk_seed`

[HasherRep.lean](HasherRep.lean): `hasherRep marshaled t pkSeed` packs the
hasher's fields into one predicate: `t.w`, `t.restore` and `t.save` are one
SHA-256 digest in some state and `t.midstate` holds bytes `ms` with
`marshaled (pkSeed ++ 0^48) ms`. `HasherHyps` bundles the six hypotheses
every hash call needs: `ShrincsCode`, the two SHA-256 code facts, the
approved-record spec, `UnmarshalContract` and `AppendContract`. The callers above this layer then thread one predicate
through every hash call instead of four fields.

Checked claims:
- `wpTweakRep`, `wpFRep`, `wpPrfRep`, `wpH2Rep`: the triples of
  `Hasher.lean` restated over `hasherRep`, which each call gives back.

## `hGrind` and WOTS+C's `mapDigest`

[HGrind.lean](HGrind.lean): `hGrind(adrs, digest, counter)` lays out the
first 10 address bytes, the 32-byte digest, eight zero bytes and the
big-endian counter in `buf`, then calls `finish(52)`.
[WotsCMap.lean](WotsCMap.lean): `wotsCMapDigest` hashes the digest under the
leaf's grinding address, splits the result into 32 four-bit digits and sums
them in a `uint32`.

Checked claims:
- `wpHGrind`, `wpHGrindRep`: `hGrind` returns the spec's
  `hGrind pkSeed adrs digest counter`.
- `wpWotsCMapDigest`: `wotsCMapDigest` returns the spec's 32 digits and
  `true` exactly when they sum to 240; the 32-bit sum cannot wrap.
- `wotsCMapDigest_eq`: the spec's `wotsCMapDigest` is `some` of those digits
  in that case and `none` otherwise, so Go's `(idx, ok)` pair agrees with it.
- `wpCopyPrefixInto`, `wpClearWindow`, `wpPutUint16Tail`: `copy`, `clear` and
  `binary.BigEndian.PutUint16` on windows of a byte array.

Why it matters: WOTS+C verification starts from `mapDigest`; a digit or
verdict mismatch here would accept or reject different signatures than the
spec.

## WOTS chains

[Chains.lean](Chains.lean): `(*hasher).chains(adrs, x, from, to)`
(`lanes.go`) runs every chain of one WOTS key through the hasher's four
lanes. Chain `c` starts from `x[16c:16c+16]` at step `from[c]` and takes
`to[c] - from[c]` `hashF` steps, step `j` under the chain's hash address
with chain `c` and step `j`. A bucket sort queues the chains longest first;
up to four start with `lanes.set`; each round `compress`es the active lanes,
and every lane then either advances one step in place, or finishes, copies
its node back into `x` and starts the next queued chain in its slot or, with
the queue empty, takes the last active lane's slot. Under `-tags purego`,
`compress` is the portable loop of [Compress.lean](Compress.lean).

The loop invariants are stated over a pure model, `ChainsModel`: `cval` is a
chain's value after `s` steps, `xbytes` is the content of `x` in a given
state, and `SlotsOK` is the slot invariant, with one lemma per transition,
so the separation-logic proof only lines the Go state up with the model.

Beside `HasherHyps`, `wpChains` takes `SliceToNodePtrContract`
([GoSemantics.lean](GoSemantics.lean)): Go's `(*node)(x[16c:])` returns the
slice's pointer, a conversion the pinned Perennial semantics has no step
for. The `lane` struct's points-to instances come from the generated proof
file, under `ShrincsCode.lane_type`.

Checked claims:
- `wpChains`: for `k ≤ 35` 16-byte chunks and step slices with
  `from[c] ≤ to[c] ≤ 15`, `chains` leaves chunk `c` of `x` at
  `chainSteps (hashF pkSeed (adr c ·)) chunk from[c] (to[c] - from[c])`, and
  gives back the hasher, the address and both step slices.
- `compressOuts_slots`: after `compress`, lane `p`'s output is its chain one
  step further.
- `SlotsOK.fill`, `SlotsOK.advance`, `SlotsOK.restart`, `SlotsOK.swap`: the
  slot invariant across each transition.
- `xbytes_update`, `xbytes_chunk`: `x` changes only in a finished chain's
  chunk.
- `firsts_succ`, `nexts_succ`, `lastWith_some`, `lastWith_none`: the bucket
  sort's arrays after each chain.
- `chainSteps_succ` ([Hasher.lean](Hasher.lean)): one more chain step applies
  the step function at `start + k`.

Every chain ends at the spec's serial value, whatever order the scheduler
runs them in. [Lanes.lean](Lanes.lean)'s `schedule_eq_serial` shows the same
of an abstract scheduler; `wpChains` shows it of the Go code.

Why it matters: public-key recovery for both WOTS variants runs these chains
from the signature's nodes to the chain tips, and verification spends most
of its time here.

## WOTS public keys from signatures

[WotsPubKey.lean](WotsPubKey.lean): `wotsTWPubKeyFromSig` and
`wotsCPubKeyFromSig` copy the signature's chain nodes into a byte array with
`[n]byte(sig)` (560 bytes for WOTS-TW; for WOTS+C, the 512 bytes after the
two counter bytes), take each chain's start step from the message's indexes
or the counter's digits, run every chain to the end in `chainEnds` with
`chains`, and compress the tips with `tweak`.

The triples take three things beyond the hasher hypotheses:
- `SliceToBytesContract n` ([GoSemantics.lean](GoSemantics.lean)):
  converting an `n`-element byte slice to `[n]byte` returns the array of its
  bytes and leaves the slice as it was, Go's rule when the lengths match.
  Perennial has no step for a slice-to-array conversion.
- `SliceToNodePtrContract`, which `wpChains` takes.
- `chainEndsState`, in the precondition: `globalAddr chainEnds ↦□` 35
  fifteens, read-only. The package `init` fills `chainEnds` so, but the
  initialiser that runs it is dropped from the snapshot, so a caller that
  has run it supplies the fact.

The per-chain loops with `uint32` slice bounds are gone, so these triples no
longer take `SliceU32Semantics` or `SliceToNodeContract`.

Checked claims:
- `wpWotsTWCompress`, `wpWotsCCompress`: compressing the tips is `T_sl` and
  `T_sf`.
- `wpWotsTWPubKeyFromSig`: for a 560-byte signature, the result is the
  spec's `wotsTwPubkeyFromSig`.
- `wpWotsCPubKeyFromSig`: for a 514-byte signature, Go returns `(pk, true)`
  when the spec's `wotsCPubkeyFromSig` is `some pk` and `(node{}, false)`
  when it is `none`; the counter `uint16(sig[0])<<8 | uint16(sig[1])` is the
  spec's big-endian counter (`be16_toNat`, `wotsC_counter`).

Why it matters: XMSS and FXMSS root recovery start from these keys.

## XMSS and the hypertree

[Xmss.lean](Xmss.lean): `xmssRootFromSig` recovers the WOTS-TW key from the
first 560 bytes of a 704-byte layer signature and climbs the nine-level
authentication path in the rest with `h2`, putting the sibling on the left
when bit `k` of the keypair index is set.
[Hypertree.lean](Hypertree.lean): `hypertreeRoot` does this for each of the
five layers, carrying the root up and moving to the parent tree with
`leaf = uint32(tree & 511)` and `tree >>= 9`.

Checked claims:
- `wpXmssRootFromSig`: the result is the spec's `xmssPubkeyFromSig`.
- `wpHypertreeRoot`: for a 3520-byte signature, the result is the spec's
  `hypertreeVerifyLoop s pkSeed 0 5 msg tree leaf`, the root
  `hypertreeVerify` compares with the public key's.
- `merkleAuthRoot_succ`, `merkleAuthRoot_length`, `bit_u32`
  ([SliceFacts.lean](SliceFacts.lean)): one level of the climb, its node
  length, and Go's `(x >> k) & 1 == 1` on a `uint32`.

The sibling `node(auth[k*n:(k+1)*n])` uses two Go operations that have no
step in the pinned Perennial semantics, so these triples take them as
hypotheses (see [GoSemantics.lean](GoSemantics.lean)):
- `SliceU32Semantics`: a slice expression with `uint32` bounds, which Goose
  emits unconverted (it converts array indexes, not slice bounds), slices at
  the `int` of the same value. It is stated only for the unnamed shapes
  `[]elem` and `[n]elem`; a named type's slice step comes from Perennial's
  lift of the underlying type's.
- `SliceToNodeContract`: converting a 16-element byte slice to `node`
  returns the array of its bytes.

Both are Go's documented behavior. Neither follows from `go.Semantics`, but
both are consistent with it; see [Consistency of the semantics
hypotheses](#consistency-of-the-semantics-hypotheses). The triples also pass
the WOTS-TW recovery's `SliceToNodePtrContract`, `SliceToBytesContract 560`
and `chainEndsState` through.

## FXMSS

[Fxmss.lean](Fxmss.lean): `fxmssRootFromSig(index, height, sig, &digest)`
recovers the WOTS+C key from the first 514 bytes and climbs `255 - height`
levels with a `uint8` counter. Two pieces of Go arithmetic could part from
the spec here, and neither does: `height + level + 1` stays below 256 because
`level < 255 - height`, and `index >> level` is zero for `level ≥ 64` in Go
just as the natural-number shift of a 64-bit index is in the spec.

Checked claims:
- `wpFxmssRootFromSig`: for a signature of `514 + 16 * (255 - height)`
  bytes, Go returns `(root, true)` when `fxmssPubkeyFromSig` is `some root`
  and `(node{}, false)` when it is `none`.
- `shiftRight_u64`, `bit0_u64`: Go's `uint64` shift is the spec's for every
  shift count, and `x & 1 == 0` says `x` is even.

The length precondition is the caller's: `verifyStateful` checks it before
the call, as the spec's `shrincsVerify` does. The sibling
`node(auth[int(level)*n:][:n])` takes `SliceToNodeContract`, and the triple
passes the WOTS+C recovery's `SliceToNodePtrContract`, `SliceToBytesContract
512` and `chainEndsState` through. Its slice bounds are all `int`, so it does
not take `SliceU32Semantics`.

## FORS

[Fors.lean](Fors.lean): `forsPubKeyFromSig` splits the digest into ten
13-bit leaf indexes with `base2b` and climbs the ten trees four at a time
through the hasher's lanes. For each batch of up to four trees it sets one
F lane per tree to the revealed preimage under the address
`forsTree(layer, tree, keypair, 0, leaf)` and calls `compress`, then for
each of the thirteen levels sets one H lane per tree to the current node and
its sibling, in the order the leaf index's bit picks, and calls `compress`
again. The roots go into a 160-byte buffer that `tweak` compresses. The
`uint32` leaf index `i << 13 + idx[i]` stays below `2 ^ 17`, so it does not
wrap.

[ForsLanes.lean](ForsLanes.lean) gives the lane methods over
`hasherLanesRep`, which is `hasherRep` with the lanes' contents visible, and
`compressLane_hashH`, the two-node counterpart of `compressLane_hashF`.

The Go conversion `(*node)(sig[f*224:])` has no step in the pinned
Perennial semantics, so the triple takes the hypothesis
`SliceToNodePtrContract` ([GoSemantics.lean](GoSemantics.lean)): converting
a byte slice of at least 16 bytes to a `*node` returns the slice's pointer.
It also takes `SliceToNodeContract`.

Checked claims:
- `wpForsPubKeyFromSig`: for a 2240-byte signature and any digest slice,
  the result is the spec's `forsPubkeyFromSig`.
- `forsPubkeyFromSig_eq`, `slice_slice_spec`: the spec's key as `T_k` of
  the per-tree roots, and nested slices.
- `compressLane_hashH`: with the head `setPrefix` writes and the two-node
  tail `set` writes, a lane computes `hashH` of the lane's address and the
  two nodes.
- `wpSetPrefixRep`, `wpLanesSetNilRep`, `wpLanesSetRep`, `wpCompressRep`:
  the lane methods over `hasherLanesRep`; `hasherRep_lanes`,
  `hasherLanesRep_rep`, `hasherLanesRep_out` and `hasherLanesRep_len` move
  between the two predicates and read the lanes.
- `wpMinLaneCount`: Go's `min(4, 10 - 4k)` is the batch size.

## The message hashes and `digestMessage`

[MessageHash.lean](MessageHash.lean): `hMsgSL` and `hMsgSF` hash the
randomizer, the public seed, the root, the message and (for `hMsgSF`) the
leaf position with two fresh `sha256.New` digests, and `digestMessage` splits
the `hMsgSL` digest into the FORS digest, the tree index and the leaf index.
The message is a slice of byte slices, so the spec's message is their
concatenation. These triples use the Script proofs' SHA-256 triples and rest
on the same hypotheses (`Sha256Code`, `GenericSha256Executed`,
`RecordApprovedSpec`) and on `ShrincsCode`; they do not touch the saved
hasher state and do not use `UnmarshalContract`.

Checked claims:
- `wpWriteAll`: `writeAll(w, msgs)` appends every slice's bytes, in order, to
  the writer's state.
- `wpHMsgSL`: `hMsgSL(r, pk, root, msgs)` returns
  `hMsgSl r pk root msgs.flatten`.
- `wpLeafPosition`: `leafPosition(h, i)` returns `h ‖ i` as one and eight
  big-endian bytes.
- `wpHMsgSF`: `hMsgSF(r, pk, root, h, i, msgs)` returns
  `hMsgSf r pk root h i msgs.flatten`.
- `wpDigestMessage`: `digestMessage(r, pk, root, msgs)` returns
  `slhDsaDigestMessage r pk root msgs.flatten`: the first 17 bytes, the next
  five bytes as a big-endian number modulo `2^36`, and the next two modulo
  `2^9`.
- `hMsgSLContract_of`, `hMsgSFContract_of`, `digestMessageContract_of`: the
  three triples as propositions over every input, for callers that take them
  as hypotheses.

Why it matters: stateless verification derives the FORS digest and the
hypertree position from `digestMessage`, and stateful verification hashes the
message with `hMsgSF`, so both verification paths start from these triples.

## Saving and restoring the SHA-256 state

[Sha256Marshal.lean](Sha256Marshal.lean): Go's `(*sha256.Digest).MarshalBinary`
and `UnmarshalBinary`, proved from Goose's translation of
`crypto/internal/fips140/sha256` (`Txscript/Crypto/Hash/Sha256MarshalGoose.lean`,
regenerated by `generate_sha256_marshal.py`). `marshalDigest d` is the 108
bytes `MarshalBinary` writes; `marshaledSha256 pre ms` says `ms` is
`marshalDigest d` for a digest `d` that has absorbed `pre`. With that
relation `UnmarshalContract` is a theorem, so `wpFinish`, `wpTweak`, `wpF`,
`wpH2` and `wpPrf` hold under the code assumptions alone
(`ShrincsCode`, `Sha256MarshalCode` and the SHA-256 hypotheses).
`UnmarshalBinary` rejects a SHA-256 state when the receiver is a SHA-224
digest, so `UnmarshalContract` requires a SHA-256 receiver.

Checked claims:
- `wpMarshalBinary`, `wpAppendBinary`: on a SHA-256 digest `d`, each
  returns `marshalDigest d` and a `nil` error. When the destination has room
  for the 108 bytes, `AppendBinary` returns `b[0:len(b)+108]`, so the bytes
  land in `b`'s own array.
- `appendContract_of`: `AppendContract`, the hypothesis the hasher takes for
  `t.save.AppendBinary`.
- `wpUnmarshalBinary`: on the magic, eight words, 64 buffer bytes and a
  length, it returns `nil` and restores the words, buffer and length, with
  the buffered count the length modulo 64.
- `absorbed_restored`: the digest restored from `marshalDigest d` has
  absorbed what `d` had.
- `unmarshalContract_of`: `UnmarshalContract marshaledSha256`.

Why it matters: every tweakable hash restores the saved state first, so
this removes the one hypothesis about Go's SHA-256 that the hash triples
carried.

## `newHasher`

[NewHasher.lean](NewHasher.lean): `newHasher(pkSeed)` type-asserts one
SHA-256 digest to `BinaryUnmarshaler` and `BinaryAppender`, copies `pk_seed`
into `t.buf`, writes `pk_seed ‖ 0^48`, clears the seed and appends the
digest's state into `t.midstate[:0]`. The strengthened `wpAppendBinary`
shows that the append fills `t.midstate` itself, so the length and magic
checks pass and the `panic` branch is unreachable. A loop then reads the
eight chaining words into `t.chaining` with `binary.BigEndian.Uint32`; the
proof keeps `midstate` intact across it and leaves the words unspecified,
since only `compress4`, which `-tags purego` leaves out, reads them. It rests on
`ShrincsCode`, `Sha256MarshalCode` and the SHA-256 hypotheses.

Checked claims:
- `wpNewHasher`: `newHasher(pk)` returns `t` with
  `hasherRep marshaledSha256 t pkSeed`: `w`, `restore` and `save` are one
  SHA-256 digest and `midstate` holds the marshaled state of a digest that
  has absorbed `pk_seed ‖ 0^48`, the precondition the hash triples take.

## Four-lane chains (btcd PR 44)

[Lanes.lean](Lanes.lean): the proof side of Roasbeef/btcd PR 44, merged into
`shrincs` at 4f113e9, which hashes four WOTS chains at once with an assembly
`compress4`: SHA256H/H2/SU0/SU1 on arm64 and SHA-NI on amd64. The scheduler
here is a model of `chains`, and both kernels are the one hypothesis
`Compress4Contract`: four SHA-256 compressions from one
chaining state, over blocks that share their first 16 bytes, each keeping
the first 16 digest bytes. [The design note](../../../wiki/aarch64-sha2.md)
compares ways to discharge it and lists what an ISA-level proof owes beyond
it.

Checked claims:
- `compress4_hashF`: under `Compress4Contract`, from the `pk_seed` chaining
  words, with the first 16 bytes of a chain's address as the head and the
  tails `lanes.set` writes, the four outputs are the spec's `hashF` at the
  four lanes' addresses and nodes.
- `laneOut_seedState`: one lane from the `pk_seed` state on a padded 38-byte
  message is `hashF`.
- `laneTail_pack`, `laneTail_head`, `laneTail_length`: the shared head and a
  lane's tail are the address and node `hashF` hashes, for any address type
  and chain index below `2^16`, and a tail is 48 bytes.
- `steps_eq_chainSteps`: the scheduler's chain function is the spec's
  `chainSteps`.
- `schedule_eq_serial`: with at least one lane, distinct chains of positive
  length and enough rounds, the scheduler leaves every chain at its serial
  value and every other chain unchanged, for any order of the work list.

Why it matters: verification spends most of its time in WOTS chains, and this
fixes what the assembly must prove for the faster path to stay a `Verify`
the spec accepts.

## Lanes and the portable `compress`

[Compress.lean](Compress.lean): the Go side of the four lanes at the pinned
snapshot. `setPrefix` writes the shared 16-byte head from an address, `set`
writes one lane's 48-byte tail, and `(*hasher).compress(count)` compresses
the first `count` lanes into the `out` nodes. Under `-tags purego`
`haveCompress4` is false, so `compress` runs its portable loop: per lane it
copies the head and tail into `t.buf`, restores the `pk_seed` midstate,
writes the 64-byte block and reads the chaining words back with
`AppendBinary`. It rests on the same `UnmarshalContract` and
`AppendContract` as `finish`.

Checked claims:
- `wpSetPrefix`: `setPrefix(adrs)` sets the head to the address's first 16
  bytes.
- `wpLanesSetNil`, `wpLanesSet`: `set(i, c, j, left, right)` sets tail `i`
  to the two big-endian words, the node or nodes and the SHA-256 padding;
  with `right` nil that is `laneTail c j x`.
- `wpCompress`: `compress(count)` sets output `k < count` to the first 16
  digest bytes of the chaining words after compressing
  `pre ++ head ++ tail k`, and leaves the other outputs alone.
- `compressLane_seedState`, `compressLane_hashF`: with `pre = pk_seed ‖
  0^48`, a lane's output is `laneOut` from the `pk_seed` chaining words, and
  with the head and tail `setPrefix` and `set` write it is the spec's
  `hashF`.

Why it matters: these are the calls the four-lane chain loop makes, so the
portable build's lanes compute the same `hashF` that `Compress4Contract`
asks of the assembly kernels.

## Verification

[VerifyParts.lean](VerifyParts.lean) proves the small pieces both paths use:
`contextPrefix(ctx)` is `[0, len(ctx)]` (`wpContextPrefix`),
`leafIndexSize(depth)` is `(min(depth, 64) + 7) / 8` (`wpLeafIndexSize`), and
the four slices `[contextPrefix(ctx), ctx, root[:], msg]` concatenate to the
spec's bound message `contextPrefix ctx ‖ root ‖ msg` (`boundMessage_eq`). It
also states a third semantics hypothesis:
- `ArrayEqSemantics`: `==` on two `[16]byte` values is their equality.
  Perennial's array semantics has a `CheckComparable` step for arrays but no
  `GoEquals` step, so the final comparison of a recovered root with the
  public key's cannot be evaluated without it. Like `SliceU32Semantics` and
  `SliceToNodeContract`, it is Go's documented behavior, is stated for an unnamed type only, and is
  consistent with `go.Semantics` in the sense of the next section.

[VerifyStateless.lean](VerifyStateless.lean): `verifyStateless` checks for
5776 bytes, splits off `R`, the FORS part and the hypertree part, derives
the FORS digest and indexes with `digestMessage`, recovers the FORS key and
the hypertree root and compares the root with `pk.slRoot`.

[VerifyStateful.lean](VerifyStateful.lean): `verifyStateful` checks the
length against 548 and 4619, reads the height from byte 0, computes the
`uint8` depth `255 - height`, reads `R` and copies the `leafIndexSize` index
bytes into the low end of a zeroed `[8]byte` that `BigEndian.Uint64`
decodes, rejects `index >> depth != 0` when `depth < 64`, checks the FXMSS
part's length `514 + 16 * depth`, hashes the bound message with `hMsgSF` and
compares the recovered FXMSS root with `pk.sfRoot`. Each Go step agrees with
the spec: `255 - height` cannot wrap, the zero padding does not change the
big-endian value and the index is below `2 ^ 64`, `index >> depth == 0` is
`index < 2 ^ depth` for a depth below 64, and the length arithmetic on `int`
stays far below `2 ^ 63`.

[Verify.lean](Verify.lean): `Verify` returns `false` for an empty signature
or a context longer than 255 bytes, passes `sig[1:]` to `verifyStateless`
when `sig[0] == 255` and the whole signature to `verifyStateful` otherwise.

Checked claims:
- `wpVerifyStateless`: `verifyStateless(msg, sig, ctx, pk)` returns
  `slhDsaVerify (sfRoot ++ msg) sig ctx pkSeed slRoot` for every signature
  slice.
- `wpVerifyStateful`: `verifyStateful(msg, sig, ctx, pk)` returns
  `shrincsVerifyStateful msg sig ctx pkSeed slRoot sfRoot` at the height in
  `sig[0]`, for every signature slice.
- `wpVerify`: `Verify(msg, sig, ctx, pk)` returns `shrincsVerify msg sig ctx
  (pkSeed ++ slRoot ++ sfRoot)` for every message, signature and context
  slice and every key whose three fields hold 16 bytes each.
- `wpVerify_of`: the same with `UnmarshalContract` discharged by
  `unmarshalContract_of`; it rests on `ShrincsCode`, `Sha256MarshalCode`, the
  Script proofs' SHA-256 hypotheses, the three semantics hypotheses
  `SliceU32Semantics`, `SliceToNodeContract` and `ArrayEqSemantics`, and the
  three conversion contracts `SliceToNodePtrContract`,
  `SliceToBytesContract 560` and `SliceToBytesContract 512`.
  `verifyStateless` needs all but `SliceToBytesContract 512`;
  `verifyStateful` needs neither `SliceU32Semantics` nor
  `SliceToBytesContract 560`.
- `slhDsaVerify_eq`, `shrincsVerifyStateful_eq`, `shrincsVerify_publicKeyOf`:
  the spec functions unfolded into the order Go checks them.

These triples are partial correctness: they say what `Verify` returns if it
returns, not that it terminates. A nil `pk` is outside them, since the
precondition owns `pk`'s fields and Go panics on a nil key. The precondition
also includes `sha256Pkg`, the initialised `crypto/sha256` package, and
`chainEndsState`, the package variable `chainEnds` as the package's `init`
fills it.

The message, context and public key are held at one fraction `dq` in these
triples, because `hMsgSL` and `hMsgSF` read the four message slices at one
fraction; the signature has its own. This is a choice of ownership in the
statement, not a restriction on the inputs' values.

Why it matters: the Go verifier that btcd would run accepts exactly the
signatures the Lean spec accepts, under the stated code, semantics and
conversion hypotheses and the filled `chainEnds`, with no restriction on the
signature, message or context bytes.

## Consistency of the semantics hypotheses

Perennial states `go.Semantics` over an abstract step relation, a field of
the Go local context, and ships no instance of it. So the three semantics
hypotheses cannot be derived from it, and the strongest available statement
is relative consistency: from any model of `go.Semantics` and the code
assumptions with an idempotent underlying-type function, a model of
`go.Semantics`, the code assumptions and the three hypotheses can be built.

[SemanticsModel.lean](SemanticsModel.lean) builds that model. `extend L conv`
keeps `L`'s type functions and adds four kinds of step: slicing a type whose
underlying type is `[]elem` or `[n]elem` with `uint32` bounds, `==` at a type
whose underlying type is `[16]byte`, and converting a slice from a type whose
underlying type is `[]byte` to one whose underlying type is `[16]byte`, which
steps to `conv s`. Everywhere else the step relation is `L`'s. Every field of
`go.Semantics` is carried over from `L`: a rule at a point with no added step
by the agreement of the two step relations there, and the three rules that
lift a named type's step from its underlying type by hand. The procedure that
carries the fields over emits a proof term that the kernel checks, and fails
the build on any field it cannot carry, so a new Perennial rule that reaches
an added step is caught.

[SemanticsConsistent.lean](SemanticsConsistent.lean) uses it with `conv :=
nodeOfSlice`, Go's conversion (a panic below 16 elements, otherwise a load of
the `[16]byte` at the slice's base pointer). In it,
`SliceToNodeContract` is proved as a triple from that step instead of being
assumed. The code assumptions are carried over by the same procedure, field
by field, so every field of `ShrincsCode` (the signing fields included) and of
`HmacCode` (with the `crypto.internal.fips140only.Assumptions` bundle it holds)
is covered, and a field it cannot carry fails the build.
[SemanticsGuard.lean](SemanticsGuard.lean), when it builds (see Not proved
yet), pins each hypothesis to its present
statement and checks that the model supplies every argument of `wpVerify_of`
and `wpGenerateKey_of` except `RecordApprovedSpec`, and every argument of
`wpSign_of` and of the composed `wpGenerateSignVerify` except
`RecordApprovedSpec` and `GodebugFips140NotOnly`. Each check
applies the headline to all of its arguments, each bound with its present type,
and ascribes the result an entailment. So a hypothesis added to any of the
three headlines, in any position, a widened `SliceU32Semantics`,
`ArrayEqSemantics`, `SliceToNodeContract` or code bundle, and an existing
hypothesis replaced by one of a different type (a data-side one such as
`hk` or `heS` included) each break the build.

Checked claims:
- `semanticsExtend`: if `L` satisfies `go.Semantics` and its underlying-type
  function is idempotent, `extend L conv` satisfies `go.Semantics`.
- `addedStep_det`, `isGoStepPureDet_of_addedStep`: the added steps are
  deterministic, and each is a deterministic pure step of the extended
  context.
- `semanticsHypotheses_consistent`: replacing only the local context of a
  ghost state that satisfies `go.Semantics` (with an idempotent
  underlying-type function) and the four code assumptions gives one where
  the step relation is unchanged outside the added steps, the code
  assumptions still hold, and `SliceU32Semantics`, `SliceToNodeContract` and
  `ArrayEqSemantics` hold. This covers `wpVerify_of` and `wpGenerateKey_of`.
- `signHypotheses_consistent`: the same, starting also from `HmacCode` and
  `PrfMsgCode`, and with both of them also holding in the new ghost state.
  This covers `wpSign_of`.
- `hmacCode_extend`, `prfMsgCode_extend`: the HMAC and randomizer code
  assumptions carry over to the extended context.
- `sliceToNodeContract_of_step`: `SliceToNodeContract` holds in any context
  whose conversion from `[]byte` to `node` steps to `nodeOfSlice`.

What this does not cover: it assumes a model of `go.Semantics`, which
Perennial does not provide, and an idempotent underlying-type function, which
Go's is. Two non-code hypotheses stay outside it. `RecordApprovedSpec`, taken
by all three headlines, is a triple about the body of
`fips140.RecordApproved`, and a triple is not carried between contexts by the
field-by-field transport. `GodebugFips140NotOnly`, taken by `wpSign_of`, says
the opaque constant `crypto.fips140.godebugFips140` is not `only`; it does not
mention the local context, so it is the same proposition in both models, but
it is a fact about the process environment that no model of the step relation
supplies. The guards take both as hypotheses. The result covers the three
headlines `wpVerify_of`, `wpGenerateKey_of` and `wpSign_of`, and
`wpGenerateSignVerify`, whose hypotheses are their union; the guards check
those four. The intermediate theorems take subsets of the same hypotheses:
the key triples of [Keys.lean](Keys.lean) take `ShrincsCode` alone (its two
parser fields are carried over by the same transport), and `wpSign_parsed`
takes exactly the code and semantics hypotheses of `wpSign_of`, so
`signHypotheses_consistent` covers it, though no guard pins it.

The conversion contracts `wpVerify_of` takes since the d9681dc re-pin,
`SliceToNodePtrContract` and `SliceToBytesContract` at 560 and 512, are
outside this result: the extension adds no step for `(*node)(s)` or
`[n]byte(s)`. `SemanticsGuard.lean` still pins `wpVerify_of`'s older
statement, which it will have to drop or cover when signing builds again.

Why it matters: a contradictory hypothesis would make a headline vacuous.
This shows that the semantics hypotheses of the three headlines, together
with their code assumptions, hold in a model of Perennial's semantics
whenever there is a model of `go.Semantics` and the code assumptions with an
idempotent underlying-type function.

## `leafSelect`

[LeafSelect.lean](LeafSelect.lean): `s.leafSelect(ctr)` picks the stateful
leaf `(index, height)` that a `uint64` state counter signs with, or reports
that the counter is past the tree's last leaf. It reads `s.balanced()` and
`s.MaxStateCounter()`.

Checked claims:
- `wpLeafSelect`: `s.leafSelect(ctr)` returns
  `shrincsSfLeafSelect (shape ‖ depth) (some ctr)`, as the index, the height
  and whether the spec selects a leaf, for every `uint64` counter and every
  shape of 0 or 1.
- `leafSelect_go`: the spec's selection unfolded into the order Go computes
  it.
- `shrincsSfLeafSelect_lt`: a selected leaf's index fits in `uint64` and its
  height in `uint8`, so Go's result words hold it exactly.
- `wpBalanced`, `wpMaxStateCounter`: the two helpers `leafSelect` calls.

The shape must be 0 or 1. Go's `balanced()` treats every shape other than 1
as unbalanced, while the spec selects no leaf for an unknown shape; a
structure that passed `validate` has shape 0 or 1.

Why it matters: the stateful signer's choice of leaf is the spec's, so a
counter never maps to a leaf the spec would not sign with.

## Key generation

[WotsKeygen.lean](WotsKeygen.lean): `wotsTWPubKey` and `wotsCPubKey` derive
each chain's secret start with `prf`, run the chain through all 15 steps and
compress the tips. [TreeKeygen.lean](TreeKeygen.lean): `xmssNode` and
`fxmssNode` build tree nodes from those leaves by recursion.
[GenerateKey.lean](GenerateKey.lean): `GenerateKey(seed, s)` validates its
inputs, copies the seed's three 16-byte windows into the key and computes
the two roots.

Checked claims:
- `wpWotsTWPubKey`: the result is `wotsTwPubkeyGen sk pkSeed layer tree
  keypair`.
- `wpWotsCPubKey`: the result is `wotsCPubkeyGen sk pkSeed height index
  (shape = 1) depth`.
- `wpXmssNode`: the result is `xmssNode sk index height pkSeed layer tree`
  when the subtree's leaf indices fit in `uint32`.
- `wpFxmssNode`: the result is `fxmssNode sk index height pkSeed (shape = 1)
  depth` for a node in `FxmssNodeInRange` and a balanced depth of at most
  64, so the doubled `uint64` index never wraps.
- `wpValidate`: `s.validate()` returns nil exactly for shape 0, or shape 1
  with depth at most 64.
- `wpGenerateKey`: for a 48-byte seed, `GenerateKey` returns the
  `ErrInvalidStructure` value exactly when `shrincsKeygen seed (shape ‖
  depth)` fails, and otherwise a fresh private key holding the spec's secret
  and public key (`privateKeyOf seckey pubkey s`); for any other seed length
  it returns the `ErrInvalidSeedSize` value.
- `wpGenerateKey_of`: the same with `UnmarshalContract` discharged; it rests
  on `ShrincsCode`, `Sha256MarshalCode`, the Script proofs' SHA-256
  hypotheses and `SliceU32Semantics`.
- `shrincsKeygen_invalid`, `shrincsKeygen_valid`: the spec's two outcomes,
  unfolded.

These triples are partial correctness: they say what `GenerateKey` returns
if it returns, not that it terminates. Their precondition holds `sha256Pkg`,
the initialised `crypto/sha256` package, and the two error-global facts
`globalAddr ErrInvalidSeedSize ↦□ eSeed` and
`globalAddr ErrInvalidStructure ↦□ eS`.

The spec takes a seed of any length and slices it; Go rejects a seed that
is not 48 bytes, so that case is stated as Go's behavior, not as an
equality. The package initializer that sets the error globals is not
translated, so their values are parameters, and the structure error must be
non-nil, as `errors.New` guarantees.

Why it matters: a key btcd generates is the key the spec generates from the
same seed and structure, so the verifier proofs above apply to it.

## HMAC-SHA-256 and the message randomizers

[Hmac.lean](Hmac.lean) proves Goose's translation of Go's HMAC against
`BtcLean.HmacSha256.hmacSha256`, on the path `hmac.New(sha256.New, key)`,
`Write` and `Sum(nil)` takes, for keys of 14 to 64 bytes. A shorter key makes
`Sum` call `fips140.RecordNonApproved`, which has no translation, and a
longer one is hashed first, which the spec does not do; SHRINCS uses 16- and
64-byte keys. [PrfMsg.lean](PrfMsg.lean) uses it for `prfMsgSL` and
`prfMsgSF`. Beyond the SHA-256 hypotheses and `ShrincsCode`, these triples
take `HmacCode` (the HMAC functions unfold to their translations),
`PrfMsgCode` (the two randomizers do), and `GodebugFips140NotOnly` (the
`fips140` setting is not `only`, so `hmac.New` skips its FIPS 140-only
checks). Their precondition includes `fips140Pkg`, `crypto/fips140`'s
package state.

Checked claims:
- `toU8_hmacPad`, `hmacSha256_eq`: the pads Go builds are the spec's, and
  the outer hash of the outer pad followed by the inner hash is
  `hmacSha256`.
- `wpHmacNew`: `hmac.New(sha256.New, key)` returns an `*HMAC` whose pads
  hold the zero-padded key XORed with `0x36` and `0x5c` and whose inner
  digest has absorbed the inner pad (`hmacState hp key []`).
- `hmacWriteSpec`: `Write` appends to the message the HMAC has absorbed.
- `wpHmacSum`: `Sum(nil)` returns a fresh slice holding
  `hmacSha256 key msg`.
- `wpPrfMsgSL`: `prfMsgSL(skPRF, optRand, msgs)` returns
  `prfMsgSl sk optRand msgs.flatten`.
- `wpPrfMsgSF`: `prfMsgSF(skPRF, pkSeed, h, i, msgs)` returns
  `prfMsgSf sk pkSeed h i msgs.flatten`.

Why it matters: the signers derive their randomizers with these two
functions, so a signing proof starts from these triples.

## Signing: WOTS, the trees and FXMSS

[WotsSign.lean](WotsSign.lean), [TreeSign.lean](TreeSign.lean) and
[FxmssSign.lean](FxmssSign.lean) prove the signers below `Sign`. Each appends
its signature to a caller's slice, so each triple states that the slice
grows by the spec's signature.

Checked claims:
- `wpWotsTWSign`: `wotsTWSign` appends `wotsTwSign`.
- `wpWotsCGrind`: the WOTS+C grind returns the spec's counter and digits
  when `wotsCGrindToConstantSum` succeeds (`wpWotsCGrind_ok`) and reports
  exhaustion when it fails (`wpWotsCGrind_error`); `wotsCGrind_found` and
  `wotsCGrind_notFound` unfold the spec's search.
- `wpWotsCSign`: `wotsCSign` appends `wotsCSign` and returns nil, or returns
  `(nil, ErrGrindExhausted)` when the spec's grind fails.
- `wpXmssSign`, `wpHypertreeSign`: the XMSS and hypertree signers append
  `xmssSign` and `hypertreeSign`.
- `wpForsNode`, `wpForsSign`: a FORS node is the spec's `forsNode`, and the
  FORS signer appends `forsSign`.
- `wpFxmssSign`: the FXMSS signer appends `fxmssSign` for a leaf in
  `FxmssNodeInRange` and a balanced depth of at most 64, or returns the
  grind error; `fxmssSibling_inRange` keeps every sibling it computes in
  range.

Why it matters: these are the pieces both signing paths assemble, so `Sign`
is proved by composing them.

## Signing: the stateless and stateful paths

[SignStateless.lean](SignStateless.lean) and
[SignStateful.lean](SignStateful.lean) prove the two private signing paths.
A private key whose fields hold `skSeed`, `skPRF`, `pkSeed`, `slRoot`,
`sfRoot` and a structure is written `privateKeyMk`.

Checked claims:
- `wpSignStateless`: `signStateless(msg, ctx, auxRand)` returns `255 ‖
  slhDsaSign (sfRoot ‖ msg) ctx skSeed skPRF pkSeed slRoot aux`, where a nil
  `auxRand` is `none` and a pointer to 16 bytes `a` is `some a`
  (`auxRep`). It holds for every context length.
- `wpSignStateful`: `signStateful(msg, ctx, index, height)` returns
  `statefulSign`, the spec's stateful branch of `shrincsSign` at that leaf,
  or `(nil, ErrGrindExhausted)` when the WOTS+C grind fails. The leaf must
  be in `FxmssNodeInRange` and a balanced depth at most 64.

Both rest on `ShrincsCode`, `Sha256MarshalCode`, the SHA-256 hypotheses,
`SliceU32Semantics`, `PrfMsgCode`, `HmacCode` and `GodebugFips140NotOnly`;
the stateless path also takes `SliceToNodeContract`.

Why it matters: `Sign` only chooses between these two functions, so its
result is theirs.

## `Sign`

[Sign.lean](Sign.lean): `sk.Sign(msg, ctx, opts...)` rejects a context over
255 bytes, applies its options to a `signOptions` value, asks `leafSelect`
for a leaf when a state counter was given, and calls `signStateful` for a
selected leaf and `signStateless` otherwise.

An option is a Go closure, so the triple describes each one by a model: a
function on `(counter, randomness)` that the closure carries out
(`signOptionFn`). `WithStateCounter(c)` sets the counter to `some c` and
`WithAuxRand(r)` sets the randomness to `some r`; the options passed to
`Sign` produce `applyOpts`, their models applied in order from `(none,
none)`. The spec's `stateCtr` is the Go counter as a natural number, and its
`optRand` is the auxiliary randomness. A caller-supplied `SignOption` is
covered only if it satisfies `signOptionFn f g` for some model `g`; the two
constructors are proved to.

Checked claims:
- `wpWithStateCounter`, `wpWithAuxRand`: the two option constructors return
  closures with the models above.
- `leafSelect_inRange`: a leaf the spec's `shrincsSfLeafSelect` selects for a
  valid structure is in `FxmssNodeInRange`, so `signStateful`'s triple
  applies.
- `shrincsSign_eq`: on a secret key laid out from 16-byte fields and a valid
  structure, `shrincsSign` is the stateless signature when no leaf is
  selected and `statefulSign` otherwise.
- `wpSign`: for a private key `privateKeyMk` with 16-byte fields and a valid
  structure, `Sign` returns `(nil, ErrContextTooLong)` for a context over
  255 bytes, and otherwise the spec's `shrincsSign` on the secret key `skSeed
  ‖ skPRF ‖ pkSeed ‖ slRoot ‖ shape ‖ depth ‖ sfRoot` with the options'
  counter and randomness: the signature with a nil error, or `(nil,
  ErrGrindExhausted)` when the spec fails.
- `wpSign_of`: the same for the key `GenerateKey` returns
  (`privateKeyOf seckey pubkey st` for a 48-byte seed), stated on the spec's
  `seckey` itself, with `UnmarshalContract` discharged; `shrincsKeygen_ok`
  recovers the key's layout from the spec's `shrincsKeygen`. It is partial
  correctness. Its precondition holds `sha256Pkg` and `fips140Pkg`, and its
  hypotheses include `GodebugFips140NotOnly`, `HmacCode` and `PrfMsgCode`
  besides `ShrincsCode`, `Sha256MarshalCode`, the SHA-256 hypotheses,
  `SliceU32Semantics` and `SliceToNodeContract`.
- `shrincsVerify_goSign`: the spec accepts the signature `wpSign_of`
  describes. If the spec's `shrincsSign` returns a signature for such a key
  and a context of at most 255 bytes, `shrincsVerify` accepts it under the
  public key the Go key holds, which is what `wpVerify_of` says `Verify`
  returns. It is a statement about the spec's values only.

The triple is partial correctness. A counter that selects no leaf makes
both Go and the spec sign statelessly. The package initializer is not
translated, so the two error globals are parameters, and
`ErrGrindExhausted` must be non-nil. The differences from the spec are
listed in [Where Go and the spec differ](#where-go-and-the-spec-differ).

Why it matters: a btcd signature is the spec's signature. Composing the
three triples `wpGenerateKey_of`, `wpSign_of` and `wpVerify_of` with
`shrincsVerify_goSign` shows that a signature btcd produces under a key it
generated is one btcd's verifier accepts; `wpGenerateSignVerify` below states
this as one theorem.

## Keys: getters, serialization and parsing

[Keys.lean](Keys.lean): the getters `PubKey` and `Structure`, the two
`Serialize` methods and the two parsers. A serialized public key is the 48
bytes `pkSeed ‖ slRoot ‖ sfRoot` that `shrincsVerify` takes, and a serialized
private key is the 82 bytes `skSeed ‖ skPRF ‖ pkSeed ‖ slRoot ‖ shape ‖ depth ‖
sfRoot` of the spec's secret key. `parsedPublicKey bs` and
`parsedPrivateKey bs` are the keys whose fields hold the byte windows of `bs`
(the structure is bytes 64 and 65, `parsedStructure bs`), and the public key
of `privateKeyOf seckey pubkey st` is `parsedPublicKey pubkey`. Every triple
here rests on `ShrincsCode` alone, except `wpSign_parsed`, which takes the
hypotheses of `wpSign_of`.

Checked claims:
- `wpPubKey`, `wpStructure`: `sk.PubKey()` returns a pointer to a fresh copy
  of the public key the private key holds, and `sk.Structure()` returns its
  structure.
- `wpPublicKeySerialize`, `wpPrivateKeySerialize`: `Serialize` returns a fresh
  slice holding the 48-byte and the 82-byte layouts above.
- `wpPublicKeySerialize_bytes`, `wpPrivateKeySerialize_of`: the public key
  `parsedPublicKey bs` of a 48-byte `bs` serializes to `bs`, and the private
  key `GenerateKey` returns serializes to the spec's `seckey`.
- `wpParsePublicKey`: `ParsePublicKey(b)` returns `(nil, ErrInvalidKeySize)`
  unless `b` holds 48 bytes, and otherwise a fresh `parsedPublicKey b` with a
  nil error.
- `wpParsePrivateKey`: `ParsePrivateKey(b)` returns `(nil,
  ErrInvalidKeySize)` unless `b` holds 82 bytes, `(nil, ErrInvalidStructure)`
  when bytes 64 and 65 are not shape 0 or shape 1 with depth at most 64, and
  otherwise a fresh `parsedPrivateKey b` with a nil error.
- `parsedPublicKey_append`, `parsedPrivateKey_append`, `parsedPublicKey_bytes`:
  parsing the bytes `Serialize` writes gives the key's fields back, and the
  fields of a parsed 48-byte key join to the bytes.
- `wpParsePublicKey_serialize`, `wpParsePrivateKey_serialize`: the programs
  `ParsePublicKey(pk.Serialize())` and, for a valid structure,
  `ParsePrivateKey(sk.Serialize())` return a fresh key equal to the original
  with a nil error.
- `parsedPrivateKey_wellFormed`: an 82-byte string parses to a key with five
  16-byte fields that joins back, with the structure bytes, to the string, so
  a key `ParsePrivateKey` returns meets `wpSign`'s precondition.
- `wpSign_parsed`: `Sign` with `parsedPrivateKey bs`, for valid structure
  bytes, returns the spec's `shrincsSign m c bs`.
- `structure_fields`, `slice_append_slice`, `slice_two`, `split48`, `split82`,
  `slice16_length`, `privateKeyOf_pub`: the supporting points-to split and
  byte-window lemmas.

Like the other triples, these take the error globals' values as parameters
(`ErrInvalidKeySize`'s `eKey`, and a non-nil `ErrInvalidStructure` value for
`ParsePrivateKey`, which tests `err != nil`).

Why it matters: a key btcd writes out and reads back is the same key, and a
key read from bytes signs as the spec signs with those bytes, so the signing
and verification triples apply to keys that pass through storage.

## Generate, sign, verify

[SignVerify.lean](SignVerify.lean): one statement for the calls a user makes
in order. It composes the triples in the logic, the postcondition of each call
holding the weakest precondition of the next, rather than as one Goose
program.

Checked claims:
- `wpGenerateSignVerify`: for a 48-byte seed, a valid structure and a context
  of at most 255 bytes, `GenerateKey(seed, st)` returns a key `sk` with a nil
  error; `sk.Sign(msg, ctx, opts...)` returns `(sig, e)`; and if `e` is nil,
  `sk.PubKey()` returns a key `pk` for which `Verify(msg, sig, ctx, pk)`
  returns `true`.

Its code and semantics hypotheses are exactly the union of those of
`wpGenerateKey_of`, `wpSign_of` and `wpVerify_of`, with the error-global
values `eSeed`, `eS`, `eCtx` and `eG` as parameters and `eS`, `eG` non-nil. The
valid structure replaces `wpSign_of`'s `shrincsKeygen` success hypothesis,
and the context bound is the one `shrincsVerify_goSign` needs. The message and
context are owned in full so that `Sign` and `Verify` can each take them.

Why it matters: it states, as one theorem about btcd's code, that a
signature btcd makes under a key it generated is one its verifier accepts.

## Where Go and the spec differ

Each difference below is stated in the triples as Go's behavior, or
excluded by a precondition.

- Seed length. `GenerateKey` rejects a seed that is not 48 bytes with
  `ErrInvalidSeedSize`. The spec's `shrincsKeygen` takes a seed of any length
  and slices it.
- Context length. `Sign` returns `ErrContextTooLong` and `Verify` returns
  `false` for a context over 255 bytes. The spec has no such check and writes
  the length into one byte.
- Structure validation in `Sign`. `Sign` does not call `validate`, so its
  triple requires a valid structure, which `GenerateKey` and
  `ParsePrivateKey` establish. The spec's `shrincsSign` rejects an invalid
  structure.
- `leafSelect` shapes. Go's `balanced()` treats every shape other than 1 as
  unbalanced, while the spec selects no leaf for an unknown shape. The two
  differ only on shapes above 1, which `validate` excludes.
- Key lengths. `ParsePublicKey` and `ParsePrivateKey` reject bytes that are
  not 48 and 82 long with `ErrInvalidKeySize`. The spec has no parser; it
  takes the byte strings as they are.
- Parsed secret keys. `ParsePrivateKey` does not recompute `slRoot`, `sfRoot`
  or `pkSeed` from the seeds; it returns whatever key the 82 bytes hold, so
  `wpSign_parsed` states `Sign`'s result as `shrincsSign` on those bytes, not
  as the signature of a generated key.
- HMAC key length. The HMAC triples cover keys of 14 to 64 bytes. A shorter
  key makes `Sum` call `fips140.RecordNonApproved`, which has no translation,
  and a longer key is hashed first, which the spec does not do. SHRINCS uses
  16- and 64-byte keys.

## Not proved yet

- The package initializer is not translated (issue #54), so the error
  globals' values are parameters of the triples rather than proved facts, and the triples
  that test an error against nil take it to be non-nil. Goose's
  `initialize'` for the package allocates the five error globals, runs the
  initializers of `crypto/hmac`, `crypto/sha256`, `encoding`,
  `encoding/binary`, `hash`, `errors` and `math`, and then stores
  `errors.New(...)` into `ErrInvalidStructure`, `ErrInvalidSeedSize`,
  `ErrInvalidKeySize`, `ErrContextTooLong` and `ErrGrindExhausted`; it is
  dropped because it calls `crypto/hmac`'s initializer. A generator-written
  store function for the five globals, in the manner of
  `spendPathSchnorrInit` in `generate_secp.py`, would give their values as
  `errors.New` results, which Perennial proves non-nil (`IsPointerError`). It
  is not done here for two reasons. Its proof calls `errors.New`, whose
  Perennial proof takes the package class `errors.Assumptions`, a code bundle
  the consistency result does not yet carry over. And `generate_shrincs.py`
  regenerates with the pinned Go 1.26.11 toolchain, which was not installed
  where this work was done, so a changed snapshot could not be checked
  against the generator's output. The triples would still hold the globals' points-to in their
  preconditions; what the initializer proof would remove is the parameters
  and the non-nil hypotheses.
- `chainEnds` comes from the same dropped initializer. Goose translates the
  package's `init` (`init.«0».impl`), which fills `chainEnds` with 35
  fifteens, but nothing runs it without `initialize'`, so the triples from
  the WOTS key recovery up to `wpVerify_of` hold `chainEndsState` in their
  precondition instead of deriving it.
- `SliceToNodePtrContract` and `SliceToBytesContract` have no consistency
  proof (issue #65). Unlike `SliceToNodeContract`, they are not derived from a
  conversion step in the model of
  [Consistency of the semantics hypotheses](#consistency-of-the-semantics-hypotheses);
  extending `SemanticsModel.lean` with steps for `(*node)(s)` and `[n]byte(s)`
  would cover them.
- The composition `wpGenerateSignVerify` is a statement in the logic, not a
  triple for a translated Go function, and all triples are partial
  correctness.
- Signing and key generation do not build against the snapshot at
  `d9681dc` (issue #66). Verification does: `lake build Shrincs.Verify` succeeds, as do
  `Hmac`, `PrfMsg` and `SemanticsConsistent`. The first failure is
  [LeafSelect.lean](LeafSelect.lean): `Structure.balanced`,
  `Structure.leafSelect` and `Structure.MaxStateCounter` are gone, and leaf
  selection now lives on `Tree` (`Tree.Leaf`, `Tree.MaxStateCounter`). Every
  other signing and key-generation module imports it, so `WotsKeygen`,
  `TreeKeygen`, `GenerateKey`, `WotsSign`, `TreeSign`, `FxmssSign`,
  `SignStateless`, `SignStateful`, `Sign`, `Keys`, `SignVerify`,
  `SemanticsGuard`, `ClosedOwnershipAudit` and `Audit` are blocked behind it, and whatever breaks in
  them past that point is not yet known. Because `Audit` does not build, the
  axioms of the theorems this re-pin added were checked with
  `#print axioms` by hand; all are within `propext`, `Classical.choice`,
  `Quot.sound` and `andNot63`'s `bv_decide` certificate.
- The concurrent and cached paths the re-pinned package adds have no proofs:
  `parLeaves`, which builds leaves on goroutines; `nodeCache` and
  `balancedCache` (`cache.go`), whose constructor `newBalancedCache` Goose
  refuses; and `PrivateKey.topOnce`, a `sync.Once`. `generateKey`'s body is
  also refused, so key generation needs a btcd change (copying through a
  local) or a Goose fix before it can be proved. Issue #66 tracks these
  with the signing repair.
