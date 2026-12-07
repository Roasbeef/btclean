# Proving btcd's SHRINCS package against the Lean spec

btcd PR 2707 adds `shrincs`, a Go implementation of the SHRINCS hash-based
signature scheme (Roasbeef/btcd branch `shrincs`, commit
`fb1633bf72b1aa63337054b5d981214f05a3a090`). The Lean spec is
[`BtcLean/Crypto/Shrincs`](../../../BtcLean/Crypto/Shrincs). This directory
proves, with Goose and Perennial, that pieces of the Go package compute what
the spec computes, bottom-up toward `Verify`.

## Snapshot

[`generate_shrincs.py`](../generate_shrincs.py) translates the package at the
pinned commit with the pinned Goose (Perennial
`4b18a8f4bb14e57a2eec31007f881afa45711f2e`, Go 1.26.11, `-tags purego`) and
writes [`ShrincsGoose/`](../ShrincsGoose). Without `--write` it regenerates
into a temporary directory and compares; `check.sh <perennial> <btcd>` runs
it alongside the other replays. Goose translates every declaration of the
package. The generator drops the declarations that need `crypto/hmac`, which
has no translation here: `prfMsgSL`, `prfMsgSF`, the package initialiser and
the package `Assumptions` class ([`Dropped.txt`](../ShrincsGoose/Dropped.txt)).
None of them is on the verification path.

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
relation `marshaledSha256` under `Sha256MarshalCode`.

[Audit.lean](Audit.lean) checks that every theorem below depends only on
`propext`, `Classical.choice` and `Quot.sound`.

## Big-endian encoding

[StdBigEndian.lean](StdBigEndian.lean) proves `binary.BigEndian`'s value
methods from Perennial's translation of `encoding/binary`, in the style of
the Script proofs' `LittleEndian` file, and states them with the spec's
`toBytesBE` and `fromBytesBE`. [Std.lean](Std.lean) cuts a window `a[lo:hi]`
out of an array points-to, as the slice Go's `a[lo:hi]` builds.

Checked claims:
- `wpPutUint16`, `wpPutUint32`, `wpPutUint64`: each overwrites the first 2,
  4 or 8 bytes of a slice with `toBytesBE` of the value.
- `wpUint16`, `wpUint64`: each returns `fromBytesBE` of the first bytes.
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
SHA-256 state, absorbs `buf[:size]` and returns the first 16 bytes of the
digest. `Write` and `Sum` are the Script proofs' proved SHA-256 triples, so
the result is BtcLean's `Sha256.sha256`. The restore step is stated as the
hypothesis `UnmarshalContract`, which says that unmarshaling bytes `ms` with
`marshaled pre ms`, for a relation `marshaled`, into a SHA-256 digest returns
`nil` and leaves a digest that has absorbed `pre`; `unmarshalContract_of`
below proves it for `marshaledSha256`.

Checked claims:
- `wpFinish`: `finish(size)`, for `0 ≤ size ≤ 582`, returns the first 16
  bytes of `SHA-256(pre ++ buf[:size])`, leaves the digest having absorbed
  `pre ++ buf[:size]` and changes no field of the hasher but `sum`.
- `wpSumIntoArray`: `h.Sum(a[:0])` writes the 32-byte digest into `a`.
- `wpTweak`: `tweak(adrs, m)`, for a message of at most 560 bytes, returns
  the first 16 bytes of `SHA-256(pre ++ adrs ++ m)`.
- `wpF`, `wpH2`, `wpPrf`: when the midstate holds `pk_seed ++ 0^48`,
  `f(adrs, m)` returns the spec's `hashF pkSeed adrs m`,
  `h2(adrs, left, right)` returns `hashH pkSeed adrs (left ++ right)` and
  `prf(adrs, skSeed)` returns `prf pkSeed skSeed adrs`.

Why it matters: the WOTS chains, FORS leaves and secret derivations call
`f` and `prf`, the Merkle trees call `h2`, and `T_sl`, `T_sf` and `T_k` call `tweak`, so the chain and
root triples above this layer reduce to these.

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
  returns `marshalDigest d` and a `nil` error.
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

[NewHasher.lean](NewHasher.lean): `newHasher(pkSeed)` hashes
`pk_seed ‖ 0^48`, saves the SHA-256 state with
`h.(encoding.BinaryMarshaler).MarshalBinary()` and returns a hasher holding
the digest and the saved state. The type assertion always succeeds and
`MarshalBinary` returns a `nil` error, so the `panic` branch is unreachable.
It rests on `ShrincsCode`, `Sha256MarshalCode` and the SHA-256 hypotheses.

Checked claims:
- `wpNewHasher`: the returned hasher's `h` is a SHA-256 digest and its
  `midstate` holds `ms` with `marshaledSha256 (pk_seed ‖ 0^48) ms`, the
  precondition `wpFinish` and the hash triples above need, with
  `unmarshalContract_of` for their `UnmarshalContract`.

Why it matters: verification builds one hasher per public key, so the hash
triples apply to the hasher `Verify` actually uses.

## Not proved yet

The tweakable hash `hGrind`, WOTS+C's `mapDigest`, the WOTS-TW, WOTS+C,
XMSS, FXMSS, FORS and hypertree root computations, `verifyStateless`,
`verifyStateful` and `Verify` have no triples yet; nor do signing and key
generation.
