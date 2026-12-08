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
into a temporary directory and compares;
`check.sh <perennial> <btcd> <btcd-shrincs>` runs it alongside the other
replays, where the third argument is a checkout of the btcd branch `shrincs`.
Goose translates every declaration of the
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
relation `marshaledSha256` under `Sha256MarshalCode`. From the WOTS public
keys on, the theorems also take up to three hypotheses about Go steps the
pinned Perennial semantics leaves open (`SliceU32Semantics`,
`SliceToNodeContract`, `ArrayEqSemantics`); they do not follow from
`go.Semantics` but are consistent with it, as [Consistency of the semantics
hypotheses](#consistency-of-the-semantics-hypotheses) states exactly.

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

## A hasher keyed to `pk_seed`

[HasherRep.lean](HasherRep.lean): `hasherRep marshaled t pkSeed` packs the
hasher's fields into one predicate: `t.h` is a SHA-256 digest in some state
and `t.midstate` holds bytes `ms` with `marshaled (pkSeed ++ 0^48) ms`.
`HasherHyps` bundles the five hypotheses every hash call needs:
`ShrincsCode`, the two SHA-256 code facts, the approved-record spec and
`UnmarshalContract`. The callers above this layer then thread one predicate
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

[WotsChain.lean](WotsChain.lean): `wotsTWChain` and `wotsCChain` apply `f`
under the chain's hash address for each `uint32` step `j` from `start` up to
`stop`.

Checked claims:
- `wpWotsTWChain`: `wotsTWChain` returns the spec's `wotsTwChainIter`.
- `wpWotsCChain`: `wotsCChain` returns the spec's `wotsCChainIter`.
- `chainSteps_succ`: one more chain step applies the step function at
  `start + k`.

Both hold for every `start` and `stop`: when `start ≥ stop` the Go loop runs
no step and the spec's `stop - start` is zero.

Why it matters: public-key recovery for both WOTS variants runs these chains
from the signature's nodes to the chain tips.

## WOTS public keys from signatures

[WotsPubKey.lean](WotsPubKey.lean): `wotsTWPubKeyFromSig` and
`wotsCPubKeyFromSig` read each chain's start node out of the signature with
`node(sig[a:b])`, run the chain to its tip, copy the tips into a byte array
and compress them with `tweak`.

Two Go operations here have no step in the pinned Perennial semantics, so
these triples take them as hypotheses (see
[GoSemantics.lean](GoSemantics.lean)):
- `SliceU32Semantics`: a slice expression with `uint32` bounds, which Goose
  emits unconverted (it converts array indexes, not slice bounds), slices at
  the `int` of the same value. It is stated only for the unnamed shapes
  `[]elem` and `[n]elem`; a named type's slice step comes from Perennial's
  lift of the underlying type's.
- `SliceToNodeContract`: converting a 16-element byte slice to `node`
  returns the array of its bytes.

Both are Go's documented behavior. `SliceU32Semantics` is stated for unnamed
types only; `SliceToNodeContract` is a triple on a conversion Perennial gives
no step for. Neither follows from `go.Semantics`, but both are consistent
with it; see [Consistency of the semantics
hypotheses](#consistency-of-the-semantics-hypotheses).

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
- `merkleAuthRoot_succ`, `merkleAuthRoot_length`, `bit_u32`: one level of
  the climb, its node length, and Go's `(x >> k) & 1 == 1` on a `uint32`.

These take the same `SliceU32Semantics` and `SliceToNodeContract`
hypotheses as the WOTS key recovery.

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
the call, as the spec's `shrincsVerify` does.

## FORS

[Fors.lean](Fors.lean): `forsPubKeyFromSig` splits the digest into ten
13-bit leaf indexes with `base2b`, and for each tree hashes the revealed
preimage with `f`, climbs thirteen levels with `h2`, and copies the root
into a 160-byte buffer that `tweak` compresses. The `uint32` leaf index
`i << 13 + idx[i]` stays below `2 ^ 17`, so it does not wrap.

Checked claims:
- `wpForsPubKeyFromSig`: for a 2240-byte signature and any digest slice,
  the result is the spec's `forsPubkeyFromSig`.
- `forsPubkeyFromSig_eq`, `slice_slice_spec`: the spec's key as `T_k` of
  the per-tree roots, and nested slices.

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
  public key's cannot be evaluated without it. Like the two above, it is
  Go's documented behavior, is stated for an unnamed type only, and is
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
  Script proofs' SHA-256 hypotheses and the three semantics hypotheses
  `SliceU32Semantics`, `SliceToNodeContract` and `ArrayEqSemantics`.
- `slhDsaVerify_eq`, `shrincsVerifyStateful_eq`, `shrincsVerify_publicKeyOf`:
  the spec functions unfolded into the order Go checks them.

These triples are partial correctness: they say what `Verify` returns if it
returns, not that it terminates. A nil `pk` is outside them, since the
precondition owns `pk`'s fields and Go panics on a nil key. The precondition
also includes `sha256Pkg`, the initialised `crypto/sha256` package.

The message, context and public key are held at one fraction `dq` in these
triples, because `hMsgSL` and `hMsgSF` read the four message slices at one
fraction; the signature has its own. This is a choice of ownership in the
statement, not a restriction on the inputs' values.

Why it matters: the Go verifier that btcd would run accepts exactly the
signatures the Lean spec accepts, under the stated code and semantics
hypotheses, with no restriction on the signature, message or context bytes.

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
assumed. [SemanticsGuard.lean](SemanticsGuard.lean) pins each hypothesis to
its present statement and checks that the model supplies every argument of
`wpVerify_of` except `RecordApprovedSpec`, so widening a hypothesis breaks the
build.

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
  `ArrayEqSemantics` hold.
- `sliceToNodeContract_of_step`: `SliceToNodeContract` holds in any context
  whose conversion from `[]byte` to `node` steps to `nodeOfSlice`.

What this does not cover: it assumes a model of `go.Semantics`, which
Perennial does not provide, and an idempotent underlying-type function, which
Go's is. It says nothing about `RecordApprovedSpec`, the remaining non-code
hypothesis of `wpVerify_of`: that is a triple about the body of
`fips140.RecordApproved`, and a triple is not carried between contexts by the
field-by-field transport. The result and the guard cover the hypotheses of
`wpVerify_of` only: code bundles and package facts that other proofs add
(for example `HmacCode`, `PrfMsgCode` or `GodebugFips140NotOnly`) are outside
it until they are added to `semanticsHypotheses_consistent` and the guard.

Why it matters: a contradictory hypothesis would make `wpVerify_of` vacuous.
This shows that its three semantics hypotheses, together with the code
assumptions, hold in a model of Perennial's semantics whenever there is a
model of `go.Semantics` and the code assumptions with an idempotent
underlying-type function.

## Not proved yet

Signing and key generation have no triples.
