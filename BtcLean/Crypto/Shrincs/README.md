# BtcLean/Crypto/Shrincs

SHRINCS is a hash-based signature scheme proposed for Bitcoin: a stateful
path (WOTS+C one-time keys in an FXMSS tree) whose signatures are small, and
a stateless SLH-DSA path (FORS and a five-layer hypertree of XMSS trees) for
when the signer's state is lost or used up. Each path's signature is bound to
the other path's root.

This directory transcribes the Python reference `impl/shrincs.py` of the
SHRINCS BIP (`SHRINCS/shrincs-bip`, commit `d1c8fdc`) function for function.
Byte strings are `List UInt8` and every integer is a `Nat`, since the
reference states that every quantity is a mathematical integer. Each Lean
function's doc-string names the Python function it transcribes; the names
are the Python names in lowerCamelCase (`wots_tw_pubkey_gen` is
`wotsTwPubkeyGen`), except `F` and `H`, which are `hashF` and `hashH`.

| Module | Reference functions |
| --- | --- |
| `Bytes` | `ceildiv`, `replicate`, `zeros`, `concat`, slicing, `int.to_bytes`, `int.from_bytes` |
| `Params` | parameters, derived constants, shape and address-type constants |
| `Base2b` | `base_2b` |
| `Address` | `Address` and its twelve subclasses, `pack`, `to_bytes` |
| `ShrincsError` | `InvalidFxmssStructure`, `WotsCGrindExhausted` |
| `Hash` | `T_sl`, `T_sf`, `T_k`, `F`, `H`, `H_grind`, `PRF`, `H_msg_sl`, `H_msg_sf`, `PRF_msg_sl`, `PRF_msg_sf` |
| `Chain` | the chain loop of `wots_tw_chain_iter` and `wots_c_chain_iter` |
| `AuthPath` | the authentication-path loop of the three `*_pubkey_from_sig` tree functions |
| `WotsTw`, `WotsC` | the WOTS-TW and WOTS+C functions |
| `Xmss`, `Hypertree`, `Fxmss`, `Fors`, `SlhDsa` | the tree and SLH-DSA functions |
| `Scheme` | `shrincs_keygen`, `shrincs_pubkey_from_seckey`, `shrincs_sf_leaf_select`, `shrincs_sign`, `shrincs_verify` |
| `AddressRange/Wots`, `AddressRange/Trees`, `AddressRange/Scheme` | no reference counterpart: copies of the hashing functions with the hashes as arguments, and the proofs that the scheme's results depend on its tweaked hashes only at in-range addresses |

`hmac_sha256` is `BtcLean/Crypto/HmacSha256.lean`.

Where the transcription differs in structure from the reference:

- The three Merkle authentication-path loops (XMSS, FORS, FXMSS) are one
  function, `merkleAuthRoot`, parameterized by the parent address. The two
  WOTS chain loops share `chainSteps`. `slh_dsa_sign`, `slh_dsa_verify` and
  the stateful path build `0x00 ‖ len(ctx) ‖ ctx` with `contextPrefix`.
- Python `for` loops with mutable state are recursions on the count left
  (`base2bLoop`, `chainSteps`, `hypertreeSignLoop`, `hypertreeVerifyLoop`) or
  folds over `List.range`. The tree functions recurse on the node height, so
  every recursion is structural.
- The stateful branch of `shrincs_verify` is its own function,
  `shrincsVerifyStateful`, and the leaf-index width is `leafIndexSize`.
- Each tweaked hash takes any `Address`, where the reference's type
  annotation names the subclasses it is called with.

How the reference's assertions and exceptions are modelled:

- `shrincsVerify` is total and returns `false` on every malformed input.
  For a context longer than 255 bytes the reference either raises
  `OverflowError` or returns `False`: it always raises on the stateless
  path, and on the stateful path it raises only after the size, index-range
  and FXMSS-length checks pass, returning `False` when one fails first.
  Lean returns `false`. Every other input gets the reference's answer.
- Every assertion reachable from `shrincs_verify` is implied by the checks
  before it: the chain-iteration bounds hold because chain indexes are
  four-bit digits, and `fxmss_pubkey_from_sig`'s length and index-range
  assertions follow from `shrincs_verify`'s length and index checks. They
  are not modelled.
- Signer-side assertions (`fxmss_sign`'s leaf position,
  `shrincs_sf_leaf_select`'s structure check) are preconditions their
  callers establish, and are not modelled. `shrincsSfLeafSelect` selects no
  leaf for an unknown shape or a structure that is not two bytes, but it
  does not reject a balanced depth above `BXMSS_MAX_DEPTH`;
  `shrincsSign` rejects that before calling it.
- `int.to_bytes` keeps the low bytes where Python would raise; no call site
  passes a value that does not fit, given the documented input ranges
  (counters and indexes below `2 ^ 64`, contexts of at most 255 bytes).
- A structure argument or secret-key structure field that is not exactly
  two bytes gives `InvalidFxmssStructure` where the reference raises
  `ValueError` on unpacking.
- `fxmss_node` at height 0 returns the leaf, where the reference would
  recurse forever on a non-leaf; no call reaches that case.

Checked claims:

- `toBytesBE_length`, `fromBytesBE_toBytesBE`, `toBytesBE_injective`
  (`Bytes`): the big-endian encoder has the requested width and decodes back
  to its input modulo `256 ^ width`.
- `wotsTwChainCount_eq`, `wotsCChainCount_eq`, `wotsCConstantSum_eq`,
  `shrincsSlSignatureSize_eq`, `shrincsSfSignatureSizeMin_eq`,
  `shrincsSfSignatureSizeMax_eq` and the other `_eq` theorems (`Params`):
  the derived constants have the values the BIP states: 35 WOTS-TW chains,
  32 WOTS+C chains summing to 240, 5,777-byte stateless signatures and 548
  to 4,619-byte stateful ones.
- `bxmssMaxDepth_le_fxmssIndexBits`, `shrincsSfSignatureSizeMax_lt`: the
  reference's two module-level assertions hold.
- `hashF_length`, `hashH_length`, `hMsgSl_length` and the other `_length`
  theorems (`Hash`): each tweaked hash and PRF returns 16 bytes and each
  message hash 32.
- `wotsTwSign_length`, `wotsCSign_length`, `xmssSign_length`,
  `hypertreeSign_length`, `forsSign_length`, `slhDsaSign_length`,
  `fxmssSign_length`, `shrincsKeygen_length`: each signature has the size
  the reference's types state (560, 514, 704, 3,520, 2,240 and 5,776 bytes,
  and 514 plus 16 per level for FXMSS), and keys are 82 and 48 bytes.
- `base2b_length`, `base2b_lt` (`Base2b`): `base_2b` returns `out_len`
  digits, each below `2 ^ b`.
- `Address.toBytes_length`, `Address.toBytes_injective` (`Address`): every
  address is 22 bytes, and `toBytes` is injective on in-range addresses (of
  the same kind or of different kinds).
  `Address.wotsCGrind_toBytes_take_ten`: the 10-byte prefix that `H_grind`
  hashes determines an in-range `WotsCGrind` address among all in-range
  addresses. That this prefix is distinct in input layout from the other
  hashes' inputs is checked by inspection, not proved.
- `shrincsKeygenWith_eq_shrincsKeygen`, `shrincsSignWith_eq_shrincsSign`,
  `shrincsVerifyWith_eq_shrincsVerify` (`AddressRange/Scheme`): the result of
  each top-level function depends on its tweaked hashes and `H_grind` only
  at in-range addresses. Each hashing function has a copy, suffixed `With`,
  that takes the tweaked hash and `H_grind` as arguments; the `_tweak`
  lemmas prove each copy equal to the original under the scheme's own
  hashes, and the `_congr` lemmas prove that its result is unchanged by any
  hashes that agree with them on in-range addresses. That each `With` copy
  replaces every addressed hash call of its original with an oracle call is
  checked by reading the definitions, not proved. The message hashes and
  randomizer PRFs (`hMsgSl`, `hMsgSf`, `prfMsgSl`, `prfMsgSf`) take no
  address and are outside the claim; `shrincsSfLeafSelect_leaf_lt` shows
  that the stateful leaf height and index they encode fit one and eight
  bytes on the signing side. Key generation and verification need no
  hypothesis; signing needs a counter below `2 ^ 64`.
  `shrincsSfLeafSelect_counter_overflow` shows why that bound is there, in a
  balanced structure of depth 64: the counter `2 ^ 64` selects a leaf whose
  chain-0 WOTS+C secret-derivation address is out of range and encodes as
  leaf 0's. The Python reference raises `OverflowError` there; that is not
  checked in Lean.
- `chainSteps_add`, `chainSteps_trans` (`Chain`): iterating a chain from
  `start` to `mid` and on to `stop` is iterating it from `start` to `stop`.
- `wotsTwPubkeyFromSig_wotsTwSign` (`WotsTw`): the WOTS-TW public key
  recovered from a signature on any message is the keypair's public key.
- `wotsCPubkeyFromSig_wotsCSign` (`WotsC`): when grinding succeeds, the
  WOTS+C public key recovered from the signature is the leaf's public key
  (`wotsCMapDigest_of_grind`: the verifier accepts the signer's counter).
- `merkleAuthRoot_concat` (`AuthPath`): climbing the path of a leaf's
  siblings reaches the leaf's ancestor, for any tree whose nodes on the path
  are `H` of their children. `xmssPubkeyFromSig_xmssSign`,
  `forsPubkeyFromSig_forsSign` and `fxmssPubkeyFromSig_fxmssSign` instantiate
  it: the root recovered from an XMSS signature is the signing leaf's
  ancestor at height 9, the FORS public key recovered from a signature is
  `T_k` of the forest's roots for every digest, and the root recovered from
  an FXMSS signature at a leaf of the tree is the leaf's ancestor at height
  255.
- `hypertreeVerify_hypertreeSign` (`Hypertree`), `slhDsaVerify_slhDsaSign`
  (`SlhDsa`): a hypertree signature verifies exactly against the root of the
  top layer's XMSS tree, so an SLH-DSA signature verifies under the root of
  the signer's top XMSS tree, for every message, context and randomizer.
- `shrincsVerify_shrincsSign` (`Scheme`): for a key pair that `shrincsKeygen`
  generates from a 48-byte seed, every signature `shrincsSign` returns
  verifies, on the stateless and the stateful path, given a context of at
  most 255 bytes and a counter below `2 ^ 64` (the reference's documented
  input ranges). On the stateful path the hypothesis that signing returned a
  signature covers WOTS+C grinding: when the grind is exhausted, signing
  returns `WotsCGrindExhausted` and there is nothing to verify.
- Vectors (`Tests/ShrincsVectors.lean`, `lake test`): Lean verification
  accepts every signature of btcd's `signatures_valid.csv` (6, the file
  the reference generates at `d1c8fdc`) and
  `reference_extra.csv` (20) and rejects eleven altered copies of each, and
  Lean signing reproduces every stateful signature byte for byte. By
  default Lean key generation also reproduces the first row of `keygen.csv`
  and Lean signing the stateless signature of `signatures_valid.csv`; with
  `BTCLEAN_FULL_SHRINCS=1` it reproduces all 6 keygen rows and every
  stateless signature.
  `BTCLEAN_SHRINCS_BIP_VECTORS` runs the same checks on the official vectors
  regenerated at the BIP commit and checked against its fingerprints.

## Layouts: `Join`, one-sided keys and their signer

The reference prescribes two FXMSS layouts, a balanced tree and a
left-leaning unbalanced one. btcd's `shrincs` package (`tree.go`, `mode.go`)
adds a third constructor, `Join(l, r)`, whose root has two layouts as its
subtrees, and keys with one path disabled (`ModeStatefulOnly`,
`ModeStatelessOnly`). A Lightning channel uses `Join` to give its funding
keys closing leaves beside the commitment leaves. `Layout/` transcribes
btcd's signer for all of these:

- `Layout/Layout`: `Layout`, btcd's `Tree`, with its depth, leaf count,
  validity, encoding, shape byte and the leaf a state counter selects.
- `Layout/Mode`: `Mode`, btcd's `Mode`, with its disabled root and one-sided
  `sk_seed`.
- `Layout/Sign`: the WOTS+C secrets of a joined layout (keyed by a leaf seed
  btcd derives from the layout's encoding), and the roots and authentication
  paths of any layout.
- `Layout/Key`: `LayoutKey`, btcd's `PrivateKey`, with `generate` and `sign`.
- `Layout/Correct`: the proofs below.

The verifier is the reference's `shrincsVerify`, unchanged: it never sees
the layout.

Checked claims:

- `leafAt_spec` (`Layout`): for a valid layout, the leaf a counter selects is
  a leaf of the tree at a depth no deeper than the layout, with an index that
  fits its depth.
- `parse_serialize` (`Layout`): `ParseTree` reads back the encoding of every
  valid layout.
- `merkleAuthRoot_layoutAuthPath` (`Correct`): the authentication path of
  that leaf climbs to the layout's root.
- `shrincsVerify_sign` (`Correct`): for a key `LayoutKey.generate` returns,
  every signature `LayoutKey.sign` returns verifies under the key's public
  key by the reference's `shrincsVerify`, for every valid layout and every
  mode. `sign` has no auxiliary randomness (btcd's `WithAuxRand`), so
  hedged stateless signatures are not covered.
- `sign_length_stateful`, `signStateless_length` (`Correct`): a stateful
  signature by a leaf at depth `d` is `531 + ceil(min(d, 64) / 8) + 16 d`
  bytes and a stateless one 5,777; `shrincsSign_length_stateful` and
  `shrincsSign_length_stateless` give the same sizes for `shrincsSign`.
- `sign_header` (`Correct`): a stateful signature starts with its leaf's
  height, `R` and its leaf's index.

Byte-for-byte agreement with btcd is tested outside this repository: the
`pq-lightning-channels` package `PqChain` replays 43 signatures from 10 keys
btcd's Go makes, for prescribed, joined and one-sided keys with leaves up to
13 deep, through `LayoutKey.generate` and `LayoutKey.sign`.

Why it matters: a protocol that builds on SHRINCS with its own layout, such
as a channel that reserves leaves for its closing transaction, can state its
facts about signatures over the same signer and verifier the base layer
uses, rather than over a second model of the scheme.

## Comparison with btcd's Go implementation

`Verification/Shrincs/gocorpus/` holds a deterministic generator that
drives btcd's Go package (`github.com/btcsuite/btcd/shrincs`, commit
`3212ee8`) and writes three CSV files. Its README gives their digests and
how to run it. With `BTCLEAN_SHRINCS_GO_CORPUS=<dir>`, `lake test` compares
the Lean transcription against them:

- 3,693 verify cases: valid signatures from both paths and systematic
  mutations of them. These include stateful signatures crafted at leaf
  depths 56 to 255 with indexes up to `2 ^ 64 - 1`, public keys of the wrong
  length, and 256-byte contexts. `shrincsVerify` must give Go's answer on
  every one.
- 20 key generations over both shapes, which `shrincsKeygen` must reproduce.
- 62 signatures, with counters up to `2 ^ 64 - 1` and contexts up to 255
  bytes. Lean must verify each one and reproduce it byte for byte.

At the pinned digests the two implementations agree on every row.

Why it matters: SHRINCS is a candidate for post-quantum signatures in
Bitcoin Script. An executable transcription that reproduces the reference's
vectors is the specification later proofs are stated over, and a second,
independent implementation to compare others against.
