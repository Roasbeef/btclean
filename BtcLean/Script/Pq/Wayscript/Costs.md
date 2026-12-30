# How many checks fit in an input? How many payments fit in a block?

Neither draft changes the 4,000,000 WU limit. For a stateless SHRINCS
payment, both fit at most 623 payments before block overhead. Hashstone
can spend the same bytes on more SHRINCS checks. Wayscript allows more
P-521 checks. The difference depends on the scheme and whether the
script reuses a signature.

A P-521 check costs 131 units in [Wayscript][wayscript] and 201 in
[Hashstone][hashstone]. But an ordinary P-521 payment takes **one more
weight unit** in Wayscript on the same depth-one P2MR path. Both spends
already have enough witness bytes to pay for the check. The difference in
price matters when a script uses the same signature more than once.

[Waystone][waystone] specifies the P2MR output and how to open it. Wayscript
sets the prices for its `0xc2` leaf. Hashstone proposes a different
`0xc2` for [BIP360] P2MR and Taproot script paths. The two P2MR formats
use the same control block *length* at a given depth, with different rules
for the first byte.

## What each input can spend

Let `W` be the serialized witness size, including the CompactSize count,
each length prefix, the script, the control block and any annex. Each input
has its own budget. A negative balance fails the script. Another input
can't contribute its spare units. As in [BIP342], empty signatures cost
zero, and the checks here don't count toward the separate block limit
on legacy and SegWit v0 sigops.

| Rule | Budget | BIP340 | P-521 | Stateful SHRINCS | Stateless SHRINCS | Unknown key type |
|---|---:|---:|---:|---:|---:|---:|
| Wayscript | W | 50 | 131 | 548 to 4,615 | 5,777 | 0 |
| Hashstone | W + 50 | 50 | 201 | 250 | 1,000 | 50 |
| Our [earlier Pq interpreter](../LeafStep.lean) | W + 50 | unavailable | 50 | 50 | 50 | rejects |
| Our [validation-cost model][model], priced at 300 | W + 50 here | 50 | 300 | 101 to 201 | 1,100 | outside model |

Prices apply to nonempty signatures. Wayscript adds the prices of the
components selected by the key tag. The SHRINCS price counts the bytes
left after removing the fixed signatures and the shared hash type. Hashstone
selects the scheme by key length and the SHRINCS price by its indicator
byte. To require multiple schemes it uses separate signature opcodes.

Our [earlier interpreter](../Spend.lean) uses a flat 50 and takes the
verifiers as parameters. The separate [validation-cost study][study] at
`b3ed7906b` varied the P-521 price and the grant per input. It priced
SHRINCS at `ceil(50 × compressions / 127)`, using `254 + d` compressions
at signing depth `d` and 2,792 for stateless. Its deepest signature used
an eight-byte index. Both drafts use [BIP363] with at most four index bytes.

Hold `W` fixed at 6,000 bytes and divide by each price, including the
grant where applicable. These are ceilings from the budget alone.

| Checks of one kind | Wayscript | Hashstone | Our model at 300 |
|---|---:|---:|---:|
| P-521 | 45 | 30 | 20 |
| SHRINCS at depth 20 | 7 | 24 | 56 |
| Stateless SHRINCS | 1 | 6 | 5 |

A 5,777-byte stateless signature leaves little space for a second copy.
Wayscript forbids copying it. Our priced model also caps copies at 520
bytes, so its budget for five checks can't fit five such signatures here.
Hashstone permits copies. Its 1,000-unit price also leaves more budget
for other checks in the same input.

## What the signature binds

| Rule | Wayscript | Hashstone |
|---|---|---|
| Schemes | One tag selects one to three components | Key length selects one scheme per opcode |
| Message | Epoch 1, full typed key, leaf hash and path, code separator | BIP342 epoch 0, leaf hash, key version and code separator |
| Hash type | One mandatory byte shared by all components | Omit the byte for DEFAULT, otherwise append it |
| Annexes | All P2MR inputs unless ANYONECANPAY, then only this input | This input |
| SHRINCS context | `bitcoin0` | `bitcoin/tapscript` |

Even when their byte counts match, these signatures cover different
messages. A Wayscript hybrid adds its component prices and chains the
messages with `TapCombine`. Hashstone spends can require both checks with
separate opcodes. The two signatures then have independent hash types.

## What gets serialized

We use the [study's payment][shape] with one 41-byte input, two 43-byte
outputs, ten other base bytes and the two-byte SegWit marker and flag.
The transaction weighs `4 × (41 + 86 + 10) + 2 + W = 550 + W` weight units
(WU). Each P2MR spend reveals a 33-byte control block containing one sibling and
no annex. A Taproot path at this depth would add 32 bytes to Hashstone.

Wayscript prefixes each key with a tag and appends a hash type to each
nonempty signature item. Hashstone uses the default sighash here. For
P-521 the signature items are both 132 bytes, one with a 131-byte body
plus the hash type, the other with a 132-byte body. Wayscript's witness
is `1 + (1 + 132) + (1 + 69) + (1 + 33) = 238` bytes. Hashstone's script
is one byte shorter because the key has no tag.

Each cell gives **witness bytes / charge / balance / payments**. Payments
are `floor(4,000,000 / (550 + W + deficit))`, with any negative balance
covered by that many extra serialized witness bytes. These are upper
bounds before the header, transaction count and coinbase. The study's
original `per block` column used the unpadded weight and listed the
deficit separately.

| Spend | Wayscript | Hashstone | Our model at 300 |
|---|---:|---:|---:|
| BIP340 | 137 / 50 / 87 / 5822 | 135 / 50 / 135 / 5839 | outside study's payment set |
| P-521 | 238 / 131 / 107 / 5076 | 237 / 201 / 86 / 5082 | 239 / 300 / −11 / 5000 |
| P-521 2-of-3 | 512 / 262 / 250 / 3766 | 509 / 402 / 157 / 3777 | 514 / 600 / −36 / 3636 |
| P-521 3-of-5 | 786 / 393 / 393 / 2994 | 781 / 603 / 228 / 3005 | 789 / 900 / −61 / 2857 |
| SHRINCS at depth 20 | 945 / 854 / 91 / 2675 | 943 / 250 / 743 / 2679 | 945 / 108 / 887 / 2675 |
| Stateless SHRINCS | 5868 / 5777 / 91 / 623 | 5866 / 1000 / 4916 / 623 | 5868 / 1100 / 4818 / 623 |
| P-521 + SHRINCS at depth 20 | 1143 / 985 / 158 / 2362 | 1144 / 451 / 743 / 2361 | 1148 / 408 / 790 / 2355 |
| BIP340 + P-521 + stateless SHRINCS | 6162 / 5958 / 204 / 595 | 6166 / 1251 / 4965 / 595 | outside study's payment set |

Thresholds use `CHECKSIG`, then `CHECKSIGADD` for each remaining key and
a two-byte threshold test. Missing signatures take one byte each. The
hybrid rows compare a single Wayscript key against separate checks ending
in `CHECKSIG` after `CHECKSIGVERIFY`. Only Wayscript chains the component
messages. Its three-way signature item is 5,973 bytes, below the 6,000-byte
limit even though the full witness exceeds it.

Our study used tagged keys and explicit hash types with a 132-byte P-521
body. At 300 units, raising the grant from 50 to 164 eliminates all three
P-521 deficits. The single payment count then rises to 5,069. With the
grant back at 50 and the price at 731, the deficit reaches 442 bytes and
the count falls to 3,249. Here the price changes payment capacity because
the spender has to add bytes.

## What the prices say about validation time

An input contributes at least 164 WU outside the witness, enough to
cover any grant above. Thus total charges fit within [BIP141]'s 4,000,000
WU. Dividing by 131 gives a loose ceiling of 30,534 P-521 checks for
Wayscript. At 201 it's 19,900 for Hashstone, at 300 it's 13,333, and at
731 it's 5,471. The 50-unit baseline gives 80,000 by the same arithmetic.
These ceilings ignore serialized overhead and the cost of all other work.

If a P-521 verification takes `k` BIP340 verification times, the ratio of
those signature-only time ceilings is approximately `50 × k / price`.
Parity requires `k = 2.62` at 131 or `4.02` at 201. The [Hashstone
measurements][timings] report 4.65 to 5.95 for their verifier. Our study
used 225 µs for an OpenSSL group equation with point decompression and
15.4 µs for BIP340 on one M4 Max core. Neither measurement times the Lean
interpreter. Batching, cache hits and verifier choice affect the ratio.

Wayscript keeps script pushes at 520 bytes and restricts reads and copies
of larger witness items. Hashstone permits 6,000-byte pushes and assumes
implementations share copies, cache hashes and truth values, and compare
elements efficiently. Those optimizations aren't consensus rules. Our
study's `unified` variant also metered the other opcodes. In its internal
units (10,000 per WU), it charged 4,000 per 64-byte hash block, 3 per
byte copied or tested for truth and 48 per stack entry rolled. Its
[time bound][study] covers the listed script fragments at
the stated timings under those rules. Neither draft inherits that bound.

Run `lake build Tests.WayscriptCost` to check the [arithmetic][checks].
The checks use Wayscript's charge function and the repository's push and
witness sizing functions. The other prices and input shapes come from
the pinned texts. The checks don't execute Hashstone or time a block.

[wayscript]: https://github.com/BitcoinWaystone/bips/blob/411ae09456b249a0410ce0a06d2600cd4137f228/bip-wayscript.md#script-execution
[waystone]: https://github.com/BitcoinWaystone/bips/blob/e656aaba7c9838165a531de302e754f3c4307cac/bip-waystone.md#specification
[hashstone]: https://github.com/bitcoin-hashstone/bips/blob/8d59a4c3c6c27efced5787d1cfd1ecf293539473/bip-tapscript-c2.md#public-key-types
[timings]: https://github.com/bitcoin-hashstone/bips/blob/8d59a4c3c6c27efced5787d1cfd1ecf293539473/bip-tapscript-c2.md#L337-L348
[BIP141]: https://bips.dev/141/#block-size
[BIP342]: https://bips.dev/342/#resource-limits
[BIP360]: https://bips.dev/360/
[BIP363]: https://github.com/bitcoin/bips/blob/19e39029f73ff8a1b096ec67798d8d9675955406/bip-0363.md
[model]: https://github.com/Roasbeef/btclean/tree/b3ed7906b17e0398a7eeb48c77f87c7a0695e83e/BtcLean/Script/Pq/Cost
[study]: https://github.com/Roasbeef/btclean/blob/b3ed7906b17e0398a7eeb48c77f87c7a0695e83e/Tests/ValidationCost.lean
[shape]: https://github.com/Roasbeef/btclean/blob/b3ed7906b17e0398a7eeb48c77f87c7a0695e83e/BtcLean/Script/Pq/Cost/Shape.lean
[checks]: ../../../../Tests/WayscriptCost.lean
