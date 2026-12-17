# The validation budget of a base-layer leaf

**This is a model of a proposal. It is not consensus.** BIP342 charges 50
weight units for a signature check and gives each input a budget of its
witness size plus 50. This directory asks what a leaf should charge when it
checks BIP340, P-521 and SHRINCS signatures, some of them thousands of bytes
long, and what the slowest block then costs.

`lake exe validation-cost` prints every table. The scenarios and the
measured timings are in `Tests/ValidationCost.lean`.

## The unit

One weight unit buys one fiftieth of a BIP340 verification, which is
BIP342's rate. A scheme's price is its verification time in that unit. The
number to look at is the price divided by the bytes of the signature:

- At most 1: the signature pays for its own check, and the weight limit
  alone bounds how many fit in a block. SHRINCS is under 0.2 at every size
  and BIP340 is at about 0.75.
- Above 1: the budget is what bounds the block. P-521 is at about 2.2 with
  a price of 300.

Cost per byte is only safe as a rule on its own if the bytes are new each
time. `2DUP CHECKSIGVERIFY` repeats a check for two bytes, so a leaf needs a
price per check, a limit on what may be duplicated, or both.

## What is proved

| Statement | Where |
|---|---|
| With every price at 50 the priced interpreter is the existing one | `pricedRun_flat` |
| What an accepted script is charged, plus its remaining budget, is what it started with | `pricedRun_weight` |
| Every charge an accepted script made was for a check that succeeded | `pricedRun_verified` |
| Raising prices only makes scripts fail, so it is a soft fork of the leaf | `pricedRun_mono` |
| A grant no larger than an input's non-witness weight keeps a block's charges within its weight | `charge_le_weight` |
| Prices that cover every fragment bound every block made of them | `time_le_of_certifies` |
| Opening a merkle-root output is worth at most a thirtieth of its own bytes, plus three units | `openCompressions_self_funding` |
| At 300 units for P-521, the unified budget allows no block of the listed fragments as slow as one BIP342 allows today, at the measured times | `Tests.ValidationCost.unified_le_today` |

`worst` and `prices` are searches with no theorem about them. For every worst
block printed, a `#guard` checks that it is under the certified bound and
within a thousandth of it.

The comparison at 300 units is close: 0.98 of today's worst block, and the
two are equal at about 296. That is inside the error of the timings, so read
it as no worse than today, and not as faster.

## The merkle-root output

The output type in `Pq/Spend.lean` hashes the revealed script and two
compressions per level of the proof, then four compressions per signature
message (`Commitment.lean`). A level adds 32 bytes to the budget and uses
less than one unit of it, so this work stays uncharged, as in BIP342.

Taproot's script path does the same hashing and also checks the output key
against the internal key. That is an elliptic-curve operation of 13.1 us on
the machine measured, 85% of a BIP340 verification, and BIP342 does not
charge for it. A merkle-root output has no internal key and saves it.

## What is assumed

- **The list of fragments** (`attackOps`). A fragment that is not in the
  list is not bounded. It has the repeated checks, hashing at the largest
  element that may be duplicated, truth tests, moves, small copies,
  `OP_ROLL` on a full stack and inputs that only open an output.
- **Element limits.** A witness may bring 6,000 bytes, as CHECKSIGMUX has
  it. Opcodes that duplicate, and `OP_IFDUP` whether or not its operand is
  true, fail above 520. `OP_IFDUP` on a false element reads all of it for
  one byte of script, so a limit that only stops the duplication is not
  enough: without it, and with hashing uncharged, the worst block is 2.9
  times today's. `Pq/Spend.lean` has neither limit. It accepts any size of
  initial element, so no table here describes it as it stands.
- **The unified rates** are 4,000 units per 64-byte block hashed, 3 per byte
  of each element an opcode writes or tests for truth, and 48 per entry
  `OP_ROLL` moves. These are not BIP440's, which charges less for hashing
  and for tests.
- **Additive time.** A block takes the sum of its fragments' times on one
  core. Block structure around the script (41-byte inputs, the transaction
  header) is left out, which favours the attacker.
- **Whole-block pooling.** The attacker's budget is the block's weight. A
  real budget is per input, which is never larger.
- **Timings.** One Apple M4 Max core, not idle. `bench/validation-cost` has
  the C and C++ programs. P-521 is OpenSSL's generic group equation with
  point decompression. `P-521 at 8x` is a target and was not measured.
- **SHRINCS** is counted in SHA-256 compressions (`Compressions.lean`), at
  the most any signature takes, from the parameters in `Crypto/Shrincs`.
- **Signature cache** means a script cannot reuse a signature for less than
  its own bytes. It bounds checks that repeat inside an input, and nothing
  here models parallel validation.
