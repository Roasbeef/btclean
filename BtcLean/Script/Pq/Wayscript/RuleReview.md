# Waystone and Wayscript rules in the validator

[Waystone][waystone] specifies which output is spent and how to open it.
[Wayscript][wayscript] specifies the `0xc2` leaf. This page follows the
pinned drafts in [the interpreter](README.md).

## Output rules, compared with BIP341

| Rule | Change and consequence |
|---|---|
| Output identification | Native `OP_2 <32-byte root>` replaces `OP_1 <32-byte output key>`. The scriptPubKey stays 34 bytes. Other lengths, versions and P2SH wrappers keep their existing rules. |
| Key path | There is no key-path spend, internal key, public-key tweak or parity check. After annex removal there must be at least a script and a control block. |
| Annex | As in Taproot, remove the last item once if there are at least two items and that one starts with `0x50`. Count it for weight and signature budget. |
| Control block | Require `1 + 32m` bytes for depth `m` from 0 to 128 inclusive. Taproot uses `33 + 32m`. |
| Leaf byte | Use all eight bits. There is no parity mask. Only `0xc2` selects Wayscript. `0xc0` and `0xc3` are both undefined here. |
| Opening | Retain tagged `TapLeaf` with the version and CompactSize-prefixed script, then lexicographically sorted `TapBranch` hashing up to the root. Compare the root directly to the program. |
| Upgrade path | After a valid opening an undefined leaf succeeds without executing its script. |
| Deployment | The drafts intend joint activation and specify no height or mechanism. |

## Signature checks

The [checker](Checker.lean) reads a one-byte tag. Bits `01`, `02` and
`40` select BIP340, P-521 and SHRINCS, in that order. Each nonempty
subset is defined. An empty key fails. Zero or any unassigned bit makes
the whole tag unknown. With a nonempty key an empty signature gives the
unsuccessful outcome at no cost. A nonempty signature passes an unknown
tag at no cost. For defined tags it must pass every component check.

Unlike [BIP342][342], the [budget](Costs.md) starts at the serialized
witness size with no 50-unit grant. For nonempty signatures it debits
50 for BIP340, 131 for P-521 and one unit per SHRINCS signature byte.
A zero balance is enough. A `0x43` stateless signature takes 5,973 bytes
including the shared hash type and costs 5,958 units.

[Message.lean](Message.lean) uses epoch one and an explicit hash type.
The signature binds the whole typed key, the leaf and its sibling path,
and the last executed code separator. Without ANYONECANPAY it covers
the P2MR annexes of all inputs in one hash. With ANYONECANPAY it covers
the current annex if present. Each component after the first signs the
tagged `TapCombine` digest of the preceding digest and signature.

## What counts as a large item?

[Wayscript's execution rule][large] applies as follows.

1. An initial argument may contain up to 6,000 bytes. At 521 bytes
   it becomes a *large element*. The script, control block and annex
   are outside this argument list. A push encoded in the script still
   has a 520-byte limit, even in a skipped branch during normal execution.
2. An executed opcode fails if it reads or copies a large element.
   Four opcodes are exempt. They are `OP_SIZE`, `OP_CHECKSIG`,
   `OP_CHECKSIGVERIFY` and `OP_CHECKSIGADD`. Their other checks still apply.
3. To decide whether an opcode reads an item, substitute arbitrary bytes
   of any length. If anything can change beyond carrying those bytes
   along, the opcode reads the item. That includes a different failure,
   branch, number of results or result value. A copy means the same input
   item occupies multiple positions afterwards, counting both stacks.
   Two separately supplied items with identical bytes are distinct.
4. Moving or discarding an item is allowed. At normal termination the
   main stack must have exactly one truthy item. This last test may read
   a large item. It isn't an opcode.

The order matters. A valid Merkle opening comes first. In a `0xc2`
leaf the BIP342 scan can succeed on an `OP_SUCCESSx` before the initial
stack limits apply. A malformed push before that opcode fails decoding.
Bytes inside push data aren't opcodes.

### Which operations still work?

Positions count from the top of the main stack. The usual stack depth,
encoding and argument checks apply throughout.

| Operation | Effect of a large item |
|---|---|
| `DROP`, `2DROP`, `NIP`, `SWAP`, `2SWAP`, `ROT`, `2ROT`, both altstack moves, `DEPTH` | No extra restriction. |
| `DUP`, `2DUP`, `3DUP` | Every item duplicated must be small. |
| `TUCK`, `OVER`, `2OVER` | The copied item must be small. Respectively this means the first, second, or both the third and fourth. |
| `PICK` and `ROLL` | Both need a valid small numeric index. `PICK` cannot select a large item. `ROLL` can. |
| `SIZE` | May measure the item and leave it in place. |
| `CHECKSIG`, `CHECKSIGVERIFY`, `CHECKSIGADD` | May consume large items. The counter still has a four-byte limit. |
| `IFDUP` | Fails even on a large false operand that wouldn't be duplicated. |
| `VERIFY` | Fails on a large operand. |
| `RIPEMD160`, `SHA1`, `SHA256`, `HASH160`, `HASH256` | Fail at 521 bytes. |
| `EQUAL` and `EQUALVERIFY` | Fail if either input is large. |
| Arithmetic, `IF`, `NOTIF`, `CLTV`, `CSV` | Large operands already fail. |

The combined main and alternate stack limit stays at 1,000 items. The
BIP342 rules for disabled multisig, conditionals, code separators,
skipped execution and final truth still apply. In particular, putting a
large item below the arguments of an ordinary opcode causes no failure.

## Would this prevent OP_CAT?

No. [BIP347][347] proposes redefining `OP_SUCCESS126` (`0x7e`) for
Tapscript. In the pinned Wayscript interpreter that byte still means
success during the scan, even in an unexecuted branch. A fork should say
explicitly which leaf versions gain `OP_CAT`. Assigning it in Taproot
alone doesn't specify a change to the P2MR model.

The proposed operation takes two items with `x2` on top and replaces
them with `x1 || x2`. It fails on underflow or a result over 520 bytes.
That result limit implies that **each successful operand and the result
are small**. There is no need for a fifth exception to the large-item
rule. [The existing CAT theorem][cat] proves this success condition.

| Operand lengths | 520-byte CAT | Why |
|---|---|---|
| 300 + 220 | Pass | The result has exactly 520 bytes. |
| 300 + 221 | Fail | Both operands are small, but the result would be large. |
| 521 + 0 | Fail | An empty suffix doesn't shrink a large operand. |

## Replay the decision points

```sh
lake build Tests.Wayscript Tests.WayscriptCost Tests.WaystoneConsensus Tests.AxiomAudit
```

- [Interpreter cases][vmtests] check the 520/521 boundary, 6,000/6,001,
  moves, copies, skipped branches, the current `0x7e` scan, and the
  separate BIP347 operation. They also check signed messages, typed keys,
  annexes and the debit boundary.
- [Validator cases][blocktests] exercise eight independent signed spends
  and their mutations, a same-block spend, unknown leaves and bad paths.
- [Activation proofs][chain] show that the block checker is unchanged
  before activation and that removing the fork preserves every accepted
  successor state and chain. These are statements about the Lean model.
  The [consensus guide][consensus] gives the correspondence limits with
  Bitcoin Core.

[waystone]: https://github.com/BitcoinWaystone/bips/blob/e656aaba7c9838165a531de302e754f3c4307cac/bip-waystone.md
[wayscript]: https://github.com/BitcoinWaystone/bips/blob/411ae09456b249a0410ce0a06d2600cd4137f228/bip-wayscript.md
[large]: https://github.com/BitcoinWaystone/bips/blob/411ae09456b249a0410ce0a06d2600cd4137f228/bip-wayscript.md#script-execution
[342]: https://bips.dev/342/
[347]: https://bips.dev/347/
[cat]: ../../Ext/Run.lean
[vmtests]: ../../../../Tests/Wayscript.lean
[blocktests]: ../../../../Tests/WaystoneConsensus.lean
[chain]: ../../../Consensus/WaystoneChain.lean
[consensus]: ../../../Consensus/README.md#connecting-a-block
