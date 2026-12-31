# Running Wayscript

Use `BtcLean.Script.Pq.Wayscript.verifyInput` for the pinned
[Waystone] output and [Wayscript] rules. Give it a `SpendContext` with
the transaction, the input index and one spent output per input in order.
The result is `.ok ()` or `.error` with a `SpendError`.

```lean
import BtcLean.Script.Pq.Wayscript

open BtcLean.Script

def checkInput (ctx : SpendContext) : Except SpendError Unit :=
  Pq.Wayscript.verifyInput ctx
```

The entry point runs the current Script rules, then checks a native
version-2, 32-byte witness program against the revealed leaf and path.
The whole control byte selects the leaf version. Only `0xc2` runs
Wayscript. Other versions still need a valid inclusion proof.
`verifyInput` uses all current Script flags and assumes activation.
For historical validation use the [chain parameters](../../../Consensus/README.md#selecting-waystone).
The [earlier channel model](../README.md) remains separate.

## Running the fork through the chain checker

```lean
import BtcLean

open BtcLean BtcLean.Consensus

def checkWithWaystone (first : Nat) (blocks : List Block) : Bool :=
  let p := { ChainParams.mainnet with waystoneHeight := some first }
  checkValidChain PowParams.mainnet p blocks
```

Supply blocks oldest first, including genesis. `first` is the inclusive
height of the first block subject to the draft in this example. No preset
sets it. The [rule review](RuleReview.md) compares each output and leaf
change with BIP341/342 and separates the current rules from possible
amendments, including `OP_CAT`.

## Experimental consuming reads

For the alternative rule call `Destructive.verifyInput` from
[Destructive.lean](Destructive.lean). It returns the verdict, bytes
offered to consuming opcodes and the number of token attempts.
[The work proof](Destructive.md) covers the two stacks and all exits.
In particular, `verifyInput_bound` limits large operand bytes plus
token attempts to the size of the serialized witness. The chain
parameters continue to select the pinned rules.

## What runs

- [Message.lean](Message.lean) constructs epoch-one TapSighash messages.
  The digest commits to the leaf path, full typed key and last executed
  code separator. Without ANYONECANPAY it commits to an annex entry for
  each input. Only native P2MR inputs can supply a nonempty entry.
- [Checker.lean](Checker.lean) splits each of the seven defined key types
  in BIP340, P-521, SHRINCS order. Each subsequent component signs
  `TapCombine(previous digest || previous signature)`. The P-521 component
  calls [libp521] at `47c384f`. SHRINCS uses the [BIP363 model](../../../Crypto/Shrincs/README.md)
  with context `bitcoin0`. An unknown tag takes the upgrade path even
  when a lower bit is set. A missing key fails.
- [Wayscript.lean](../Wayscript.lean) scans for OP_SUCCESS, enforces the
  initial stack limits, restricts reads and copies of elements over 520
  bytes, and runs the three signature opcodes against a shared per-input
  budget. It delegates ordinary opcodes to the BIP342 interpreter.
  The [cost comparison](Costs.md) gives exact input and payment sizes.

## Checked claims

- `message_default` excludes an implicit hash type.
- `cost_empty`, `cost_unknown` and `charge_empty` show which checks cost
  zero and when the remaining budget stays unchanged.
- `charge_ok` gives the necessary and sufficient condition for a successful
  debit and the exact balance, including zero.
- `p521_iff` relates the P-521 verifier to libp521's acceptance predicate.

These claims and the executable entry point run through the
[axiom audit](../../../../Tests/AxiomAudit.lean). The signed fixtures
check concrete executions. They provide no general equivalence theorem
for a second VM. The separate [libsecp PR 6] and [PR 7] concern the C
component and its Go callers. Neither specifies the opcode prices.

Why it matters: a wallet or a channel test can supply a real witness
and check exactly which other inputs, leaves and keys its signatures
commit to. No caller-provided signature verdict is needed.

## Replay

Run from the repository root.

```sh
lake build Tests.Wayscript Tests.WayscriptCost Tests.WaystoneConsensus Tests.AxiomAudit
```

[Tests.Wayscript](../../../../Tests/Wayscript.lean) checks eight signed
spends covering the seven tags, all six explicit hash types, both SHRINCS
paths and the 5,973-byte three-component signature item. It also checks
two occurrences of one leaf at different depths, a BIP342 signature, two
hybrid keys sharing their first component, annex changes, stack limits,
unknown tags, component order, and exact and insufficient budgets for each
signature opcode.

To regenerate [the fixtures](../../../../Tests/WayscriptVectors.lean),
set `BTCD` to an absolute checkout path at [btcd d6721aa]. The Go
[generator](../../../../Verification/Wayscript/main.go) constructs the
messages independently and signs with deterministic test keys.

```sh
set -e
root=$PWD
test "$(git -C "$BTCD" rev-parse HEAD)" = d6721aac624b887d9b81c030984aaa28a751577e
test "$(git -C .lake/packages/libp521 rev-parse HEAD)" = 47c384f55873fecb2a3d7465b7fdfad188acca7f
tmp=$(mktemp -d)
cp Verification/Wayscript/main.go "$tmp"
cd "$tmp"
go mod init wayscript
go mod edit -require github.com/btcsuite/btcd/btcec/v2@v2.3.6 \
  -require github.com/btcsuite/btcd/shrincs@v0.0.0 \
  -require github.com/roasbeef/libp521@v0.0.0 \
  -replace github.com/btcsuite/btcd/shrincs="$BTCD/shrincs" \
  -replace github.com/roasbeef/libp521="$root/.lake/packages/libp521"
go run -mod=mod . > vectors.lean
cmp vectors.lean "$root/Tests/WayscriptVectors.lean"
```

[Waystone]: https://github.com/BitcoinWaystone/bips/blob/e656aaba7c9838165a531de302e754f3c4307cac/bip-waystone.md
[Wayscript]: https://github.com/BitcoinWaystone/bips/blob/411ae09456b249a0410ce0a06d2600cd4137f228/bip-wayscript.md
[libp521]: https://github.com/Roasbeef/libp521/tree/47c384f55873fecb2a3d7465b7fdfad188acca7f/lean
[btcd d6721aa]: https://github.com/Roasbeef/btcd/tree/d6721aac624b887d9b81c030984aaa28a751577e/shrincs
[libsecp PR 6]: https://github.com/BitcoinWaystone/libsecp/pull/6
[PR 7]: https://github.com/BitcoinWaystone/libsecp/pull/7
