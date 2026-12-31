# What if a large operand could be read once?

A 521-byte preimage and a script containing `OP_SHA256 <digest> OP_EQUAL`
make a useful test. [Pinned Wayscript][pinned] rejects the hash.
[The experimental interpreter](Destructive.lean) consumes the preimage,
pushes the 32-byte digest and compares it. The large argument has left
the stack. It can't be read again.

The proof checks that argument for every opcode in the interpreter.
For a serialized input witness of **W bytes**, Lean proves

```text
large operand bytes + token attempts ≤ W
all metered operand bytes + token attempts ≤ 1,561 × W
```

Both inequalities hold on acceptance and rejection. They apply to the
experimental P2MR script execution. No runtime check enforces either
inequality. The original Wayscript signature budget still applies.

## Which rules change?

The experiment removes the large-operand check for `OP_RIPEMD160`,
`OP_SHA1`, `OP_SHA256`, `OP_HASH160`, `OP_HASH256`, `OP_EQUAL`,
`OP_EQUALVERIFY` and `OP_VERIFY`. These opcodes already consume their
arguments on success. They leave a short hash, a boolean or nothing.
On failure, execution stops.

The 6,000-byte initial cap, 520-byte script push limit, 1,000 combined
stack slots, signature checks and [copy rules](RuleReview.md) all stay
in place. `OP_ROLL` can move a large item. `OP_PICK` can't duplicate it.
`OP_IFDUP` still rejects a large false operand because it could read that
operand and leave it available for another test. `OP_SIZE` reads length
metadata. The experiment doesn't enable `OP_CAT`.

The normal transaction and block validators still use pinned Wayscript.
The experimental rule accepts additional spends. After activation of
the pinned rules, relaxing these opcodes in place would require old nodes
to accept spends they currently reject.

## Running the model

```lean
import BtcLean.Script.Pq.Wayscript.Work

open BtcLean.Script.Pq.Wayscript

def sample (code : List UInt8) (inputs : List (List UInt8)) : Bool × Nat × Nat × Nat :=
  let r := Destructive.execute .rejectAll 0 code inputs
  (r.verdict.isOk, r.largeBytes, r.operandBytes, r.steps)

#eval sample [0xa8, 0x75, 0x51] [List.replicate 6000 1]
-- The result is (true, 6000, 6001, 3).
```

The example uses `OP_SHA256 OP_DROP OP_TRUE` and needs no signature
checker. For real spends pass a `SpendContext` to
`Destructive.verifyInput`. It checks the selected input in its transaction
context, resolves the root, strips any annex and verifies the opening.
A `0xc2` leaf uses
the same signature message, checker and component prices as the draft.

| Script or case | Outcome | Large bytes | All metered bytes | Attempts |
|---|---|---:|---:|---:|
| Hash and drop a 6,000-byte item, then push true | Accept | 6,000 | 6,001 | 3 |
| Move a 521-byte item to the altstack, hash and drop a 6,000-byte item, retrieve the first, hash and drop it, then push true | Accept | 6,521 | 6,522 | 7 |
| `EQUALVERIFY` on unequal 521-byte and 6,000-byte items | Reject | 6,521 | 6,521 | 1 |
| Duplicate a 520-byte item, hash and drop each copy, then push true | Accept | 0 | 1,041 | 6 |
| Try the same script with 521 bytes | Reject | 0 | 0 | 1 |

The one extra byte on each successful row is the final truth test.
Equality is charged for both full operand lengths even when a length
comparison would decide it immediately.

## Checked claims

1. [`step_of_pinned`](Conservation.lean) shows that every successful
   pinned token transition returns exactly the same state in the
   experiment, including the signature budget.
2. [`step_conservation`](Conservation.lean) assigns any nonnegative
   weight to each large byte string. Small items have weight zero. For
   every successful step, the weight read plus the weight left on both
   stacks is at most the starting weight. The proof also propagates the
   element and slot limits. [`step_signature_stacks`](../Wayscript.lean)
   identifies the preserved suffix and unchanged alternate stack for
   the three signature opcodes.
3. [`step_no_copy`](Conservation.lean) selects one large value, gives it
   weight one and gives everything else weight zero. Its multiplicity
   can't increase. This covers a value absent from the input as well as
   repeated, identical arguments.
4. [`run_bound` and `execute_bound`](Work.lean) use byte length as the
   weight. Each successful transition pays for its reads by removing
   those bytes. A failing step can charge at most the remaining large
   bytes. The final truth test can read one surviving item. Skipped
   branches never pay for argument reads. The BIP342 pre-scan can exit
   before any token runs.
5. [`verifyOutput_bound` and `verifyInput_bound`](Work.lean) use the
   transaction's actual serialized witness, including count and length
   prefixes. Every token attempt consumes at least one script byte or
   stops at a malformed token. Initial large bytes and script bytes
   occupy disjoint parts of the witness. The control block of a parsed
   opening takes at least one additional byte.

### Where does 1,561 come from?

A metered token has at most three operands. The three-operand case is
`OP_CHECKSIGADD`, including its counter. The meter charges even an
invalid operand presented to the opcode. Small operands therefore add
at most `3 × 520` bytes per attempt. The final truth check can add 520
more, covered by the allowance for the control byte. The coefficient
adds one unit for the token attempt. This is a deliberately loose bound.

### Why it matters

The proof bounds these eight operations without requiring cached hashes
or cached truth values for the large payloads they consume. It
covers logical argument lengths for hashing, equality, verification,
signature operands and terminal truth. The existing per-input sigop
debit is a separate quantity. Token parsing, movements, the cost of
finding a list's length in Lean, memory allocation, signature internals,
transaction hashing, wall time and block validation time are outside
the two meters.

Run `lake build Tests.Wayscript Tests.WaystoneConsensus Tests.AxiomAudit`.
[The tests](../../../../Tests/Wayscript.lean) exercise both interpreters
on real openings, all five preimage hashes, independent signatures for
all seven key types, mutations, rejection and size boundaries.

[pinned]: https://github.com/BitcoinWaystone/bips/blob/411ae09456b249a0410ce0a06d2600cd4137f228/bip-wayscript.md#script-execution
