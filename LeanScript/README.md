# LeanScript

LeanScript is a Lean 4 library for writing Bitcoin spending conditions and
protocols as Lean terms, proving properties of them, and compiling them to
script bytes and signed transactions.

It is its own Lake library (`lean_lib LeanScript`, root `LeanScript.lean`,
namespace `LeanScript`). Other Lake projects can import it. It is not tied
to Miniscript: the primitives are a parameter, and the standard ones
(signatures, hash locks, time locks, thresholds) are one instance.

## Why

A script is a program that decides whether a spend is valid. Most scripts
are written as bytes and tested. LeanScript starts one level up. You state
what a spend must prove, you prove properties of that statement in Lean, and
the compiler produces bytes that are proved to mean the statement. The proof
is against `BtcLean`, this repository's executable model of Bitcoin's spend
rule, so "the script accepts" has one definition throughout.

## How

1. A condition or protocol is a Lean value (`Cond`, `TapOutput`, `Machine`).
   `policy` and `taproot` blocks write the first two as named branches.
2. Each value has a meaning stated without reference to the stack.
3. A compiler turns the value into script bytes, a Taproot tree and control
   blocks.
4. A theorem says the real rule accepts a witness exactly when the meaning
   holds, or when a named hash collision occurs.
5. A satisfier and a signing interface produce witnesses and whole signed
   transactions, with a theorem that they pass the rule.

## A first example

A vault where `cold` may spend at any time and `hot` may spend after a
relative delay. From `LeanScript/Examples/Vault.lean`:

```lean4
policy vault (cold hot : List UInt8) (delay : Nat) where
  | cold => sig cold
  | hot  => older delay, sig hot
```

Each line after `where` is a named branch: a list of requirements, all of
which a spend through that branch must meet. The spender picks the branch.
The block defines `vault` as a term of the core language, the same term
you would write by hand (`vault_eq_core` proves it by `rfl`):

```lean4
.orIf (Policy.pk cold) (.andThen (Policy.older delay) (Policy.pk hot))
```

`#explain vault` prints the branches as sentences:

```
cold: cold signs
hot: the input's relative lock time is at least delay; hot signs
```

`(vault cold hot delay).compile` gives the tapscript bytes. The theorem
`vault_spend` says that every spend the Taproot rule accepts through this
leaf is signed by `cold`, or is signed by `hot` in a transaction of version
at least 2 whose input sequence, as a BIP68 block count, is at least
`delay`. [Chapter 1](docs/01-getting-started.md) builds this example step by
step.

## The three layers

**(a) Conditions.** A `policy` block writes a condition as named branches
of requirements and elaborates to the core language: `Cond`, a small
language of conditions over a family of primitives, indexed by what the
compiled fragment leaves on the stack. `Policy` instantiates it with the standard primitives. A condition compiles
to tapscript with an iff theorem against Core's `ExecuteWitnessScript`
(`Cond.executeWitnessScript_iff`). A satisfier builds witnesses from
signatures and preimages, and a signing interface calls an oracle for BIP342
signatures. [Chapter 2](docs/02-conditions.md).

**(b) Taproot outputs.** A `taproot` block writes an output as a key line
and named branches, one leaf per branch. It elaborates to a `TapOutput`: an
internal key and a tree of `LeafSpec` leaves. The library computes the
output key and the control block of every leaf, proves that the spend rule accepts exactly a key-path spend or
a script-path spend of a leaf (`TapOutput.verifyScript_iff`), and assembles
signed transactions (`assemble`) whose inputs provably pass the script check.
The completeness direction rests on the hypothesis `CommitmentBinding`, or
else exposes a named collision. [Chapter 3](docs/03-taproot.md).

**(c) State machines.** A `machine` block writes a protocol as state fields
and named transitions, each with its requirements and next state. It
elaborates to a `Machine`: states, labelled transitions, guards, next states
and required outputs. A `Compiled` realises it as a tree of
program leaves over the extended interpreter in `BtcLean/Script/Ext`
(`OP_CAT`, `OP_CHECKSIGFROMSTACK` (CSFS), `OP_CHECKCONTRACTVERIFY` (CCV), part of
`OP_TX`). Generic theorems give refinement (an accepted spend is a guarded
transition), completeness and lineage (invariants hold along chains of
spends). A counter and a model of layertree's dense tree coin are proved end
to end. These opcodes are proposals, not consensus. [Chapter
4](docs/04-machines.md) and [chapter 6](docs/06-layertree.md).

## Base-layer outputs

**The base layer is a proposal with no BIP text**
([`BtcLean/Script/Pq/README.md`](../BtcLean/Script/Pq/README.md)). Nothing
here says that it, or a protocol built on it, is secure.

`LeanScript/Pq/` is the counterpart of layers (a) and (b) for the
post-quantum base layer modelled in `BtcLean/Script/Pq`: an output that
commits to a tree of leaves by its merkle root alone, with ECC leaves and
PQC leaves.

A base-layer leaf (`Pq.Leaf`) is a sequence: verify fragments
(`Pq.Frag`), each consuming witness items and leaving nothing, then one
final fragment (`Pq.Tail`) that leaves the script's result. Alternatives
between signature checks are separate leaves of the tree, not `OP_IF`
branches. Both fragment types
are records carrying the fragment's tokens, the items it accepts and the
two directions of its run under the base-layer interpreter, so a package
that requires this one can add a fragment by supplying the record.

| Fragment | Script | Accepts |
|---|---|---|
| `Frag.p521 key`, `Frag.shrincs key` | `<key> OP_CHECKSIGVERIFY` | a non-empty signature item accepted under the key |
| `Frag.hashVerify fn digest` | `fn <digest> OP_EQUALVERIFY` | an item hashing to the digest, of any size |
| `Frag.ofCond c` | the tokens of a `.verify` condition | what the condition accepts |
| `Tail.p521 key`, `Tail.shrincs key` | `<key> OP_CHECKSIG` | a non-empty signature item accepted under the key |
| `Tail.lock csv n` | `<n> OP_CHECKSEQUENCEVERIFY` or `<n> OP_CHECKLOCKTIMEVERIFY` | no item; the lock time holds and `n` is not zero |
| `Tail.ofCond c` | the tokens of a `.bool` condition | what the condition accepts |

`Frag.ofCond` and `Tail.ofCond` take any well-formed condition of layer
(a) over the standard primitives that has no signature opcode: a hash lock,
a time lock, or a combination of them with `andThen` and `orIf`. Its
existing proof carries over, because signature-free tokens run the same
under both interpreters. The signature primitives of layer (a) (`pk`,
`thresh`) check 32-byte BIP340 keys and are not available in a base-layer
leaf. `Policy` is not extended to the base layer.

`Frag.lock csv n` and `Frag.hashLock fn digest`, `Tail.hashLock fn digest`
(`Pq/CondFrag.lean`) are the time lock and the sized hash lock of layer
(a) packaged this way.

`Pq.Output` is a tree of leaves (the `TapTree` of layer (b)), each with its
kind. `Output.root` is its merkle root, `Output.scriptPubKey` its output
script and `Output.proofs` each leaf with its proof. The theorems:

- `Pq.Leaf.executeLeaf_iff`: the base-layer leaf execution accepts a stack
  exactly when the leaf's meaning (`Leaf.Eval`) holds on it, given room on
  the stack and accepted signature items of at least 50 bytes.
- `Pq.Output.verifyOutput_iff`: under `Output.Binding` (no tagged-hash
  input of the tree has a second preimage, the tree half of
  `CommitmentBinding`), the base-layer rule accepts a witness for the
  output's root exactly when it is a spend of one of the leaves whose
  meaning holds and which is not a disabled ECC leaf.
- `Pq.Output.verifyOutput_of_signed`: the satisfier's stack from material
  signed through one oracle per scheme (`Pq.Signers`) is accepted.

The one hypothesis about the verification parameters is
`ShrincsItemSize`: an accepted SHRINCS signature is at least 49 bytes, so
that its item pays for its own validation weight. It is needed only for
the direction "the meaning holds, so the spend is accepted".

### The `merkleroot` block

A base-layer output is written like a `taproot` output, without the key
line and with a leaf kind before each branch name:

```lean
merkleroot toLocal (delayed revocation : P521Key) (pqDelayed pqRevocation : ShrincsKey)
    (delay : LockValue) (revHash : Hash256) where
  | ecc    delay_ecc     => sig delayed, older delay
  | ecc    revoke_ecc    => sig revocation
  | hybrid delay_hybrid  => sig delayed, sig pqDelayed, older delay
  | hybrid revoke_hybrid => sig revocation, sha256Unsized revHash, sig pqRevocation
```

The requirements are in script order and the last one is the leaf's final
fragment. The kind words are `ecc`, `pqc` and `hybrid` (a PQC leaf that
must check a P-521 key and a SHRINCS key). Keys, digests and lock times
are typed (`P521Key`, `ShrincsKey`, `Hash256`, `LockValue`), because a
base-layer key's length selects its signature scheme: no length proof
appears, a `sig` of a SHRINCS key in an ECC leaf is an elaboration error,
and the
output is a total `Pq.Output`. The block generates the branch type, the
leaf of each branch, the output, a witness function that selects a branch
by name and the spend theorems, each an instance of a lemma of
`Pq/Branches.lean`.
The elaborated term is by `rfl` the output written with the fragment
constructors. [Chapter 9](docs/09-post-quantum-outputs.md) has the
vocabulary, the generated names and how to read the spend theorems.

`Examples/PqFunding.lean`, `Examples/PqToLocal.lean` and
`Examples/PqOfferedHtlc.lean` are the funding output, the `to_local`
output and the offered HTLC output of a post-quantum channel, each
written with `merkleroot`, with the equality with the core term.
`PqFunding.lean`, `PqToLocalSpend.lean` and `PqOfferedHtlcSpend.lean` have
the theorem listing who can spend each and its script lengths. `Tests/PqBase.lean`
spends every leaf of the first two through the rule with toy verification
functions, and `Tests/PqSurface.lean` spends every named branch of all
three through the generated witness functions.
`Examples/PqOfferedHtlcPreimage.lean` proves a property from the spend
theorem: an accepted spend of the offered HTLC output holds the payment
preimage in its witness, or an item accepted under the revocation key or
the local HTLC key. `Tests/PqBook.lean` holds the other samples of
chapter 9.

A package that requires this one writes its own outputs the same way:

```lean
import LeanScript.Surface.MerkleRoot

open BtcLean LeanScript LeanScript.Pq

merkleroot myOutput (key : P521Key) (pq : ShrincsKey) (delay : LockValue) where
  | ecc    spend_ecc    => sig key, older delay
  | hybrid spend_hybrid => sig key, sig pq, older delay
```

or with the core constructors, which the block elaborates to:

```lean
import LeanScript.Pq.Signers

open BtcLean.Script.Pq LeanScript.Pq

def myLeaf (key : List UInt8) (h : key.length = 66) : Leaf :=
  ⟨.pqc, [Frag.p521 key h], Tail.lock true 144 (by decide)⟩

def myOutput' (key : List UInt8) (h : key.length = 66) : Output :=
  ⟨.leaf (myLeaf key h)⟩
```

## What each block gives you

The three blocks differ in what is proved for a given contract, and so in
what you must prove yourself.

| Block | The script | What you prove per contract |
|---|---|---|
| `policy`, `taproot` | generated by the compiler, which is proved once (`Cond.executeWitnessScript_iff`, `TapOutput.verifyScript_iff`) | nothing: the spend theorems are generated |
| `merkleroot` | generated from fragments that each carry their proof (`Pq.Leaf.executeLeaf_iff`, `Pq.Output.verifyOutput_iff`) | nothing: the spend theorems are generated. The base layer is a proposal with no BIP text |
| `machine` with `script external` | supplied by you as a program leaf (a `compiled` block names it) | one proof per machine that the script matches the model (the `Compiled` obligations `refines` and `complete`), redone when a guard changes. This route works today and carries the machine theorems: the counter, and layertree's tree coin with `EXIT_1` at any depth and `JOIN_0`, whose lineage theorem says the last coin of any chain of spends carries its tree's total |
| `machine` with `script compiled` | generated from the clauses by a compiler proved once (`ScalarSpec.compiled`) | nothing, for the shapes it covers: one transition over a count and an amount, guarded by one signature and optionally an absolute lock time, adding a constant to the count and keeping the amount. Other shapes use `script external` |

## Status

| Layer | What is proved | Status |
|---|---|---|
| (a) Conditions | Compilation to tapscript iff the condition evaluates; satisfier and signing; bounds | Complete for tapscript. Witness v0 bytes are generated, with no proofs |
| (b) Taproot outputs | Output-level iff; control blocks; satisfier; assembler | Complete under `CommitmentBinding`, or a named collision |
| Base-layer outputs | Leaf execution iff the leaf's meaning; output-level iff; satisfier and signing with an oracle per scheme; the `merkleroot` block | Proved for leaves made of fragments, under `Output.Binding`. The base layer is a proposal with no BIP text; verification is a parameter |
| (c) State machines | Refinement, completeness, lineage; counter; layertree `EXIT_1` at any depth, `JOIN_0`, combined machine | Proved for those machines. `JOINK_2` and `UPDATE` are generated, not proved. Opcodes are proposals |

## Contents

The documentation is a short book. Read it in order, or start from the index
in [`docs/README.md`](docs/README.md).

| Chapter | Topic |
|---|---|
| [1. Getting started](docs/01-getting-started.md) | Import the library, compile and prove a first condition |
| [2. Conditions](docs/02-conditions.md) | Layer (a): `Cond`, `Policy`, satisfier, signing, the iff theorem |
| [3. Taproot outputs](docs/03-taproot.md) | Layer (b): leaves, trees, control blocks, assembling a signed spend |
| [4. State machines](docs/04-machines.md) | Layer (c): `Machine`, `Compiled`, refinement, lineage, the counter |
| [5. Proving](docs/05-proving.md) | Run lemmas, macros, collisions as disjuncts, differential tests |
| [6. layertree](docs/06-layertree.md) | The tree coin case study |
| [7. Architecture](docs/07-architecture.md) | Module graph and pipelines |
| [8. Trust and limits](docs/08-trust-and-limits.md) | Assumptions, what is not done |
| [9. Post-quantum channel outputs](docs/09-post-quantum-outputs.md) | The `merkleroot` block, with a post-quantum Lightning channel as the case study |
