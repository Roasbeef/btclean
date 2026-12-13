# 3. Taproot outputs

Layer (b) lifts a single leaf to a whole Taproot output: an internal key and
a tree of leaves. It computes the output key and the control block of every
leaf, proves what the spend rule accepts, and assembles signed transactions.

## Start from an example

The vault of chapter 1 as a whole output (`Examples/TreeVault.lean`). The
cold key is the internal key, so the key path is the cold spend. Each
branch is one leaf:

```lean4
taproot treeVaultOut (cold hot recovery : List UInt8) (delay : Nat) where
  key := cold
  | hot      => older delay, sig hot
  | recovery => sig recovery
```

Like a policy, an output's leaves are generated and proved once, unlike a
state machine's ([chapter 4](04-machines.md)). A `taproot` block is a
`policy` block with a key line. The branches use the
same requirement lists, but each becomes its own tapscript leaf instead of
an `OP_IF` branch, so a spend reveals only the leaf it uses. The leaves go
into a balanced tree in the order written. The key line takes one of three
forms:

| Key line | Internal key |
|---|---|
| `key := k` | the 32-byte x-only key `k` |
| `key := unspendable` | BIP341's nothing-up-my-sleeve point `H` (`TapOutput.numsKey`): no usable key path |
| `key := unspendable data` | `H` tweaked by 32 bytes of data (`TapOutput.numsTweakedKey`) |

`key := musig [...]` is an error: MuSig2 key aggregation (BIP327) is not in
the repository's specification. A leaf may hold a whole policy, which puts
several `OP_IF` branches in one leaf (`| spend => vault cold hot delay`).

The block defines `treeVaultOut … : Option (TapOutput stockExec)`, which is
`none` when a leaf is not well formed. The well-formedness check is a
computation, so the parameters need no proofs. `#explain` and `#script`
work as for policies; for the HTLC as an output with no key path, from
`Tests/LeanScriptSurface.lean`:

```lean4
taproot htlcOut (payment recipient sender : List UInt8) (timeout : Nat) where
  key := unspendable
  | claim  => sha256 payment, sig recipient
  | refund => after timeout, sig sender
```

```
key path: none: the internal key is the unspendable point H
claim: reveal the SHA-256 preimage of payment; recipient signs
refund: the lock time is at least timeout; sender signs
```

### What the block generates

For `htlcOut`, besides `htlcOut.Branch` and `htlcOut.branch` as for a
policy:

| Name | What it is |
|---|---|
| `htlcOut params` | `TapOutput.ofBranches key (htlcOut.branch params) .claim [.refund]` |
| `htlcOut.plan params br prevout sequence amount signer secrets` | the input plan spending the output through the leaf of branch `br` |
| `htlcOut.plan_sound` | every such plan is sound: `verifyScript` accepts each witness it produces |
| `htlcOut.plan_witness_isSome` | the plan produces a witness when the branch holds for the oracle-signed material and leaves room for its peak |
| `htlcOut.spend` | under `CommitmentBinding`, an accepted spend is a key-path spend or makes some branch hold for its stack items |
| `htlcOut.spend_or_collision` | the same with a commitment collision as a third case, instead of the hypothesis |

All of them instantiate lemmas of `TapBranches.lean`, proved once for any
list of branch names: `TapOutput.branch_of_verifyScript`,
`TapOutput.branch_or_collision_of_verifyScript`, `InputPlan.sound_ofBranch`
and `InputPlan.witness_ofBranch_isSome`. `htlcOut.spend` takes
`htlcOut params = some d`, `d.compile = some (odd, q)`,
`d.CommitmentBinding` and the flags WITNESS, TAPROOT, CLTV and CSV, and
concludes

```
KeyPathAccepts ctx witness q ∨
  ∃ br stack, (htlcOut.branch params br).Holds
    (Offer.ofWitness (leafEnvAt ctx (Taproot.annex? witness) (htlcOut.branch params br).compile) stack)
```

A spend through one branch is planned and assembled in a few lines. From
`Tests/LeanScriptSurface.lean`:

```lean4
def spendBy (br : htlcOut.Branch) (sks : List Nat) (secrets : List (List UInt8))
    (lockTime : UInt32) : Option Bool := do
  let d ← theOut
  let plan ← htlcOut.plan (Sha256.sha256 secret) (key 31) (key 32) 800000 br theOutpoint
    0xfffffffe 100000 (oracle sks) secrets
  let tx ← assemble 2 lockTime [plan] [payout]
  let out ← d.txOut 100000
  pure (spendVerdict
    (verifyScript Flags.all ⟨[out], 0, tx⟩ [] out.scriptPubKey.code.val (tx.inputWitness 0)))

#guard spendBy .claim [31] [secret] 0 == some true
#guard spendBy .refund [32] [] 800000 == some true
#guard spendBy .refund [32] [] 799999 == none
```

### The core form

The block elaborates to a `TapOutput`, the core description of an output.
The same vault, written by hand with proofs that the keys and delay are in
range:

```lean4
def hotPolicy (hot : List UInt8) (delay : Nat) : Policy .bool :=
  requires older delay, sig hot

def recoveryPolicy (recovery : List UInt8) : Policy .bool := Policy.pk recovery

def treeVault (cold hot recovery : List UInt8) (delay : Nat) (hh : hot.length = 32)
    (hr : recovery.length = 32) (hd : delay < 2 ^ 31) : TapOutput stockExec where
  internalKey := cold
  tree := some (.branch
    (.leaf (LeafSpec.policy (hotPolicy hot delay) (hotPolicy_wellFormed hh hd)))
    (.leaf (LeafSpec.policy (recoveryPolicy recovery) (recoveryPolicy_wellFormed hr))))
```

`treeVaultOut_eq` proves that for 32-byte hot and recovery keys and a delay
below `2 ^ 31`, `treeVaultOut cold hot recovery delay = some (treeVault …)`.
`treeVault?` does the same with the key lengths and delay checked by
computation. From `Tests/LeanScript.lean`, a spend is built by planning the
input and assembling the transaction:

```lean4
def spendTree (sks : List Nat) (sequence : UInt32) : Option Tx := do
  let d ← theTreeVault
  let plan ← InputPlan.ofOutput d theOutpoint sequence 100000 (oracle sks) []
  assemble 2 0 [plan] [payout]
```

and the tests check that `verifyScript Flags.all` accepts it through the key
path (one witness element), the hot leaf after 144 blocks (three elements:
signature, script, control block) and the recovery leaf, and that wrong key,
wrong control block and foreign leaf all fail. `InputPlan.ofOutput` uses the
output-level satisfier, which picks the cheapest path; `htlcOut.plan` picks
the branch.

## The pieces

### The leaf execution rule

`TaprootRule.lean`. `verifyTaprootWith exec` is BIP341's rule with the
execution of a revealed leaf as a parameter `exec : LeafExec`. The key path,
annex removal, control-block parsing and the commitment check do not depend
on `exec`. `stockExec` runs a `0xc0` leaf with `ExecuteWitnessScript` and
accepts other leaf versions; with it the rule is the repository's own, and
`verifyTaproot_eq_verifyTaprootWith` is `rfl`. An interpreter with extra
opcodes is another `exec` (chapter 4), and every theorem below is stated for
any `exec`.

### Leaves: `LeafSpec`

`LeafSpec.lean`. A `LeafSpec exec` is a leaf version and script together with
its proofs:

| Field | Meaning |
|---|---|
| `Pre` | the flags the proofs need (CLTV and CSV active for condition leaves) |
| `Accepts` | the leaf's meaning on stack items, given flags, spend, annex and weight |
| `Side` | the resource side condition under which `Accepts` suffices for acceptance |
| `Holds` | a stack-free meaning, implied by `Accepts` (`holds_of_accepts`) |
| `sound` | an accepting `exec` run satisfies `Accepts`, under `Pre` |
| `complete` | `Accepts` and `Side` make `exec` accept, under `Pre` |
| `satisfy`, `Satisfiable` | an optional satisfier, with `satisfy_sound` and `satisfy_complete` |

Instances (`CondLeaf.lean`): `LeafSpec.cond L c hwf` and `LeafSpec.policy c
hwf` wrap a layer (a) condition (`Accepts` is `Cond.Eval`, `Holds` is
`Cond.Holds`, `Side` is room for the peak and weight for the items);
`LeafSpec.cond?` and `policy?` check well-formedness by computation;
`LeafSpec.raw v s hv` is foreign bytes whose meaning is "the stock run
accepts". A hand-proved program leaf is built directly (chapter 4).

### Trees: `TapTree`

`TapTree.lean`. `TapTree α` is any binary tree (`leaf`, `branch`). `root`
computes the Merkle root, `paths` lists each leaf with its sibling hashes,
and `hashInputs` lists every tagged-hash input of the root computation.
`Huffman.lean` has `TapTree.huffman`, a weight-ordered builder;
`leaves_huffman` and `huffman_isSome` say it keeps exactly the given leaves.
`TapBranches.lean` has `TapTree.balanced`, the builder the `taproot` block
uses; `leaves_balanced` says its leaves are the given list, in order.
Nothing proved depends on the shape.

### Outputs: `TapOutput`

`TapOutput.lean`. `TapOutput exec` is an internal key and an optional tree.
`compile` returns the parity and output key (`tweakPubKey`, the same
executable tweak the spend rule checks against). It returns `some` when the
internal key is 32 bytes, the tree is at most 128 deep, the tweak succeeds
and the key is a true stack element. `scriptPubKey q` is `OP_1 <q>`.

`controls odd` lists every leaf with its control block. `txOut amount` is the
transaction output paying to it.

For outputs with no usable key path, `numsKey` is BIP341's
nothing-up-my-sleeve point (NUMS), `numsTweakedKey data` is `x(H + int(data)⋅G)`,
and `unspendable data tree` builds an output whose internal key depends on
protocol state while its tree, and so its Merkle root, does not
(`merkleRoot_unspendable`). Tests check that such an output has the same root
and a different key and is spendable through a leaf.

### The satisfier

`OutputSatisfy.lean`. `TapOutput.satisfy d ctx signer secrets` lists the key
path (the oracle's signature on the key-path signature hash under the output
key, kept only when the checker accepts it; the oracle must hold the tweaked
secret, which `Bip340.tweakSecretKey` computes) and every leaf its satisfier
completes, and returns the cheapest complete witness by serialized size. It
never adds an annex.

### Transactions

`InputPlan.lean`, `Assemble.lean`. An `InputPlan` is an outpoint, a sequence,
the spent output and a witness producer (`SpendContext → Option witness`).
`InputPlan.ofOutput` makes one from a compiled output and the satisfier. Any
other input (fees, anchors, foreign protocols) brings its own producer.

`assemble version lockTime plans outputs` builds the unsigned transaction
(empty scriptSigs, outputs in the caller's order), runs each producer on it,
and returns the signed SegWit `Tx`, serialisable with the repository's codec
(`encodeTx`). Because a protocol output from `TapOutput.txOut` sits wherever
the caller puts it, a machine's required output indices are the caller's
choice.

```mermaid
flowchart LR
    pol["leaf policies"] --> tree["TapTree"]
    ik["internal key"] --> out["TapOutput"]
    tree --> out
    out --> cmp["compile: output key q"]
    out --> ctl["controls: control block per leaf"]
    cmp --> spk["scriptPubKey: OP_1 q"]
    spk --> plan["InputPlan.ofOutput"]
    ctl --> plan
    plan --> asm["assemble"]
    asm --> tx["signed Tx"]
```

## What is proved

### The rule, split into cases

`verifyTaprootWith_eq_ok_iff`: the parameterised rule accepts exactly on the
key path (`KeyPathAccepts`: after annex removal, one signature that
`checkSchnorrSignature` accepts under the output key with the witness's annex
and no extension, so over the key-path signature hash, which commits to the
annex) or when the stack items, script and control block pass parsing and
`verifyScriptPath` and `exec` accepts.

### Control blocks

`TapOutput.verifyScriptPath_of_mem_controls` and `parse_of_mem_controls`:
for every tree shape, each leaf's generated control block parses to the leaf
version, parity, internal key and the leaf's path, and proves the leaf script
against the output key.

### The converse, by collision extraction

`TapOutput.mem_controls_or_collision`, built on
`TapTree.exists_mem_paths_or_collision`: a control block that proves a script
against the compiled output key is the generated control block of a leaf
committed as that script, or it exhibits a `CommitmentCollision`. That is
either a different (internal key, Merkle root) pair tweaking to the same
output key, or a tagged-hash collision between an input the control block's
Merkle walk hashes (`TapTree.pathInputs`) and an input the tree hashes
(`hashInputs`).

The hypothesis form, `mem_controls_of_verifyScriptPath`, takes
`TapOutput.CommitmentBinding d`: no other pair tweaks to the output key, and
no tagged-hash input of the tree has a second preimage. `CommitmentBinding` is the only
cryptographic hypothesis of layer (b). It is never an axiom, and it is stated
only about the output's own hash inputs.

### Accepted spends

`TapOutput.accepted_cases`: with no hypothesis beyond the leaves' flag
preconditions, an accepted spend is a key-path spend, a script-path spend of
a leaf of the tree (`ScriptPathAccepts`: stack items, the leaf's script and
its generated control block, and the leaf `Accepts` the items under the
witness's annex and the serialized size plus 50 as weight), or reveals a
script and control block exhibiting a `CommitmentCollision`.

### The output-level theorem

`TapOutput.verifyTaprootWith_iff` for any `exec`, and `TapOutput.verifyScript_iff`
for the stock rule:

```
verifyScript flags ctx [] (scriptPubKey q) witness = .ok ()
  ↔ KeyPathAccepts ctx witness q ∨ ScriptPathAccepts d odd flags ctx witness
```

given `d.compile = some (odd, q)`, `d.CommitmentBinding`, WITNESS and TAPROOT
active, every leaf's `Pre`, and every leaf's `Side` for the stack items a
witness of that leaf would carry (for condition leaves: those items plus the
leaf's peak fit in 1,000 elements).

Two corollaries are the ones protocol proofs use:

- `TapOutput.holds_of_verifyScript`: an accepted spend is a key-path spend or
  makes some leaf's stack-free meaning `Holds`. For condition leaves that is
  `Cond.Holds`, the layer (a) meaning.
- `TapOutput.scriptPath_of_verifyScript`: when the witness is not a key-path
  spend (a hypothesis, as for an output with a nothing-up-my-sleeve internal
  key), an accepted spend is a script-path spend of a leaf.

The key-path unspendability is a per-spend hypothesis (`¬ KeyPathAccepts ctx
witness q`). A statement over all witnesses would be false, because valid
signatures exist for every point, and it would make the theorems vacuous.

### The vault theorem

`treeVault_spend`, for 32-byte hot and recovery keys and `delay < 2 ^ 16`,
under the compiled output's `CommitmentBinding` and flags WITNESS, TAPROOT,
CLTV and CSV: every spend `verifyScript` accepts is a key-path spend under
the output key `q` (cold tweaked by the tree), or carries a non-empty item
verifying for `hot` under the hot leaf in a version at least 2 transaction
whose input sequence is a BIP68 block count of at least `delay`, or carries a
non-empty item verifying for `recovery` under the recovery leaf. Chapter 5
shows how the proof is assembled from `holds_of_verifyScript`.

### Producing spends

- `TapOutput.satisfy_sound`: every returned witness is accepted by
  `verifyTaprootWith exec`, given the leaves' `Pre`. No other condition, since
  the satisfier checks key-path signatures and leaf room itself.
- `TapOutput.verifyScript_of_satisfy`: the same through `verifyScript`.
- `TapOutput.satisfy_complete`: a witness is returned when the oracle's
  key-path signature is accepted or some leaf is `Satisfiable`.
- `TapOutput.satisfy_cheapest`: the returned witness is the cheapest by
  serialized size.
- `Sighash.Taproot.taproot_eq_of_body_eq`,
  `SpendContext.signatureChecker_eq_of_body_eq`, `verifyScript_eq_of_body_eq`
  (in `BtcLean`): signature hashes and the whole spend verdict depend on the
  transaction only through its body, for every hash type. Signing the
  unsigned transaction is sound.
- `body_assemble`, `inputWitness_assemble` and `scriptCheck_assemble`: every
  input of an assembled transaction passes the consensus judgment
  `scriptCheck flags` against coins whose outputs are the plans' spent
  outputs, when every plan is `Sound` (its producer only returns witnesses
  `verifyScript` accepts). `InputPlan.sound_ofOutput`: plans built from
  compiled outputs are sound under WITNESS, TAPROOT and the leaves' `Pre`.

## Base-layer outputs: the `merkleroot` block

**The base layer is a proposal with no BIP text**
([`BtcLean/Script/Pq/README.md`](../../BtcLean/Script/Pq/README.md)).
Nothing in this section says that it, or a protocol built on it, is secure.

`LeanScript/Pq` models a proposed post-quantum output type: an output that
commits to the merkle root of a tree of leaves and to nothing else. There
is no internal key and no key path. A leaf is an ECC leaf, whose signature
checks take P-521 keys, or a PQC leaf, whose checks take P-521 keys and
SHRINCS keys. ECC leaves can be disabled by the rule.

A `merkleroot` block is a `taproot` block without the key line, with the
kind of each leaf before its name. The funding output of a post-quantum
channel (`Examples/PqFunding.lean`):

```lean4
merkleroot funding (pAgg : P521Key) (pq1 pq2 : ShrincsKey) where
  | ecc    funding_ecc    => sig pAgg
  | hybrid funding_hybrid => sig pAgg, sig pq1, sig pq2
```

and its `to_local` output (`Examples/PqToLocal.lean`), with a time lock
and a hash lock:

```lean4
merkleroot toLocal (delayed revocation : P521Key) (pqDelayed pqRevocation : ShrincsKey)
    (delay : LockValue) (revHash : Hash256) where
  | ecc    delay_ecc     => sig delayed, older delay
  | ecc    revoke_ecc    => sig revocation
  | hybrid delay_hybrid  => sig delayed, sig pqDelayed, older delay
  | hybrid revoke_hybrid => sig revocation, sha256Unsized revHash, sig pqRevocation
```

As in a `taproot` block, each branch is one leaf and the leaves go into a
balanced tree in the order written. `#explain` and `#script` read the
elaborated leaves:

```
#explain toLocal
delay_ecc (ECC leaf): delayed signs; the input's relative lock time is at least delay
revoke_ecc (ECC leaf): revocation signs
delay_hybrid (PQC leaf): delayed signs; pqDelayed signs; the input's relative lock time is at least delay
revoke_hybrid (PQC leaf): revocation signs; reveal a SHA-256 preimage of revHash, of any size; pqRevocation signs
```

```
#script toLocal
leaf delay_ecc (ECC): <delayed> OP_CHECKSIGVERIFY <delay> OP_CHECKSEQUENCEVERIFY
leaf revoke_ecc (ECC): <revocation> OP_CHECKSIG
leaf delay_hybrid (PQC): <delayed> OP_CHECKSIGVERIFY <pqDelayed> OP_CHECKSIGVERIFY <delay> OP_CHECKSEQUENCEVERIFY
leaf revoke_hybrid (PQC): <revocation> OP_CHECKSIGVERIFY OP_SHA256 <revHash> OP_EQUALVERIFY <pqRevocation> OP_CHECKSIG
```

### Leaf kinds

| Kind word | Leaf | Checked when the block is elaborated |
|---|---|---|
| `ecc` | an ECC leaf | every `sig` takes a P-521 key |
| `pqc` | a PQC leaf | nothing more |
| `hybrid` | a PQC leaf | the leaf has a `sig` of a P-521 key and a `sig` of a SHRINCS key |

`ecc` and `pqc` are the model's two leaf kinds (`Script.Pq.LeafKind`).
`hybrid` is the channel specification's word for a PQC leaf that checks
both key types. It is the same leaf as `pqc` with one more check, so a
leaf that a SHRINCS signature alone could spend is not written as
`hybrid` by mistake.

### Requirements

A requirement list is in script order. A base-layer leaf is a straight
line with no `OP_IF`: every requirement but the last consumes its witness
items and leaves nothing, and the last leaves the script's result. So a
word has one script when it is not last and another when it is:

| Word | Not last | Last |
|---|---|---|
| `sig k` | `<k> OP_CHECKSIGVERIFY` | `<k> OP_CHECKSIG` |
| `older n` | `<n> OP_CHECKSEQUENCEVERIFY OP_DROP` | `<n> OP_CHECKSEQUENCEVERIFY` |
| `after n` | `<n> OP_CHECKLOCKTIMEVERIFY OP_DROP` | `<n> OP_CHECKLOCKTIMEVERIFY` |
| `sha256 h` | `OP_SIZE <32> OP_EQUALVERIFY OP_SHA256 <h> OP_EQUAL OP_VERIFY` | the same without `OP_VERIFY` |
| `hash256 h` | `OP_SIZE <32> OP_EQUALVERIFY OP_HASH256 <h> OP_EQUAL OP_VERIFY` | the same without `OP_VERIFY` |
| `sha256Unsized h` | `OP_SHA256 <h> OP_EQUALVERIFY` | an error: it leaves no result |
| `hash256Unsized h` | `OP_HASH256 <h> OP_EQUALVERIFY` | an error: it leaves no result |

`older`, `after`, `sha256` and `hash256` are the words of
[chapter 2](02-conditions.md) with the same scripts and the same proofs
(`Frag.ofCond`, `Tail.ofCond`). `sha256Unsized` is the hash lock with no
`OP_SIZE` check, which the channel's revocation leaves use. A lock time
that ends a leaf leaves its operand as the result, so a leaf that ends in
`older 0` can never be spent; the `to_local` theorem carries `delay ≠ 0`
for that reason.

### Typed parameters

A `taproot` block takes `List UInt8` keys and returns an `Option`, `none`
when a key has the wrong length. A `merkleroot` block takes typed
parameters and returns a `Pq.Output`:

| Type | Is | Used by |
|---|---|---|
| `P521Key` | `Bytes 66` | `sig`, in a leaf of either kind |
| `ShrincsKey` | `Bytes 48` | `sig`, in a `pqc` or `hybrid` leaf |
| `Hash256` | `Bytes 32` | the hash locks |
| `LockValue` | `Fin (2 ^ 31)` | `older`, `after` |

The difference has a reason. The base-layer rule picks the signature
scheme from the key's length (`Script.Pq.keyScheme?`), so the length is
part of what `sig k` means: with the length in the type, the declaration
says which scheme checks each key, and a `sig` of a SHRINCS key in an
`ecc` leaf is an error when the block is elaborated and not a leaf that
can never be spent. With every operand typed, no length proof appears, the output is a
total function, and the theorems need no `= some d` hypothesis.

### What the block generates

| Name | What it is |
|---|---|
| `funding.Branch`, `funding.branch params`, `funding.mem_branches` | the branch names, each name's leaf (a `Pq.Leaf`), and that every name is listed, as for `taproot` |
| `funding params` | `Pq.Output.ofBranches (funding.branch params) .funding_ecc [.funding_hybrid]` |
| `funding.witness params rule br ctx signers preimages` | the witness spending the output through the leaf of branch `br`: the satisfier's items from signing oracles and preimages, then the leaf's script and proof |
| `funding.witness_sound` | that witness is accepted by the base-layer rule, with CLTV and CSV active and under `ShrincsItemSize`, when the leaf is not a disabled ECC leaf and the witness leaves room on the stack for the leaf's peak |
| `funding.spend` | under `Output.Binding`, an accepted spend is a spend of some branch's leaf, not a disabled ECC leaf, whose meaning holds on the stack items |
| `funding.spend_eccDisabled` | with ECC leaves disabled, that branch is a PQC leaf |
| `funding.spend_of_eval` | a branch whose meaning holds on stack items can be spent with them, under the same hypotheses as `funding.witness_sound` |

All of them instantiate lemmas of `Pq/Branches.lean`, proved once for any
list of branch names. `funding.spend` takes `(funding params).Binding rule`
and the flags CLTV and CSV, and concludes

```
∃ br proof stack,
  (funding.branch params br, proof) ∈ (funding params).proofs rule ∧
  wit = Pq.Output.witness stack (funding.branch params br) proof ∧
  ¬ ((funding.branch params br).kind = .ecc ∧ rule.eccDisabled = true) ∧
  (funding.branch params br).Eval (Pq.Output.leafEnv rule ctx (funding.branch params br)) stack
```

`Leaf.Eval` is the leaf's meaning on the stack items, read one requirement
at a time with `Leaf.eval_sigVerify_cons`, `Leaf.eval_hashVerify_cons`,
`Leaf.eval_lock_cons`, `Leaf.eval_hashLock_cons` and, for the last
requirement, `Leaf.eval_sig_nil`, `Leaf.eval_lock_nil` and
`Leaf.eval_hashLock_nil`. The examples use them to state who can spend in
full: `funding_spend_iff` says that, under the output's `Binding`, with
CLTV and CSV active and under `ShrincsItemSize`, a witness is accepted
exactly when ECC
leaves are enabled and it is one signature under `pAgg` with
`funding_ecc`'s script and proof, or it is signatures under `pq2`, `pq1`
and `pAgg` with `funding_hybrid`'s script and proof.

A spend through one branch, from `Tests/PqSurface.lean`:

```lean4
def spendFunding (rule : Script.Pq.Rule) (br : funding.Branch) (holds : List (List UInt8)) :
    Option Bool :=
  spendBy rule fundingOut (fun ctx => funding.witness pAgg pq1 pq2 rule br ctx (signers holds) [])
    "feffffff" "00000000"

#guard spendFunding rule .funding_ecc [pAgg.val] == some true
#guard spendFunding rule .funding_hybrid [pAgg.val, pq1.val, pq2.val] == some true
-- A missing SHRINCS key: no witness.
#guard spendFunding rule .funding_hybrid [pAgg.val, pq1.val] == none
-- ECC leaves disabled: the ECC branch is refused and the hybrid branch is taken.
#guard spendFunding rule.disableEcc .funding_ecc [pAgg.val] == some false
#guard spendFunding rule.disableEcc .funding_hybrid [pAgg.val, pq1.val, pq2.val] == some true
```

### The core form

The block elaborates to a `Pq.Output` whose leaves are written with the
fragment constructors of `LeanScript/Pq`. The same funding output by hand,
with the length proofs the typed keys carry:

```lean4
theorem funding_eq_core (pAgg : P521Key) (pq1 pq2 : ShrincsKey) :
    funding pAgg pq1 pq2 =
      ⟨.branch (.leaf ⟨.ecc, [], Tail.p521 pAgg.val pAgg.property⟩)
        (.leaf ⟨.pqc, [Frag.p521 pAgg.val pAgg.property, Frag.shrincs pq1.val pq1.property],
          Tail.shrincs pq2.val pq2.property⟩)⟩ := rfl
```

The proof is `rfl`, so every theorem about `Pq.Output` and `Pq.Leaf`
applies to a block as it stands (`Pq.Output.verifyOutput_iff`,
`Pq.Leaf.executeLeaf_iff`, `Pq.Output.verifyOutput_of_signed`).
`Examples/PqOfferedHtlc.lean` is a third output, the channel's offered
HTLC, with six leaves and both hash locks. `Examples/PqToLocalSpend.lean`
and `Examples/PqOfferedHtlcSpend.lean` state who can spend the `to_local`
and offered HTLC outputs, leaf by leaf.

A base-layer output cannot yet be the output of a `machine` state
([chapter 4](04-machines.md)). A machine step is enforced by a covenant
opcode, and the base-layer rule has none; the state is committed by
tweaking an internal key, and a base-layer output has no key.

## What to hold on to

- An output is a `TapOutput exec` with `d.compile = some (odd, q)`. Its
  on-chain form is `TapOutput.scriptPubKey q`, or `d.txOut amount`.
- Reasoning about spends uses `holds_of_verifyScript`, or `accepted_cases`
  with collisions kept, or `scriptPath_of_verifyScript` for unspendable key
  paths, under `CommitmentBinding`.
- Producing spends uses `InputPlan.ofOutput` or a custom producer, then
  `assemble`, with `scriptCheck_assemble` for the whole transaction.
- A base-layer output is a `merkleroot` block: a `taproot` block with no
  key line, a leaf kind per branch and typed parameters. Its theorems are
  under `Output.Binding`, and the base layer is a proposal.
- A program leaf for an extended interpreter supplies a leaf for that
  interpreter's rule, and the tree theorems apply once the extended rule is
  shown equal to `verifyTaprootRun` (chapter 4).

Next: [4. State machines](04-machines.md).
