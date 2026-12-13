# 9. A case study: post-quantum channel outputs

This chapter takes the outputs of a real protocol from the prose of its
specification to a machine-checked statement of who can spend them. The
protocol is a post-quantum Lightning channel
([Roasbeef/pq-lightning-channels](https://github.com/Roasbeef/pq-lightning-channels)),
and the tool is the `merkleroot` block. The chapter uses three of the
channel's outputs: the funding output, `to_local` and the offered HTLC.

It needs chapters 1 to 3. Where a `merkleroot` block behaves like a
`taproot` block, the chapter says so and does not repeat chapter 3.

## The output type, and what this chapter does not claim

The channel is built on a proposed output type for Bitcoin. An output of
this type commits to the Merkle root of a tree of scripts and to nothing
else: there is no internal key and no key path. Each leaf of the tree is
one of two kinds. An ECC leaf checks signatures under P-521 keys. A PQC
leaf checks signatures under P-521 keys and under SHRINCS keys, a
hash-based scheme. The rule can disable ECC leaves, after which only PQC
leaves can be spent.

**The output type is a proposal with no BIP text.** `BtcLean/Script/Pq` is
a model of it, and every form the proposal does not fix is an assumption
of the model, listed in
[`BtcLean/Script/Pq/README.md`](../../BtcLean/Script/Pq/README.md). The
channel is a proposal as well. **Nothing in this chapter is a security
proof**, of the output type, of the signature schemes or of the channel.
Every theorem below has the form "if the rule accepts this witness, then
the witness contains these items". None says who is able to produce such a
witness. The section [Hypotheses](#hypotheses-and-what-they-mean) says what
a reader has to add to get from one to the other.

## From prose to a block

The channel specification states the funding output this way
([document 3](https://github.com/Roasbeef/pq-lightning-channels/blob/main/docs/spec/03-transactions-and-scripts.md),
section 3, rules FO3 to FO5): the tree has two leaves, both at depth 1.
`funding_ecc` is an ECC leaf with the script `<P_agg> OP_CHECKSIG`.
`funding_hybrid` is a PQC leaf with the script

```
<P_agg> OP_CHECKSIGVERIFY
<pq_funding_1> OP_CHECKSIGVERIFY
<pq_funding_2> OP_CHECKSIG
```

`P_agg` is the two nodes' aggregate P-521 key, and `pq_funding_1` and
`pq_funding_2` are their SHRINCS keys. The root is the branch of the two
leaves.

As a `merkleroot` block (`Examples/PqFunding.lean`):

```lean4
merkleroot funding (pAgg : P521Key) (pq1 pq2 : ShrincsKey) where
  | ecc    funding_ecc    => sig pAgg
  | hybrid funding_hybrid => sig pAgg, sig pq1, sig pq2
```

The block has a name, typed parameters and one line per leaf. A line is a
kind word, the leaf's name and its requirement list. The translation from
the specification is one line per leaf and one requirement per check. The
rest of this section explains each part.

### Kinds

| Kind word | Leaf | Checked when the block is elaborated |
|---|---|---|
| `ecc` | an ECC leaf | every `sig` takes a P-521 key |
| `pqc` | a PQC leaf | nothing more |
| `hybrid` | a PQC leaf | the leaf has a `sig` of a P-521 key and a `sig` of a SHRINCS key |

`ecc` and `pqc` are the model's two leaf kinds (`Script.Pq.LeafKind`).
`hybrid` is the channel specification's word for a PQC leaf that checks
both key types. It elaborates to the same leaf as `pqc` and adds one
check, so a leaf that a SHRINCS signature alone, or a P-521 signature
alone, could spend is not written as `hybrid` by mistake. The errors, from
`Tests/PqSurface.lean`:

```lean4
/--
error: a SHRINCS key cannot be checked in an ECC leaf: an ECC leaf checks P-521 keys only. Write the leaf as `hybrid` or `pqc`.
-/
#guard_msgs in
merkleroot shrincsInEccLeaf (q : ShrincsKey) where
  | ecc only => sig q

/--
error: a hybrid leaf checks at least one P-521 key and at least one SHRINCS key; write `pqc` for a PQC leaf that does not
-/
#guard_msgs in
merkleroot notHybrid (q : ShrincsKey) where
  | hybrid only => sig q
```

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

The difference has a reason. The base-layer rule uses the same signature
opcodes for both schemes and picks the scheme from the key's length
(`Script.Pq.keyScheme?`): 66 bytes is P-521 and 48 bytes, in a PQC leaf, is
SHRINCS. So the length is part of what `sig k` means. With the length in
the type, the declaration `(pAgg : P521Key) (pq1 pq2 : ShrincsKey)` says
which scheme checks each key, and `sig pq1` in an `ecc` leaf is an error
when the block is elaborated and not a leaf that can never be spent. With
every operand typed, no length proof appears, the output is a total
function, and the theorems need no `= some d` hypothesis.

A value of a typed parameter is the bytes with a proof of their length,
read back with `.val`. From `Tests/PqBase.lean`:

```lean4
/-- The aggregate P-521 key. -/
def pAgg : P521Key := ⟨List.replicate 66 2, by decide⟩
```

### Requirements, in script order

A requirement list is the script, read left to right. A base-layer leaf is
a straight line with no `OP_IF`: every requirement but the last consumes
its witness items and leaves nothing, and the last leaves the script's
result. So a word has one script when it is not last and another when it
is:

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
[chapter 2](02-conditions.md) with the same scripts and the same proofs.
`sha256Unsized` is the hash lock with no `OP_SIZE` check, which the
channel's revocation leaves use.

Three consequences of the order:

- The order of the requirements is the order of the checks in the script,
  so it decides the bytes. `sig pAgg, sig pq1, sig pq2` and `sig pq1, sig
  pAgg, sig pq2` are different scripts with different roots.
- The witness is in the opposite order. The first requirement reads the
  top of the stack, which is the last item before the script. The witness
  of `funding_hybrid` is `<pq_sig_2> <pq_sig_1> <sig>`, bottom first.
- A lock time that ends a leaf leaves its operand as the result, so a leaf
  that ends in `older 0` can never be spent. The `to_local` theorem below
  carries `delay ≠ 0` for that reason.

### Tree shape

Each named branch is one leaf, and the leaves go into a balanced tree in
the order written. Two leaves form one tree branch. Four leaves are two
tree branches of two. Three leaves are the first leaf and a branch of the other two. A
branch hash sorts its two children, so the side a subtree is on does not
change the root. Which leaves share a branch does. The offered HTLC below
shows how to get a specification's grouping from the order of the lines.
Nothing proved depends on the shape. A weighted tree is written as a
`Pq.Output` term by hand.

## Seeing what you wrote

`#explain` and `#script` read the elaborated leaves, as they do for a
`policy`. From `Tests/PqSurface.lean`:

```lean4
/--
info: funding_ecc (ECC leaf): pAgg signs
funding_hybrid (PQC leaf): pAgg signs; pq1 signs; pq2 signs
-/
#guard_msgs in
#explain funding

/--
info: leaf funding_ecc (ECC): <pAgg> OP_CHECKSIG
leaf funding_hybrid (PQC): <pAgg> OP_CHECKSIGVERIFY <pq1> OP_CHECKSIGVERIFY <pq2> OP_CHECKSIG
-/
#guard_msgs in
#script funding
```

Compare the `#script` lines with the specification's scripts above. They
are the same. This comparison is the first check to make on a new block.
A `hybrid` leaf prints as `PQC` because that is its kind in the model.

For concrete keys the script is bytes. `Tests/PqBook.lean` checks them for
the test keys of `Tests/PqBase.lean`:

```lean4
-- `funding_ecc`: a 66-byte push, the key, `OP_CHECKSIG`.
#guard (fundingEcc pAgg pq1 pq2).script == [0x42] ++ pAgg.val ++ [0xac]
-- `funding_hybrid`: each key is pushed and checked; `0xad` is `OP_CHECKSIGVERIFY`.
#guard (fundingHybrid pAgg pq1 pq2).script ==
  [0x42] ++ pAgg.val ++ [0xad, 0x30] ++ pq1.val ++ [0xad, 0x30] ++ pq2.val ++ [0xac]
-- The output script: the witness version (`OP_2` under the test rule), a 32-byte push, the root.
#guard fundingOut.scriptPubKey rule == [0x52, 0x20] ++ fundingOut.root rule
#guard (fundingOut.root rule).length == 32
```

`fundingEcc` and `fundingHybrid` are the two leaves
(`funding.branch pAgg pq1 pq2 .funding_ecc` and `.funding_hybrid`). The
lengths hold for every choice of keys, as theorems of
`Examples/PqFunding.lean`:

```lean4
/-- `funding_ecc` is 68 bytes. -/
theorem fundingEcc_script_length : (fundingEcc pAgg pq1 pq2).script.length = 68 := by
```

```lean4
/-- `funding_hybrid` is 168 bytes. -/
theorem fundingHybrid_script_length :
    (fundingHybrid pAgg pq1 pq2).script.length = 168 := by
```

68 and 168 are the figures the specification's size appendix states. The
output script is 34 bytes and each leaf's proof is 33 bytes (the leaf
version and one sibling hash), by `#guard` in `Tests/PqBase.lean`.

The output script and the root take a `rule` argument. `Script.Pq.Rule`
holds what the proposal has not fixed: the witness version, the two
leaf-version bytes, whether ECC leaves are disabled, and the two signature
verification functions. Every definition and theorem is stated for an
arbitrary rule. The tests use a rule with witness version 2 and toy
verification functions.

## What the block generates

| Name | What it is |
|---|---|
| `funding.Branch` | the branch names as a type, with constructors `.funding_ecc` and `.funding_hybrid` |
| `funding.branch params` | each name's leaf, a `Pq.Leaf` |
| `funding.mem_branches` | every name is in the list of names |
| `funding params` | the output, `Pq.Output.ofBranches (funding.branch params) .funding_ecc [.funding_hybrid]` |
| `funding.witness params rule br ctx signers preimages` | the witness spending the output through the leaf of branch `br`: the satisfier's items from signing oracles and preimages, then the leaf's script and proof |
| `funding.witness_sound` | that witness is accepted by the base-layer rule, with CLTV and CSV active and under `ShrincsItemSize`, when the leaf is not a disabled ECC leaf and the witness leaves room on the stack for the leaf's peak |
| `funding.spend` | under `Output.Binding`, an accepted spend is a spend of some branch's leaf, not a disabled ECC leaf, whose meaning holds on the stack items |
| `funding.spend_eccDisabled` | with ECC leaves disabled, that branch is a PQC leaf |
| `funding.spend_of_eval` | a branch whose meaning holds on stack items can be spent with them, under the same hypotheses as `funding.witness_sound` |

All of the theorems instantiate lemmas of `Pq/Branches.lean`, proved once
for any list of branch names. Nothing is proved per output.

### The core form

The block elaborates to a `Pq.Output` whose leaves are written with the
fragment constructors of `LeanScript/Pq`: a leaf is its kind, a list of
verify fragments (`Frag`) and a final fragment (`Tail`). The same funding
output by hand, with the length proofs the typed keys carry
(`Examples/PqFunding.lean`):

```lean4
theorem funding_eq_core (pAgg : P521Key) (pq1 pq2 : ShrincsKey) :
    funding pAgg pq1 pq2 =
      ⟨.branch (.leaf ⟨.ecc, [], Tail.p521 pAgg.val pAgg.property⟩)
        (.leaf ⟨.pqc, [Frag.p521 pAgg.val pAgg.property, Frag.shrincs pq1.val pq1.property],
          Tail.shrincs pq2.val pq2.property⟩)⟩ := rfl
```

The proof is `rfl`, so every theorem about `Pq.Output` and `Pq.Leaf`
applies to a block as it stands: `Pq.Leaf.executeLeaf_iff` (a leaf's
execution accepts a stack exactly when the leaf's meaning holds on it),
`Pq.Output.verifyOutput_iff` (the output-level statement the generated
theorems instantiate) and `Pq.Output.verifyOutput_of_signed` (the
satisfier's stack from oracle-signed material is accepted).

### A witness for a branch, by name

`funding.witness` takes the branch, the spend (`ctx`: the transaction, the
input index and the outputs spent), one signing oracle per scheme
(`Pq.Signers`) and the preimages the spender knows. It returns `none` when
an oracle does not hold a key or a preimage is missing. From
`Tests/PqBook.lean`:

```lean4
def fundingWitness (br : funding.Branch) (holds : List (List UInt8)) :
    Option (List (List UInt8)) := do
  let (ctx, _) ← spend rule fundingOut "feffffff" "00000000"
  funding.witness pAgg pq1 pq2 rule br ctx (signers holds) []

-- The ECC branch: one P-521 signature, the script, the proof.
#guard (fundingWitness .funding_ecc [pAgg.val]).map (·.map List.length) == some [132, 68, 33]
-- The hybrid branch: the SHRINCS items for `pq2` and `pq1` (a toy 640-byte signature and the
-- hash-type byte), the P-521 signature, the script, the proof.
#guard (fundingWitness .funding_hybrid [pAgg.val, pq1.val, pq2.val]).map (·.map List.length) ==
  some [641, 641, 132, 168, 33]
```

The 640 bytes are the toy scheme's, not SHRINCS's. The model appends one
hash-type byte to every SHRINCS item, which is one of its assumptions.

`Tests/PqSurface.lean` has `spendFunding rule br holds`, which builds
that witness with oracles holding the listed keys and runs it through
`Script.Pq.verifyScript` with every consensus flag:

```lean4
#guard spendFunding rule .funding_ecc [pAgg.val] == some true
#guard spendFunding rule .funding_hybrid [pAgg.val, pq1.val, pq2.val] == some true
-- A missing SHRINCS key: no witness.
#guard spendFunding rule .funding_hybrid [pAgg.val, pq1.val] == none
-- ECC leaves disabled: the ECC branch is refused and the hybrid branch is taken.
#guard spendFunding rule.disableEcc .funding_ecc [pAgg.val] == some false
#guard spendFunding rule.disableEcc .funding_hybrid [pAgg.val, pq1.val, pq2.val] == some true
```

### Reading the spend theorem

`funding.spend` takes the output's `Binding`, the flags CLTV and CSV, and a
witness that `verifyOutput` accepts for the output's root. Its statement,
written out in `Tests/PqBook.lean`:

```lean4
example (rule : Script.Pq.Rule) (hbind : (funding pAgg pq1 pq2).Binding rule) {flags : Flags}
    (hcltv : flags.checkLockTimeVerify = true) (hcsv : flags.checkSequenceVerify = true)
    (ctx : SpendContext) {wit : List (List UInt8)}
    (h : Script.Pq.verifyOutput rule flags ctx wit ((funding pAgg pq1 pq2).root rule) = .ok ()) :
    ∃ br proof stack,
      (funding.branch pAgg pq1 pq2 br, proof) ∈ (funding pAgg pq1 pq2).proofs rule ∧
      wit = Output.witness stack (funding.branch pAgg pq1 pq2 br) proof ∧
      ¬ ((funding.branch pAgg pq1 pq2 br).kind = .ecc ∧ rule.eccDisabled = true) ∧
      (funding.branch pAgg pq1 pq2 br).Eval
        (Output.leafEnv rule ctx (funding.branch pAgg pq1 pq2 br)) stack :=
  funding.spend rule hbind hcltv hcsv ctx h
```

Read it one conjunct at a time. There is a branch `br`. The witness is
stack items, that branch's script and its proof. The branch is not an ECC
leaf under a rule that disables them. And the leaf's meaning, `Leaf.Eval`,
holds on the stack items under the answers of this spend.

`Leaf.Eval` is unfolded one requirement at a time, with one lemma per
fragment:

| Requirement | Not last | Last |
|---|---|---|
| `sig k` | `Leaf.eval_sigVerify_cons` | `Leaf.eval_sig_nil` |
| `older n`, `after n` | `Leaf.eval_lock_cons` | `Leaf.eval_lock_nil` |
| `sha256 h`, `hash256 h` | `Leaf.eval_hashLock_cons` | `Leaf.eval_hashLock_nil` |
| `sha256Unsized h`, `hash256Unsized h` | `Leaf.eval_hashVerify_cons` | |

For `funding_hybrid` that gives (`Examples/PqFunding.lean`):

```lean4
theorem fundingHybrid_eval {env : Env} {w : List (List UInt8)} :
    (fundingHybrid pAgg pq1 pq2).Eval env w ↔
      ∃ s0 s1 s2, w = [s0, s1, s2] ∧ s0 ≠ [] ∧ env.sigOk s0 pAgg.val = true ∧
        s1 ≠ [] ∧ env.sigOk s1 pq1.val = true ∧ s2 ≠ [] ∧ env.sigOk s2 pq2.val = true := by
  constructor
  · intro h
    obtain ⟨s0, wr, rfl, n0, k0, h⟩ := Pq.Leaf.eval_sigVerify_cons.mp h
    obtain ⟨s1, wr, rfl, n1, k1, h⟩ := Pq.Leaf.eval_sigVerify_cons.mp h
    obtain ⟨s2, rfl, n2, k2⟩ := Pq.Leaf.eval_sig_nil.mp h
    exact ⟨s0, s1, s2, rfl, n0, k0, n1, k1, n2, k2⟩
```

The leaf accepts exactly three non-empty items, and the spend's signature
check (`env.sigOk`) accepts the first under `pAgg`, the second under `pq1`
and the third under `pq2`. The lines shown are the direction from the
leaf's meaning to the items, one `obtain` per requirement. The other
direction is in the file. The method is the same for every leaf: case on
the branch, then unfold the requirements one at a time.

`funding_spend_iff` puts the two leaves together. Under the output's
`Binding`, with CLTV and CSV active and under `ShrincsItemSize`, the rule
accepts a witness for the funding output's root exactly in two cases.
Either ECC leaves are enabled and the witness is one signature item
accepted under `pAgg`, then `funding_ecc`'s script and proof. Or the
witness is three signature items, accepted under `pq2`, `pq1` and `pAgg` in
witness order, then `funding_hybrid`'s script and proof. That is the
statement of who can spend, in the sense of what an accepted witness
contains.

### With ECC leaves disabled

The property that motivates the output type is the corollary
(`Examples/PqFunding.lean`):

```lean4
theorem funding_disabled_spend {pAgg : P521Key} {pq1 pq2 : ShrincsKey} (rule : Rule)
    (hdis : rule.eccDisabled = true)
    (hbind : (funding pAgg pq1 pq2).Binding rule) {flags : Flags}
    (hcltv : flags.checkLockTimeVerify = true) (hcsv : flags.checkSequenceVerify = true)
    (hsize : ShrincsItemSize rule) (ctx : SpendContext) {wit : List (List UInt8)}
    (h : verifyOutput rule flags ctx wit ((funding pAgg pq1 pq2).root rule) = .ok ()) :
    ∃ proof s0 s1 s2,
      wit = [s2, s1, s0, (fundingHybrid pAgg pq1 pq2).script, proof] ∧
      (Output.leafEnv rule ctx (fundingHybrid pAgg pq1 pq2)).sigOk s0 pAgg.val =
        true ∧
      (Output.leafEnv rule ctx (fundingHybrid pAgg pq1 pq2)).sigOk s1 pq1.val =
        true ∧
      (Output.leafEnv rule ctx (fundingHybrid pAgg pq1 pq2)).sigOk s2 pq2.val =
        true := by
```

Once the rule disables ECC leaves, every accepted spend of the funding
output carries an item accepted under each party's SHRINCS key as well as
one under the aggregate key. It does not say that a P-521 forger cannot
spend. It says that a spend with no accepted SHRINCS items is not
accepted.

## A richer output: `to_local`

The specification's `to_local` output (section 4.1) has four leaves, a
delay leaf and a revocation leaf in each kind:

| Leaf | Kind | Script |
|---|---|---|
| `to_local_delay_ecc` | ECC | `<local_delayedpubkey> OP_CHECKSIGVERIFY <to_self_delay> OP_CHECKSEQUENCEVERIFY` |
| `to_local_revoke_ecc` | ECC | `<revocation_pubkey> OP_CHECKSIG` |
| `to_local_delay_hybrid` | hybrid | `<local_delayedpubkey> OP_CHECKSIGVERIFY <local_pq_delayed_key> OP_CHECKSIGVERIFY <to_self_delay> OP_CHECKSEQUENCEVERIFY` |
| `to_local_revoke_hybrid` | hybrid | `<revocation_pubkey> OP_CHECKSIGVERIFY OP_SHA256 <per_commitment_hash> OP_EQUALVERIFY <remote_pq_revocation_key> OP_CHECKSIG` |

The block (`Examples/PqToLocal.lean`):

```lean4
merkleroot toLocal (delayed revocation : P521Key) (pqDelayed pqRevocation : ShrincsKey)
    (delay : LockValue) (revHash : Hash256) where
  | ecc    delay_ecc     => sig delayed, older delay
  | ecc    revoke_ecc    => sig revocation
  | hybrid delay_hybrid  => sig delayed, sig pqDelayed, older delay
  | hybrid revoke_hybrid => sig revocation, sha256Unsized revHash, sig pqRevocation
```

Three things are new. `older delay` is last in the delay leaves, so it is
`<delay> OP_CHECKSEQUENCEVERIFY` with no `OP_DROP`, as the specification
has it. `sha256Unsized revHash` is the hash lock of the hybrid revocation
leaf, which checks no size. And the four leaves, in this order, give the
specification's tree: the ECC leaves under one branch and the hybrid
leaves under the other. The views, from `Tests/PqSurface.lean`:

```lean4
/--
info: delay_ecc (ECC leaf): delayed signs; the input's relative lock time is at least delay
revoke_ecc (ECC leaf): revocation signs
delay_hybrid (PQC leaf): delayed signs; pqDelayed signs; the input's relative lock time is at least delay
revoke_hybrid (PQC leaf): revocation signs; reveal a SHA-256 preimage of revHash, of any size; pqRevocation signs
-/
#guard_msgs in
#explain toLocal

/--
info: leaf delay_ecc (ECC): <delayed> OP_CHECKSIGVERIFY <delay> OP_CHECKSEQUENCEVERIFY
leaf revoke_ecc (ECC): <revocation> OP_CHECKSIG
leaf delay_hybrid (PQC): <delayed> OP_CHECKSIGVERIFY <pqDelayed> OP_CHECKSIGVERIFY <delay> OP_CHECKSEQUENCEVERIFY
leaf revoke_hybrid (PQC): <revocation> OP_CHECKSIGVERIFY OP_SHA256 <revHash> OP_EQUALVERIFY <pqRevocation> OP_CHECKSIG
-/
#guard_msgs in
#script toLocal
```

A module of the library declares one type, and a block declares its
`Branch` type. So the theorems about `toLocal` are in a second module,
`Examples/PqToLocalSpend.lean`, which bundles the six parameters in a
record `ToLocal` and proves:

- The script lengths: 72, 68, 122 and 153 bytes, the specification's
  figures. The two delay leaves take the hypothesis `128 ≤ delay < 32768`,
  a delay that is pushed as a two-byte number.
- `ToLocal.delayEcc_eval` and the three after it: the stack each leaf
  accepts. The delay leaves end in a lock time, so their meaning includes
  `delay ≠ 0` and `env.sequenceOk delay`, the script's comparison of the
  delay with the input's sequence.
- `ToLocal.spend_iff`: who can spend. The rule accepts a witness exactly
  in four cases: an item accepted under the delayed key, after the delay;
  an item accepted under the revocation key; items accepted under the
  delayed key and the post-quantum delayed key, after the delay; or an
  item accepted under the revocation key, a preimage of the
  per-commitment hash and an item accepted under the post-quantum
  revocation key. The two ECC cases require ECC leaves to be enabled.

The tests spend each branch, and fail one block short of the delay
(`Tests/PqSurface.lean`):

```lean4
#guard spendToLocal rule .delay_ecc [] "90000000" == some true
#guard spendToLocal rule .revoke_ecc [] "feffffff" == some true
#guard spendToLocal rule .delay_hybrid [] "90000000" == some true
#guard spendToLocal rule .revoke_hybrid [[1, 2, 3]] "feffffff" == some true
-- One block short of the delay.
#guard spendToLocal rule .delay_ecc [] "8f000000" == none
#guard spendToLocal rule .delay_hybrid [] "8f000000" == none
```

The delay is 144 blocks and the sequence is written as little-endian hex,
so `90000000` is 144 and `8f000000` is 143.

## Six leaves: the offered HTLC

The specification's offered HTLC output (section 4.4) has a timeout leaf,
a success leaf and a revocation leaf in each kind. The success leaves
check `OP_SIZE 32 OP_EQUALVERIFY OP_SHA256 <payment_hash> OP_EQUAL` at
their end, which is the `sha256` word in the last position. The block
(`Examples/PqOfferedHtlc.lean`):

```lean4
merkleroot offeredHtlc (localHtlc remoteHtlc revocation : P521Key)
    (localPqHtlc remotePqHtlc remotePqPayment remotePqRevocation : ShrincsKey)
    (paymentHash revHash : Hash256) where
  | ecc    revoke_ecc     => sig revocation
  | ecc    timeout_ecc    => sig localHtlc, sig remoteHtlc
  | ecc    success_ecc    => sig remoteHtlc, sha256 paymentHash
  | hybrid revoke_hybrid  => sig revocation, sha256Unsized revHash, sig remotePqRevocation
  | hybrid timeout_hybrid => sig localHtlc, sig localPqHtlc, sig remoteHtlc, sig remotePqHtlc
  | hybrid success_hybrid => sig remoteHtlc, sig remotePqPayment, sha256 paymentHash
```

The order of the lines matters here. The specification's tree (rule HT1)
puts the timeout and success leaves under one branch and the revocation
leaf beside that branch, in each half. The block builds a balanced tree in
the order written, which for three leaves is the first leaf beside a
branch of the other two. So each half lists the revocation leaf first. The
proof lengths confirm the depths, from `Tests/PqSurface.lean`:

```lean4
-- The revocation leaves are at depth 2 and the others at depth 3.
#guard (htlc.output.proofs rule).map (·.2.length) == [65, 97, 97, 65, 97, 97]
```

The timeout leaves hold no lock time. The delay is the lock time of the
HTLC-timeout transaction that both HTLC keys sign, so it is a property of
a signed transaction and not of this script.

`Examples/PqOfferedHtlcSpend.lean` reads the output leaf by leaf, as for
`to_local`: the six script lengths (136, 107, 68, 236, 157 and 153 bytes),
the stack each leaf accepts, and `OfferedHtlc.spend`, which lists the six
spends the rule accepts.

### A property a designer cares about

A node that forwards a payment offers an HTLC on its outgoing channel and
relies on this: if the output is taken through neither a timeout leaf nor
a revocation leaf, the spend shows the payment preimage, which the node
then uses on its incoming channel. In the script's terms, the two revocation leaves check the
revocation key, the two timeout leaves check the local HTLC key, and only
the two success leaves check neither. Both success leaves check a 32-byte
preimage of the payment hash.

`Examples/PqOfferedHtlcPreimage.lean` states that. Two definitions say
what a witness contains:

```lean4
/-- The witness holds a 32-byte SHA-256 preimage of the payment hash. -/
def RevealsPreimage (wit : List (List UInt8)) : Prop :=
  ∃ x ∈ wit, x.length = 32 ∧ Sha256.sha256 x = p.paymentHash.val

/-- The witness holds a non-empty item that the spend accepts as a signature
under the key, in the signature check of one of the output's leaves. -/
def SignedBy (rule : Rule) (ctx : SpendContext) (wit : List (List UInt8)) (key : List UInt8) :
    Prop :=
  ∃ l ∈ p.output.leaves, ∃ s ∈ wit, s ≠ [] ∧ (Output.leafEnv rule ctx l).sigOk s key = true
```

and the theorem follows from the spend theorem by a case split with one
line per leaf:

```lean4
theorem preimage_or_signed (rule : Rule) (hbind : p.output.Binding rule) {flags : Flags}
    (hcltv : flags.checkLockTimeVerify = true) (hcsv : flags.checkSequenceVerify = true)
    (ctx : SpendContext) {wit : List (List UInt8)}
    (h : verifyOutput rule flags ctx wit (p.output.root rule) = .ok ()) :
    p.RevealsPreimage wit ∨ p.SignedBy rule ctx wit p.revocationKey.val ∨
      p.SignedBy rule ctx wit p.localHtlcKey.val := by
  rcases p.spend rule hbind hcltv hcsv ctx h with
    ⟨-, proof, sig, hmem, rfl, n, k⟩ | ⟨-, proof, s0, s1, hmem, rfl, n0, k0, -⟩ |
    ⟨-, proof, s, x, hmem, rfl, -, -, hx, hd⟩ | ⟨proof, s0, x, s1, hmem, rfl, n0, k0, -⟩ |
    ⟨proof, s0, s1, s2, s3, hmem, rfl, n0, k0, -⟩ |
    ⟨proof, s0, s1, x, hmem, rfl, -, -, -, -, hx, hd⟩
  · exact .inr (.inl ⟨_, Output.mem_leaves_of_mem_proofs hmem, sig, by simp, n, k⟩)
  · exact .inr (.inr ⟨_, Output.mem_leaves_of_mem_proofs hmem, s0, by simp, n0, k0⟩)
  · exact .inl ⟨x, by simp, hx, hd⟩
  · exact .inr (.inl ⟨_, Output.mem_leaves_of_mem_proofs hmem, s0, by simp, n0, k0⟩)
  · exact .inr (.inr ⟨_, Output.mem_leaves_of_mem_proofs hmem, s0, by simp, n0, k0⟩)
  · exact .inl ⟨x, by simp, hx, hd⟩
```

The six cases are the six leaves in the order of the block. The third and
the sixth are the success leaves, and they give the preimage. The others
give an item accepted under the revocation key or the local HTLC key.
`preimage_of_not_signed` is the form a protocol argument uses: an accepted
spend whose witness holds no item accepted under the revocation key and
none under the local HTLC key holds the preimage.

The statement has the limits of every statement here. The witness of a
confirmed transaction is public, so "is in the witness" means that whoever
sees the spend learns the preimage. Nothing says the spend is seen in
time, and nothing says who can make an item that is accepted under a key.

## Spending it as a transaction input

`funding.witness` needs the spend it signs for. In a real transaction that
is the transaction being built, so the witness function goes into an
`InputPlan` ([chapter 3](03-taproot.md)) as the witness producer, and
`assemble` builds the unsigned transaction, runs the producer on it and
returns the signed one. From `Tests/PqBook.lean`:

```lean4
/-- The transaction output paying 100,000 satoshis to the funding output. -/
def fundingTxOut (rule : Script.Pq.Rule) : Option TxOut :=
  (CountedList.ofList? (fundingOut.scriptPubKey rule)).map fun code => ⟨100000, ⟨code⟩⟩

/-- The plan of an input that spends the funding output through a named
branch: the outpoint, the sequence, the spent output, and the generated
witness function as the witness producer. -/
def fundingPlan (rule : Script.Pq.Rule) (br : funding.Branch) (holds : List (List UInt8)) :
    Option InputPlan := do
  let out ← fundingTxOut rule
  pure ⟨Tests.LeanScriptSurface.theOutpoint, 0xfffffffe, out,
    fun ctx => funding.witness pAgg pq1 pq2 rule br ctx (signers holds) []⟩

/-- Assemble a version 2 transaction that spends the funding output through
a branch to one payout, and check its input through `Script.Pq.verifyScript`
with every consensus flag. `none` when no witness is built. -/
def closeBy (rule : Script.Pq.Rule) (br : funding.Branch) (holds : List (List UInt8)) :
    Option Bool := do
  let plan ← fundingPlan rule br holds
  let tx ← assemble 2 0 [plan] [Tests.LeanScriptSurface.payout]
  pure (match Script.Pq.verifyScript rule Flags.all ⟨[plan.spent], 0, tx⟩ []
      plan.spent.scriptPubKey.code.val (tx.inputWitness 0) with
    | .ok () => true
    | .error _ => false)

#guard closeBy rule .funding_ecc [pAgg.val] == some true
#guard closeBy rule .funding_hybrid [pAgg.val, pq1.val, pq2.val] == some true
-- One party's SHRINCS key is missing: no witness, so no transaction.
#guard closeBy rule .funding_hybrid [pAgg.val, pq1.val] == none
-- ECC leaves disabled: the assembled ECC spend is refused and the hybrid spend is taken.
#guard closeBy rule.disableEcc .funding_ecc [pAgg.val] == some false
#guard closeBy rule.disableEcc .funding_hybrid [pAgg.val, pq1.val, pq2.val] == some true
```

The library has no `txOut` and no plan builder for a `Pq.Output` yet, so
the test writes the output and the plan by hand. The fourth `#guard` shows
that `funding.witness` builds a witness for an ECC leaf even under a rule
that disables ECC leaves. The rule refuses it.

### What the acceptance theorems show

`funding.witness_sound` says that a witness the function returns for a
spend `ctx` is accepted by `verifyOutput` for that spend. Applied to the
hybrid branch (`Tests/PqBook.lean`):

```lean4
example (rule : Script.Pq.Rule) {flags : Flags} (hcltv : flags.checkLockTimeVerify = true)
    (hcsv : flags.checkSequenceVerify = true) (hsize : ShrincsItemSize rule)
    {ctx : SpendContext} {signers : Signers} {wit : List (List UInt8)}
    (hw : funding.witness pAgg pq1 pq2 rule .funding_hybrid ctx signers [] = some wit)
    (hroom : wit.length + (fundingHybrid pAgg pq1 pq2).peak ≤ 1002) :
    Script.Pq.verifyOutput rule flags ctx wit ((funding pAgg pq1 pq2).root rule) = .ok () :=
  funding.witness_sound rule hcltv hcsv hsize hw (by simp [funding.branch]) hroom
```

It assumes nothing about the oracles. The satisfier keeps a signature only
when the leaf's check accepts it, so an oracle that returns a bad signature
gives `none`, not a rejected witness.

What it does not show:

| Not shown | Where it stands |
|---|---|
| That the witness has room on the stack | `hroom` is a hypothesis about the returned witness. For these outputs the witness is at most six items, and the stack limit is 1,000 elements |
| That the assembled transaction's input is accepted | `assemble` builds the witness against the unsigned transaction. The signature hash reads the transaction only through its body, so the verdict is the same for the signed one, but the library proves that for the consensus rule (`verifyScript_eq_of_body_eq`) and not for `verifyOutput`. The channel's package proves it (`verifyOutput_eq_of_body_eq`, `assemble_accepted` in `PqChain/Tx/Build.lean`) |
| Anything about `Script.Pq.verifyScript` beyond `verifyOutput` | `verifyScript_scriptPubKey_iff` splits the rule for an input into the consensus rule and `verifyOutput`. The consensus half is not characterised for a base-layer program. The `#guard`s above run both halves |
| That a signer exists | the oracles are inputs. No theorem says a party can sign |

## Hypotheses and what they mean

A reader who quotes a theorem of this chapter quotes its hypotheses with
it. There are four.

**`Output.Binding`.** The spend theorems take
`(funding pAgg pq1 pq2).Binding rule`:

```lean4
def Binding (d : Output) (rule : Rule) : Prop :=
  ∀ x ∈ d.tree.hashInputs (leafKey rule), ∀ y,
    TapTree.taggedHashOf y = TapTree.taggedHashOf x → y = x
```

No input that the tree's root computation hashes has a second preimage.
It is what makes "the proof walks to this root" imply "the script is a
leaf of this tree". It is stated only at the output's own hash inputs, it
is a hypothesis of each theorem and never an axiom, and it is an
idealisation. A hash function with 32-byte outputs and inputs of any
length has colliding inputs, so `Binding` is not something to prove about
SHA-256, and read literally it is expected to be false. It stands for "no
second preimage of these inputs is ever found". The proof gives it that
reading. It applies `Binding` to the inputs that the witness's own proof
walk hashes, so a spend that the rule accepts and that is not one of the
listed spends carries a second preimage of one of the tree's hash inputs,
and whoever made the spend has found one. The theorem under `Binding`
does not state this. `TapOutput` has a form that does, with the collision
as a named disjunct
([chapter 5](05-proving.md)). The base-layer output does not have it yet
([issue #59](https://github.com/Roasbeef/btclean/issues/59)). Only the
direction from an accepted spend to its contents needs `Binding`. The
direction from a leaf's meaning to acceptance (`funding.spend_of_eval`,
`funding.witness_sound`) does not.

**Signature verification is a parameter.** `rule.schemes.verifyP521` and
`rule.schemes.verifyShrincs` are functions `key → message → signature →
Bool` with no implementation and no assumed property. `env.sigOk s k =
true` in a theorem means what `Output.leafEnv_sigOk_iff` says: the key has
a scheme in the leaf's kind, the item splits into a hash type and a
signature, and the scheme's verification function accepts the signature
under the key on the signature hash of this spend for this leaf. The
theorems hold for every pair of functions, so they hold for the real
schemes once those are fixed. The repository's `Crypto/Shrincs` is not
connected to the rule.

**Unforgeability is never assumed.** It is not a field of the rule, not an
axiom and not a hypothesis of any theorem here. This is why the chapter
says "an item accepted under the key" and not "signed by the key's
holder".

**`ShrincsItemSize`.** An accepted SHRINCS signature is at least 49 bytes,
so its item pays for its own validation weight. In the generated theorems
it is a hypothesis of the direction "the meaning holds, so the spend is
accepted" only. `funding_disabled_spend` above takes it because it is
derived from `funding_spend_iff`, which states both directions.

The flags CLTV and CSV are hypotheses too, as in chapter 1.

### From "contains a signature" to "only the holder can spend"

`funding_disabled_spend` concludes that the witness holds an item accepted
under `pq1`. To read that as "the first party approved this spend", a
reader adds, from outside the library:

1. Unforgeability of the scheme for that key: an item that verifies under
   the key on a message was made by the key's holder for that message.
2. What the message is. The signature hash is BIP341's with BIP342's
   extension, so it commits to the leaf, and under `SIGHASH_DEFAULT` to
   the whole transaction and the outputs spent. The model accepts every
   hash type BIP341 defines for both schemes, and a signature with another
   hash type commits to less. Which hash type a signer uses is a signer
   policy, not a theorem.
3. That the 32-byte signature hash stands for the transaction: collision
   resistance of the signature hash's tagged hash.
4. `Binding`, as above, in the sense of "no second preimage is found".
5. That the base layer, once specified, is this model. The model's
   assumptions are in `BtcLean/Script/Pq/README.md`.

The channel's package writes item 1 as a hypothesis its statements name,
and its README has a section on how
([`docs/formal/chain/README.md`](https://github.com/Roasbeef/pq-lightning-channels/blob/main/docs/formal/chain/README.md),
"How a hypothesis like unforgeability is stated").

## Extending the vocabulary

A specification can have a script that no requirement word produces.
There are two levels of extension, and neither changes the library.

### A new word over an existing fragment

The command looks a requirement word up in two namespaces: `Pq.Verify` for
a requirement that is not last and `Pq.Final` for the last one. A word is
a definition there that returns a fragment. So a downstream file adds a
word by defining it. The library has the sized hash lock for the four
hash functions of `HashFn` (`Frag.hashLock fn digest`) and words for two
of them. BOLT 3's HTLC scripts use `OP_HASH160`. The word, from
`Tests/PqBook.lean`:

```lean4
namespace LeanScript.Pq.Verify

/-- A requirement word added outside the library: a 32-byte preimage whose
HASH160 is a 20-byte digest, the hash lock of BOLT 3's HTLC scripts. It is
the library's sized hash lock at a hash function the vocabulary does not
name, so it carries that fragment's proof. -/
def hash160 {kind : Script.Pq.LeafKind} (digest : Bytes 20) : Verify kind :=
  Frag.hashLock .hash160 digest.val digest.property

end LeanScript.Pq.Verify
```

and a block that uses it:

```lean4
merkleroot legacySuccess (remote : P521Key) (paymentHash160 : Bytes 20) where
  | ecc success => hash160 paymentHash160, sig remote

/--
info: success (ECC leaf): reveal the HASH160 preimage of paymentHash160; remote signs
-/
#guard_msgs in
#explain legacySuccess

/--
info: leaf success (ECC): OP_SIZE <0x20> OP_EQUALVERIFY OP_HASH160 <paymentHash160> OP_EQUAL OP_VERIFY <remote> OP_CHECKSIG
-/
#guard_msgs in
#script legacySuccess
```

The block's generated theorems cover the new leaf with no further proof,
because the fragment brought its own. Its meaning is read with the lemma
of the fragment the word stands for, `Leaf.eval_hashLock_cons`, and the
test file spends the output through the generated witness function. The
example shows the mechanism. It is not a recommendation: the channel's
specification checks `OP_SHA256` in full because a 160-bit hash is weak
against a quantum preimage search.

`Frag.ofCond` and `Tail.ofCond` go further on the same terms. They turn
any well-formed condition of [chapter 2](02-conditions.md) over the
standard primitives that has no signature opcode into a fragment, with
the proof the condition already has. `Frag.ofCond` takes a `.verify`
condition and `Tail.ofCond` a `.bool` one.

### A new fragment with its own proof

Some scripts are not conditions of chapter 2. The received HTLC output of
the channel starts its success leaves with

```
OP_SIZE <32> OP_EQUALVERIFY OP_SHA256 <payment_hash> OP_EQUALVERIFY
```

The `sha256` word in a position that is not last gives `OP_EQUAL
OP_VERIFY`, one byte longer, and a different root
([issue #61](https://github.com/Roasbeef/btclean/issues/61)). Matching the
specification's bytes needs a new fragment. A fragment is a record,
`Pq.Frag` (`Pq/Frag.lean`), so a downstream package supplies one:

| Field | What you write |
|---|---|
| `tokens` | the fragment's opcodes and pushes |
| `eval` | the witness items it accepts, as a proposition. For the fused check: one item, 32 bytes long, that hashes to the digest |
| `peak` | stack elements it needs above its items |
| `satisfy` | how to find the items from signatures and preimages |
| `direct` | no token is `OP_SUCCESSx` or `OP_CODESEPARATOR` |
| `satisfy_sound` | what `satisfy` returns is accepted by `eval` |
| `run_sound` | every successful run of the tokens consumed items that `eval` accepts and left the rest of the stack |
| `run_complete` | on items that `eval` accepts, the tokens run and leave the rest |

Proving the two run fields is most of the effort. They are proved against the base-layer
interpreter one token at a time, as [chapter 5](05-proving.md) describes.
`Pq/HashFrag.lean` is the model to copy: `hash_run_eq_ok_iff` is the run
of `OP_SHA256 <h> OP_EQUALVERIFY` in both directions in about sixty lines,
and `Frag.hashVerify` packages it. The fused check is that run after a
run of `OP_SIZE <32> OP_EQUALVERIFY`, joined with
`leafRunTokens_append_eq_ok`. It is too long to show here. The channel's
package defines it as `Frag.sizedHashVerify`, with the lemma
`Leaf.eval_sizedHashVerify_cons` for reading it, in
[`PqChain/Script/Frags.lean`](https://github.com/Roasbeef/pq-lightning-channels/blob/main/docs/formal/chain/PqChain/Script/Frags.lean).
A word in `Pq.Verify` over that fragment then makes it available in a
block, as `hash160` above.

The last requirement of a leaf is a `Pq.Tail`, a record of the same shape
whose `eval` also names the element the fragment leaves.

## Limits

- **No alternatives inside a leaf.** A leaf is a straight line. There is
  no `orIf` and no threshold over P-521 or SHRINCS checks, and `Policy` is
  not extended to the base layer
  ([issue #59](https://github.com/Roasbeef/btclean/issues/59)). An
  alternative is another leaf.
- **No machines.** A base-layer output cannot be the output of a `machine`
  state ([chapter 4](04-machines.md)). A machine step is enforced by a
  covenant opcode, and the base-layer rule has none. The state is
  committed by tweaking an internal key, and a base-layer output has no
  key. A machine whose steps are transactions signed in advance, as in a
  channel, is a different kind of step from the ones `machine` has
  ([issue #61](https://github.com/Roasbeef/btclean/issues/61)).
- **No collision-disjunct form.** The spend theorems take `Binding` as a
  hypothesis (issue #59).
- **No transaction layer.** No `txOut`, no plan builder and no assembly
  theorem for a `Pq.Output`, as the section on spending shows.
- **The kind check is on `sig` only.** A core constructor written directly
  in a block, such as `Frag.shrincs` in an `ecc` leaf, is not checked
  against the leaf kind (issue #61).
- **One block per library module.** A block declares a type, and the
  module audit allows one type per module. Test files are not audited.
- **The tree is balanced.** A weighted tree is a `Pq.Output` term.
- **The model's assumptions.** Among them: no annex, BIP341's signature
  hash for both schemes, a hash-type byte on every SHRINCS item, unknown
  key types fail, no 520-byte limit on witness items, and no signature
  operation count, standardness rule or block-level rule. The full list is
  in `BtcLean/Script/Pq/README.md`. There are no external test vectors,
  because there is no implementation to take them from. The tests check
  that the definitions execute and agree with each other.

## A full protocol modelled this way

[Roasbeef/pq-lightning-channels](https://github.com/Roasbeef/pq-lightning-channels)
is the channel these three outputs come from. Its Lean package,
[`docs/formal/chain`](https://github.com/Roasbeef/pq-lightning-channels/tree/main/docs/formal/chain),
requires btclean and builds on the examples of this chapter:

| Layer | Path | What it adds |
|---|---|---|
| Scripts | `PqChain/Script` | every output tree of the specification, including the received HTLC with the fused size check, each with its spend theorem, its ECC-disabled theorem and its script lengths |
| Transactions | `PqChain/Tx` | every transaction as a function returning a `Tx`, input plans for base-layer spends, and acceptance of assembled inputs |
| Properties | `PqChain/Props` | statements about the channel collected from the spend theorems: under which keys every accepted spend carries an accepted item, which spends wait for a lock, and what a spend puts on chain, such as `offeredHtlc_preimage` and `receivedHtlc_preimage` |

Its README states, as this chapter does, that none of it is a security
statement.

## What to hold on to

- A base-layer output is a `merkleroot` block: one line per leaf, a kind
  word, typed parameters, requirements in script order. Check it against
  the specification with `#script`.
- The block generates the output, a witness function by branch name and
  the spend theorems. Nothing is proved per output.
- To state who can spend, apply `name.spend`, case on the branch and
  unfold the requirements with the `Leaf.eval_…` lemmas. A protocol property is
  then a case split over the leaves.
- Every such statement is about what an accepted witness contains, under
  `Output.Binding`, for arbitrary verification functions. Unforgeability
  is the reader's to add.
- A script the words do not produce is a new word over an existing
  fragment, or a new `Pq.Frag` with its run proofs.

Back to the [book index](README.md).
