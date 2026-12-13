# BtcLean/Script/Pq

**The output type modelled here is a proposal with no BIP text. It is not
consensus, and nothing in this directory says it is secure.** The base
layer is the post-quantum output type sketched in Delving Bitcoin topic
3338: an output that commits to the root of a tree of scripts, with no key
path, whose leaves come in two versions. `BtcLean`'s consensus rule
(`Script/Spend`, `Consensus/`) is not changed by this directory. `Pq` is a
separate rule set, in namespace `BtcLean.Script.Pq`, written so that a
channel specification built on the proposal has an executable rule to be
checked against.

Because there is no specification, every form below that the proposal does
not fix is an assumption of this model. They are listed in full in
[Assumptions](#assumptions). When the base layer is specified, the model
changes with it.

## The rule

An output's script is `<version> <32-byte merkle root>` (`scriptPubKey`).
A spend's witness is the items the leaf script consumes, then the leaf
script, then the proof:

```text
<item 1> ... <item n> <leaf_script> <proof>
proof = leaf_version ‖ sibling_hash_1 ‖ … ‖ sibling_hash_k
```

`verifyOutput rule flags ctx witness program` is the rule for a spend:

1. Parse the proof (`MerkleProof.parse`): one byte of leaf version and a
   whole number of 32-byte hashes, at most 128.
2. Walk from the script's `TapLeaf` hash under the proof's leaf version to
   a root (`MerkleProof.root`, which is `Taproot.merkleRootOfPath` on
   `Taproot.tapLeafHash`) and require it to equal the program. There is no
   internal key and no tweak.
3. By the leaf version: an ECC leaf fails when the rule has ECC leaves
   disabled and otherwise runs; a PQC leaf runs; a leaf of any other
   version succeeds without running.
4. A leaf runs with `executeLeaf`: the `OP_SUCCESSx` pre-scan, the
   1,000-element limit on the initial stack, the script under the
   base-layer interpreter, and the requirement of exactly one true element
   at the end.

The base-layer interpreter (`leafStep`, `leafRun`) is the consensus
tapscript interpreter with one change. `OP_CHECKSIG`, `OP_CHECKSIGVERIFY`
and `OP_CHECKSIGADD` put every non-empty key to the leaf's signature
checker, where BIP342 asks only about 32-byte keys and lets every other
non-empty key pass. Every other opcode is handed to
`Interpreter.step` unchanged. Only the signature opcodes and the token
loop are restated here.

The signature check (`verifySignature`) reads the scheme off the key's
length in the leaf's kind (`keyScheme?`):

| Key length | ECC leaf | PQC leaf |
|---|---|---|
| 66 bytes | P-521 | P-521 |
| 48 bytes | fails | SHRINCS |
| any other | fails | fails |

It splits the signature item into a hash type and a signature (`sigItem`),
computes the signature hash (`sigMessage`: `Sighash.taproot` with the
script-path extension for this leaf), and asks the scheme's verification
function.

`verifyScript` is the rule for one input as a soft fork: the consensus
`Script.verifyScript` must accept, and for a base-layer witness program
`verifyOutput` must accept as well.

## What is a parameter

`Rule` carries everything the proposal has not fixed, so the model is
changed by supplying other values:

| Field | Meaning |
|---|---|
| `schemes.verifyP521` | P-521 Schnorr verification, `key → message → signature → Bool` |
| `schemes.verifyShrincs` | SHRINCS verification, same shape |
| `witnessVersion` | the output script's witness version, 2 to 16 |
| `eccLeafVersion`, `pqcLeafVersion` | the two leaf-version bytes, distinct |
| `eccDisabled` | whether ECC leaves are disabled |

Neither verification function has an implementation here and neither is an
axiom: every definition and theorem is stated for an arbitrary `SigSchemes`.
Unforgeability is not a field and is not assumed. A theorem that needs it
would take it as a hypothesis; none in this directory does. The
repository's `Crypto/Shrincs` has a `shrincsVerify` that could be supplied
as `verifyShrincs` once the base layer says which context string and which
message a SHRINCS signature covers. This directory does not connect them.

## Assumptions

Each line is a choice this model makes where the proposal is silent or
where only a design draft exists. The channel specification's rules BL1 to
BL8 are the source for the first group.

From the channel specification's assumed forms:

- The output script is `<version> <32-byte root>`, 34 bytes (BL1).
- A leaf is a leaf version and a script; there are two leaf versions (BL2).
- Leaf and branch hashes are BIP341's: the tags `TapLeaf` and `TapBranch`,
  the compact-size script length, sorted children.
- Script evaluation in a leaf is BIP342's (BL3).
- An ECC leaf checks P-521 signatures only. A PQC leaf checks P-521 and
  SHRINCS, by key type, with separate checks (BL4, BL5).
- A P-521 key in a script is 66 bytes and its signature 132 bytes. A
  SHRINCS key is 48 bytes and its signature has no fixed length.
- The signature message is BIP341's with BIP342's extension, so it commits
  to the leaf hash, and through it to the leaf version (BL6).
- Disabling ECC leaves leaves a P-521 check inside a PQC leaf valid (BL7).
- The witness is items, script, proof, and the proof is the leaf version
  followed by the sibling hashes (BL8).

Chosen here, with no source:

- **No annex.** The last witness element is always the proof, and the
  signature message commits to no annex.
- **Signature-hash tag and key version.** The message uses BIP341's
  `TapSighash` tag and BIP342's `key_version = 0x00` for both schemes. A
  base layer that domain-separates its signature hash changes
  `sigMessage`.
- **Hash-type byte, P-521.** As BIP341: a 132-byte item means
  `SIGHASH_DEFAULT`, and a 133-byte item ends in a hash type other than
  `0x00`.
- **Hash-type byte, SHRINCS.** A SHRINCS signature has no fixed length, so
  the item's length cannot say whether a hash type follows. Here a SHRINCS
  item always ends in one hash-type byte, `0x00` for `SIGHASH_DEFAULT`.
  The design draft lists the sighash flags of SHRINCS signatures as
  unknown. This adds one byte to every SHRINCS witness item compared with
  a bare signature.
- **Hash types.** Every hash type BIP341 defines is accepted for both
  schemes, including `SIGHASH_SINGLE|SIGHASH_ANYONECANPAY`.
- **Key types.** A non-empty key that is not a key type of the leaf fails
  the check when the signature is non-empty. There are no unknown key
  types that succeed. With an empty signature the result is false and the
  key's length is not looked at. An empty key fails.
- **`OP_CHECKSIGADD`** checks keys the same way as `OP_CHECKSIG`.
- **Validation weight.** BIP342's budget is kept: the witness's serialized
  size plus 50, and 50 units per non-empty signature.
- **Element size.** The 520-byte limit on the initial stack elements is
  dropped, because a SHRINCS signature is larger. The proposal's author
  confirmed on 2026-12-12 that the proposal must lift this limit. The
  limit on pushes inside a script is kept, which is this model's choice.
  The 1,000-element stack limit is kept.
- **Proof depth.** At most 128 sibling hashes, BIP341's bound.
- **Unknown leaf versions** succeed without running, as under BIP341.
- **`OP_SUCCESSx`** keeps its BIP342 meaning in a leaf.
- **Witness version.** Between 2 and 16, so the consensus rule leaves the
  program unencumbered and the base layer is a tightening of it.
- **Disabled ECC leaf.** The spend fails. The error name is `pubkeyType`,
  since `SpendError` has no name of its own for it.
- **A PQC leaf need not check a SHRINCS key.** A PQC leaf whose only
  checks are P-521 checks is valid, and stays spendable when ECC leaves
  are disabled. The rule follows BL5 and BL7 as written, and the
  proposal's author confirmed the reading on 2026-12-12: the output has
  two leaf versions, each with nearly all of Bitcoin Script, and the
  versions differ only in which signature checks are defined.
- **Leaf kind and P-521 messages.** The same P-521 key signs different
  messages in an ECC leaf and a PQC leaf, because the leaf version is in
  the leaf hash. Nothing else distinguishes the two checks.

## What is proved

All of it is about the definitions above. None of it is a security
statement about the base layer, the signature schemes or a protocol built
on them.

- `keyScheme?_eq_some_p521`, `keyScheme?_eq_some_shrincs`,
  `keyScheme?_ecc_ne_shrincs`: the key-type table.
- `MerkleProof.parse_eq_some_iff`: the shape of a proof.
- `sigItem_p521_eq_some_iff`, `sigItem_shrincs_eq_some_iff`: the two
  signature-item shapes.
- `verifySignature_eq_ok_iff`: a signature is accepted exactly when its
  key has a scheme in the leaf's kind, its item splits, the signature hash
  is defined, and the scheme's verification accepts.
- `verifySignature_p521_kind`: the check of a 66-byte key does not look
  at the leaf's kind. The two kinds differ only through the leaf hash.
- `leafStep_eq_step`, `leafStep_eq_step_of_skipped`: the base-layer step
  is the consensus step on every token that is not a signature opcode and
  in every skipped branch.
- `verifyOutput_eq_ok_iff`: the rule accepts exactly when the witness is
  items, a script and a proof that parses and gives the program, and the
  leaf, by its version, runs and accepts or has an unknown version.
- `verifyOutput_ecc_of_eccDisabled`: with ECC leaves disabled, a spend
  whose proof carries the ECC leaf version is rejected.
- `verifyOutput_disableEcc_of_ne`: a spend whose proof carries any other
  leaf version gets the same verdict with ECC leaves disabled. A PQC leaf,
  and the P-521 checks inside it, are unaffected.
- `verifyOutput_of_disableEcc`: disabling ECC leaves only removes accepted
  spends.
- `verifyScript_consensus`: whatever the base-layer rule accepts, the
  consensus rule accepts.
- `verifyScript_scriptPubKey_iff`: for an output script with a 32-byte
  root, under WITNESS, the rule for an input is the consensus rule and
  `verifyOutput` together.

`LeanScript/Pq` builds on this rule: leaf fragments, leaves, the root-only
output type and the theorem saying who can spend an output
([`LeanScript/README.md`](../../../LeanScript/README.md#base-layer-outputs)).

## What is not done

- No theorem states that consensus `verifyScript` accepts a spend of a
  base-layer program exactly under given conditions. The consensus half of
  `verifyScript_scriptPubKey_iff` is left as it is.
- No external test vectors exist. `Tests/PqBase.lean` runs the rule on the
  channel examples with toy verification functions, which checks that the
  definitions execute and agree with each other and nothing more.
- No signature-operation count, standardness rule or block-level rule for
  the output type.
- `Crypto/Shrincs` is not connected to the rule.

## Modules

| Module | Contents |
|---|---|
| `LeafKind` | the two leaf kinds |
| `SigScheme` | the two schemes and the key-type table |
| `SigSchemes` | verification as a parameter |
| `Rule` | the rule's parameters |
| `MerkleProof` | the proof of a leaf |
| `Checker` | the signature check and the signature message |
| `LeafStep` | the leaf interpreter |
| `Spend` | `executeLeaf`, `scriptPubKey`, `verifyOutput`, `verifyScript` |
| `Properties` | the theorems above |
