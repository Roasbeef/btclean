# btclean

[Code tour](docs/code-tour.md) · [Wiki index](wiki/) · [Verification ladder](wiki/verification-ladder.md) · [ISA models](wiki/isa-models.md) · [Current verification handoff](docs/next.md) · [Proof decisions](Verification/Btcd/decisions.md)

[![CI](https://github.com/ProofOfKeags/btc-verified/actions/workflows/ci.yml/badge.svg?branch=master)](https://github.com/ProofOfKeags/btc-verified/actions/workflows/ci.yml?query=branch%3Amaster)

btclean proves, in Lean 4, that Bitcoin node software computes Bitcoin's
consensus rules.

**What it is.** Two things live in this repository. The first is a
specification: Bitcoin's transactions, blocks, hashes, Script and ledger rules,
written as executable Lean definitions with theorems about them. The second is
a set of proofs that real implementations return the same answer as that
specification, starting with the Script engine of
[btcd](https://github.com/btcsuite/btcd).

**Why.** Every node has to reach the same verdict on every transaction and
every block. If two implementations disagree on a single input, the network
can split. Tests only cover the inputs someone thought to write down, and the
inputs that cause trouble are the ones nobody thought of. A proof covers every
input, and Lean rechecks it on each build.

**How.** The work goes in four steps, each one closer to the code that runs.

1. **Write the rule.** The rule is written in Lean from the BIPs and from
   Bitcoin Core's behaviour, independent of any client's source. It is run
   against Core's own test vectors and against real mainnet blocks at build
   time, and an axiom audit fails the build if a headline theorem rests on an
   unproved assumption.
2. **Prove the source.** For btcd, [Goose](https://github.com/goose-lang/goose)
   translates the Go source into a form that
   [Perennial](https://github.com/mit-pdos/perennial) gives a semantics to
   inside Lean. The proofs then show that the engine's `NewEngine` and
   `Execute` return the rule's verdict. This is proved today for every kind of
   spend, under a stated list of assumptions, on a fork of btcd with small
   changes that make the code translatable.
3. **Prove the binary.** A source-level proof trusts the compiler and the
   language runtime. The end goal is a proof at the instruction set (ISA)
   level: the RISC-V machine code of the node computes the same verdict. ARM64
   and x86-64 follow as separate proofs against the same rule.
   The linked btcd [RV64](BtcLean/Impl/ISA/RV64/ExecuteZeroSpend.lean)
   and [x86-64](BtcLean/Impl/ISA/X86/ExecuteZeroSpend.lean) proofs
   follow NewEngine and Execute through rejection of a single OP_0
   with an empty unlocking script under the [stated conditions](Verification/ISA/README.md).
   The [RV64](BtcLean/Impl/ISA/RV64/ExecutePositiveSpend.lean) and
   [x86-64](BtcLean/Impl/ISA/X86/ExecutePositiveSpend.lean) proofs
   also cover OP_1 through OP_16.
4. **Cover Bitcoin Core.** Lean checks the linked instructions in Core's
   Linux RV64 and x86-64 binaries. Both [finality proofs](Verification/ISA/README.md#core-finality)
   establish the same rule as btcd. Both
   [signature opcode counters](Verification/ISA/README.md#core-tokenizer-and-sigop-counter)
   return the Lean count under the stated size and memory assumptions.
   Both [RV64](BtcLean/Impl/ISA/RV64/VerifyPositiveSpend.lean) and
   [x86-64](BtcLean/Impl/ISA/X86/VerifyPositiveSpend.lean) return the
   Lean Script verdict for an empty unlocking script and a single
   OP_1 through OP_16 under the stated flag and runtime conditions.
   Both [RV64](BtcLean/Impl/ISA/RV64/VerifyZeroSpend.lean) and
   [x86-64](BtcLean/Impl/ISA/X86/VerifyZeroSpend.lean) reject OP_0
   with an empty unlocking script, SIGPUSHONLY and MINIMALDATA off,
   and the specified runtime responses.
   [Core RV64](BtcLean/Impl/ISA/RV64/VerifyNopSpend.lean) also
   handles up to 201 leading OP_NOPs before the positive constant,
   including the unexpected witness rejection.
   [The same verifier](BtcLean/Impl/ISA/RV64/VerifyCountSpend.lean)
   rejects a locking script of at most 10,000 bytes starting with
   201 OP_NOPs and another counted opcode, with an empty unlocking
   script and SIGPUSHONLY off under the stated runtime conditions.
   [Four-way agreement](BtcLean/Impl/ISA/Spend/PositiveAgreement.lean)
   covers acceptance of these sixteen constants when witness checking
   is off or the witness is empty, under each binary's entry conditions.
   The [single-push theorem](BtcLean/Impl/ISA/Spend/PayloadAgreement.lean)
   covers both acceptance and rejection on all four binaries for
   an empty unlocking script and one push of one to 520 bytes.
   It includes negative zero and unexpected witnesses.
   The general theorems cover every script and every kind of spend from
   P2PK to Taproot, for btcd on
   [RV64](BtcLean/Impl/ISA/RV64/EngineSpendAgrees.lean) and
   [x86-64](BtcLean/Impl/ISA/X86/EngineAgrees.lean) and for Core on
   [RV64](BtcLean/Impl/ISA/RV64/CoreEverySpendVerify.lean) and
   [x86-64](BtcLean/Impl/ISA/X86/EverySpendVerify.lean). The Core
   theorems cover every witness that fits in a block, also with the
   signature cache that Core uses to validate blocks and with the machine
   code of that cache. The btcd theorems have smaller size limits. The
   [handoff](docs/next.md) lists all conditions.
   Separately, transcription proofs check Core algorithms such as the
   merkle root against the specification. Differential testing compares
   a pinned Core build and Lean through the same kernel C interface.

The repository grows as small "proof leaves". Each module builds cleanly,
states exactly what it proves, and makes the next claim easier to state.

The consensus model is its own executable object. Core's design shapes its
initial boundaries, but Core's C++ is not the definition. Models shaped like
an implementation live under `Impl/`, and the intended connection is a proved
equivalence over accepted raw block extensions and their state transitions.
That gives Bitcoin Core, its forks and other implementations one common
protocol object to compare against.

The long-term aim, laid out in the roadmap below, is machine-checked proofs of
the guarantees Bitcoin is valued for: that its rules cap issuance below 21
million coins, and that the fork-choice rule selects the valid chain backed by
the most work.

## What this fork is

`btclean` is a fork of [btc-verified](https://github.com/ProofOfKeags/btc-verified).
It keeps everything upstream proves and adds steps 2 and 3 above: connecting
the Lean rules to the code nodes run. The Lean library is named `BtcLean` here
(`BtcVerified` upstream).

The question is asked one spend at a time: given a transaction input, the
output it spends and a set of flags, does the program return the verdict the
rule gives? The answer is built as a ladder. The bottom rung is the Lean rule.
Each higher rung proves a more concrete artifact against that same rule and
trusts less.

```mermaid
flowchart TD
    bips["BIPs and Bitcoin Core test vectors"] --> rule
    rule["Rung 1: independent Lean rule<br/>scriptCheck / verifyScript"]
    rule --> go["Rung 2: Go source of a btcd fork<br/>NewEngine + Execute"]
    rule --> fw["Rung 3: RISC-V binary framework"]
    fw --> bin["Rung 4: btcd RISC-V binary"]
    fw --> core["Rung 5: Bitcoin Core RISC-V binary"]
    go -. "same verdict, more concrete artifact" .-> bin
    bin --> isa["Rung 6: x86-64, ARM64 pending"]
    core --> isa
    classDef done fill:#d5f5d5,stroke:#2b7a2b,color:#000
    classDef part fill:#fff3c4,stroke:#a07a00,color:#000
    class rule done
    class go part
    class fw,bin,core,isa part
```

Green is complete. Yellow marks partial coverage or remaining assumptions.
[The verification ladder](wiki/verification-ladder.md) says what each
rung trusts.

### How the Go-source proof is built

The Go proof never leaves Lean. [Goose](https://github.com/goose-lang/goose)
translates the fork's Go source into GooseLang terms; Perennial gives those
terms a semantics and an Iris program logic in Lean; the proofs are
weakest-precondition statements about the translated functions, and the same
kernel that checks the rule checks them.

```mermaid
flowchart LR
    subgraph gosrc["Go"]
        fork["btcd fork<br/>branch script-verify"]
    end
    subgraph trans["Translation (trusted)"]
        goose["Goose"]
    end
    subgraph lean["Lean 4, one kernel"]
        snap["TxscriptGoose/<br/>251 translated bodies"]
        per["Perennial<br/>Go semantics + Iris logic"]
        proofs["Verification/Btcd/Txscript/<br/>function-by-function proofs"]
        rule2["BtcLean/Script/<br/>the independent rule"]
        top["newEngine_execute_any"]
    end
    fork --> goose --> snap
    snap --> proofs
    per --> proofs
    rule2 --> proofs
    proofs --> top
```

The fork changes btcd where the original source cannot be translated or
reasoned about (function-valued opcode tables, maps built at start-up,
logging, interface dispatch on the signature path). Each change is one commit
on [`script-verify`](https://github.com/Roasbeef/btcd/tree/script-verify),
which is based on upstream btcd master at `2c467023` (November 23, 2026), and
is recorded in [`decisions.md`](Verification/Btcd/decisions.md). The claim is
about the fork, not about a btcd release.

Inside the proof, the engine is layered the way the Go code is. Each layer is
proved against the matching piece of the rule and the layer above uses it as a
theorem.

```mermaid
flowchart BT
    leaves["Leaves: stack, script numbers, tokenizer,<br/>lax DER, opcode handlers"]
    sig["Signature paths: legacy, witness v0, tapscript<br/>CHECKSIG, CHECKSIGADD, CHECKMULTISIG, sighash"]
    tap["Taproot: leaf and branch hashes,<br/>control block, commitment, key spend"]
    step["One step: dispatch over all 256 opcodes,<br/>executeOpcode, Step"]
    setup["Setup: NewEngine, witness program detection,<br/>verifyWitnessProgram"]
    loop["Loop: Execute, script-to-script transitions,<br/>the final stack check"]
    top["newEngine_execute_any:<br/>Execute returns nil exactly when verifyScript accepts"]
    crypto["Assumed: hash and curve primitives<br/>(byte-slice contracts)"]
    leaves --> step
    sig --> step
    tap --> setup
    step --> loop
    setup --> loop
    loop --> top
    crypto -.-> sig
    crypto -.-> tap
```

### Progress

| Rung | Status |
| --- | --- |
| 1. Independent Lean rule | Complete as a specification, for every one of Core's 21 script verification flags, consensus and policy. Agrees with Bitcoin Core v28.0 data: all 1,207 rows of `script_tests.json` (verdict and error name), all of `tx_valid.json` with Core's maximal-flags check, every script-decided row of `tx_invalid.json` with its minimal-flags check, and all of `script_assets_test.json`. With the policy flags off it is the consensus rule, and every flag only adds failures; both are proved. |
| 2. Go source of the btcd fork | The top-level statement is proved under stated assumptions. For legacy, P2SH, native and nested P2WPKH and P2WSH, Taproot key and script path, and witness versions without rules: `NewEngine` returns an error and the rule fails the spend, or `Execute` returns `nil` exactly when the rule accepts it. |
| 3. RISC-V binary framework | [Lean checks linked instruction blocks](Verification/ISA/README.md) against the local machine model. Access safety and agreement with Sail remain partial. |
| 4. btcd RISC-V binary | Finality and Script leaves are checked on the unchanged v0.26.0 ELF. On the fork, finality and successful and malformed token reads are checked under [stated entry conditions](BtcLean/Impl/ISA/README.md#next-on-both-fork-builds). Malformed reads use two Go helper contracts. |
| 5, 6. Core binary, other ISAs | Both Core binaries have [finality proofs](Verification/ISA/README.md#core-finality) and [reader and sigop counter proofs](BtcLean/Impl/ISA/Core/README.md). The reader covers opcode-only and data outputs, with allocator contracts when the buffer grows. Both btcd fork builds have [tokenizer and OP_SUCCESS scanner proofs](Verification/ISA/README.md#op_success-scanner) with the write barrier off or on, given sufficient stack, two Go helper contracts for malformed pushes and a flush contract when needed. Both constructors [reject two empty scripts](Verification/ISA/README.md#newengine-with-empty-scriptsig-and-scriptpubkey) with a checked stack and a Go copy contract. All four binaries agree with `scriptCheck` on every kind of spend, within the [stated limits](docs/next.md) and with contracts for the runtime, the allocator, the hash functions and secp256k1. No person has reviewed these proofs yet. |

The rung 2 theorems are `newEngine_execute_any` and
`newEngine_execute_any_scriptCheck` in
[`Engine/Loop/ExecWitnessTop.lean`](Verification/Btcd/Txscript/Engine/Loop/ExecWitnessTop.lean).
They are checked by `lake build GoProof`, with an axiom audit that admits only
Lean's three standard axioms and the `bv_decide` certificates of the codecs.

What they assume, in short (the full list, hypothesis by hypothesis, is in
[The Go-source statement](Verification/Btcd/README.md#the-go-source-statement)):

- **Cryptography.** The hash functions and the secp256k1 operations are
  contracts on byte slices: each is assumed to return what its Lean
  specification says.
- **Some standard-library and package state.** The SHA-256 digest object,
  the `wire` free list, the
  signature cache, two legacy signature helpers stated as contracts, and
  that Go runs the package initialisers: the package state, the opcode
  table included, is what a translated, proved initialisation leaves. The
  facts with a proof from a translated body (`bytes.Buffer`,
  `bytes.Compare`, `errors.As`, the `wire` output, outpoint and CompactSize
  writers, the witness-free transaction serialiser, `binary.Write`) are not assumptions of the statement.
- **Caller facts.** The index names an input, the previous outputs resolve and
  match the spent outputs, a supplied sighash cache was built for this
  transaction, the amount is the spent amount. The accept-only form
  (`Exec.Minimal.newEngine_execute_any`: `Execute` returns `nil` only when the
  rule accepts) does not need the previous outputs to resolve, only to match
  where they do: an unresolved one makes the fork return an error.
- **Flags.** The policy-only flag bits are clear; the witness flag comes with
  the P2SH flag. The accept-only form allows every policy bit set, so it
  covers the mempool's `StandardVerifyFlags`: with any flag word `Execute`
  returns `nil` only when the consensus rule accepts.
- **Size bounds** that consensus-valid data meets.
- **The Go semantics and the translation.** Perennial's model of Go and Goose
  are trusted.

The statements are partial correctness: they say what holds when the call
returns.

### Next steps

Tracked in [issue #10](https://github.com/Roasbeef/btclean/issues/10), cheap
first:

1. Prove that the fork's callers resolve every previous output, which the
   exact statement assumes (the accept-only statement does not).
2. Discharge more of the standard-library and package-state assumptions, and
   narrow the size bounds.
3. Extend the accept-only theorems to the remaining policy flag bits
   (CONST_SCRIPTCODE and the signature-encoding bits remain), then
   to every flag word.
4. Prove the caller facts for the fork's own block and mempool validation
   paths.
5. The cryptographic leaves: prove them from source or connect them to an
   existing machine-checked implementation. SHA-1 (`crypto/sha1.Sum`) and
   RIPEMD-160 (`x/crypto/ripemd160`) are proved from Go source, and so is
   SHA-256 (`crypto/sha256.Sum256` and the digest object) from Go's generic
   implementation, given that it is the one executed; the tagged hash is
   still a contract.
6. Complete the [binary proofs](Verification/ISA/README.md) against the
   same rule ([issue #7](https://github.com/Roasbeef/btclean/issues/7)).

Where to read more: [`Verification/Btcd/README.md`](Verification/Btcd/README.md)
for the Go proofs, [`findings.md`](Verification/Btcd/findings.md) for what the
work turned up, [`log.md`](Verification/Btcd/log.md) for the lab notebook, and
[`docs/next.md`](docs/next.md) for the current handoff.

## Current proof leaves

What is proved so far, by directory. Each directory's README carries the
precise checked claims, theorem by theorem; each line here is the plain
statement of what stands.

- [`Serialize/`](BtcLean/Serialize/README.md): Every encoder/decoder
  pair carries machine-checked proofs that decoding inverts encoding and that
  each value has exactly one accepted encoding, including Bitcoin's
  CompactSize integers.
- [`Crypto/`](BtcLean/Crypto/README.md): Computable SHA-256, SHA-1,
  RIPEMD-160 and HASH160 checked against published test vectors, the secp256k1
  curve with public-key parsing, proved to be an elliptic-curve group over a
  proved-prime field with a generator of prime order and exactly as many
  points as that order, BIP340 Schnorr verification and ECDSA
  verification with both DER parsers checked against the official and
  Wycheproof vectors and proved to accept every signature the matching
  signing specification produces, and Bitcoin's merkle tree with proofs of
  exactly what a merkle root does and does not commit to, including the
  defense against the CVE-2012-2459 duplication attack. It also holds an
  executable transcription of the SHRINCS hash-based signature scheme that
  reproduces the reference implementation's test vectors.
- [`Transaction/`](BtcLean/Transaction/README.md): Bitcoin transactions,
  including the degenerate empty object Core decodes plus ordinary legacy and
  SegWit forms, with verified serialization in both directions and proofs that
  transaction ids are binding commitments to the transaction.
- [`Block/`](BtcLean/Block/README.md): Every byte of a block parses
  through a verified codec (checked against real mainnet blocks), a block's
  size and weight are measured from those same bytes, block
  hashes are proved binding, the coinbase's SegWit witness commitment
  provably binds every witness in the block, and a chain's tip hash provably
  commits to the entire history behind it.
- [`Script/`](BtcLean/Script/README.md): Raw Bitcoin scripts with proofs
  of token boundaries, Boolean and signed-number stack values, executed code
  separator positions and when a Tapscript success opcode ends validation, plus
  an independent spend rule, with signature hashes, interpreter and spend
  modes, under every consensus and policy flag, that agrees with Bitcoin
  Core's script, transaction and Taproot test vectors, Core's static
  count of signature operations with its bounds and standard-template values,
  and the block-level rule that runs that spend rule over every input of a
  block's non-coinbase transactions, given the coins they spend.
  A separate rule set in `Script/Ext/` models proposed opcodes (`OP_CAT`,
  `OP_CHECKSIGFROMSTACK`, `OP_CHECKCONTRACTVERIFY`, part of `OP_TX`), which
  are not consensus; the consensus rule is unchanged.
- [`Chainstate/`](BtcLean/Chainstate/README.md): The set of spendable
  coins and the single action every transaction performs on it, with the
  accounting identity the supply-limit theorem in `Consensus/` is built on,
  and Bitcoin Core's variant of that action, which never stores an
  unspendable output.
- [`Consensus/`](BtcLean/Consensus/README.md): One statement of when
  Bitcoin Core v28.0 accepts a block onto a mainnet chain (header, proof of
  work and difficulty, block structure, soft-fork rules, inputs, fees,
  scripts and the coinbase reward), an executable checker proved to decide
  it and tested on the first 14,131 mainnet blocks, which valid chain a node
  prefers, and a proof that the coins of any valid chain on mainnet or the
  four test networks stay below 21 million bitcoin; the testnet, testnet4,
  signet and regtest parameters plug into the same rules, which include
  testnet4's timewarp check and signet's block signature.
- [`Impl/`](BtcLean/Impl/README.md): The Linux RV64 and x86-64 binaries of
  Bitcoin Core and btcd agree with the Lean finality rule on represented
  calls. All four finality paths have permission-checked returns.
  The directory also covers Core’s merkle-root algorithm, btcd
  Script token reads and an RV64 code separator. On both fork builds, a malformed push
  returns false given the [two runtime contracts](Verification/ISA/README.md#go-error-contracts)
  and sufficient stack. With the write barrier enabled, each reservation
  also needs a private buffer and a flush contract if it fills up.
  Under these conditions the linked scanners return one exactly when
  the Lean scan finds OP_SUCCESS.
  The Go source of a btcd fork is checked separately (see
  [What this fork is](#what-this-fork-is)), in
  [`Verification/Btcd/`](Verification/Btcd/README.md): one proof kernel checks
  the finality rule together with its Go proof, and the Script stack, tokenizer,
  lax DER parser, BIP143 sighash, Taproot verification, the opcode handlers,
  `NewEngine` and the execution loop are proved against the Lean rules, and the
  top-level theorem that the fork's `NewEngine` and `Execute` agree with the
  Lean `verifyScript` is proved under stated assumptions, which the directory's
  README lists, starting from the package state that the translated package
  initialisation leaves.
- [`Packed/`](BtcLean/Packed/README.md): A fast packed-byte form of
  every serializer, proved to compute exactly what the specification
  computes and measured at hundreds of times the spec decoder's speed on a
  real mainnet block.
- [`BitVM/`](BtcLean/BitVM/README.md): An abstract model of BitVM's bit
  commitments, with a proof that equivocating on a committed bit yields a
  hash collision.
- [`LeanScript/`](LeanScript/README.md): A separate library for writing
  Bitcoin spending conditions and protocols in Lean, proving properties of
  them, and compiling them to script bytes and signed transactions. See
  [LeanScript](#leanscript) below.

## LeanScript

[`LeanScript/`](LeanScript/README.md) is a Lean library, importable by other
Lake projects, for Bitcoin contracting. You state a condition or a protocol as
a Lean term and prove properties of it. The library compiles the term to
script bytes, a Taproot tree and a signed transaction. Each compilation comes
with a theorem that this repository's spend rule accepts a witness exactly
when the term's meaning holds, or when a named hash collision occurs. It is
separate from the Go-source and binary ladder above: it proves things about
scripts, not about node software. The documentation is a short book: start at
the [package README](LeanScript/README.md) or the
[book index](LeanScript/docs/README.md).

```lean4
policy vault (cold hot : List UInt8) (delay : Nat) where
  | cold => sig cold
  | hot  => older delay, sig hot
```

The block elaborates to the core term
`.orIf (Policy.pk cold) (.andThen (Policy.older delay) (Policy.pk hot))`.
`vault_spend` proves that every spend accepted through this leaf is signed by
`cold`, or is signed by `hot` in a transaction whose input sequence is a block
count of at least `delay`.

| Layer | What it covers | Status |
| --- | --- | --- |
| (a) Conditions | `Cond` and `Policy` compiled to tapscript, with a satisfier, signing, and an iff theorem against Core's `ExecuteWitnessScript` | Complete for tapscript. Witness v0 bytes are generated, with no proofs |
| (b) Taproot outputs | Trees of leaves, control blocks, an output-level iff theorem, and an assembler whose signed inputs pass the script check | Complete under `CommitmentBinding`, or a named collision |
| (c) State machines | `Machine` and `Compiled` over the extended interpreter (`OP_CAT`, `OP_CHECKSIGFROMSTACK`, `OP_CHECKCONTRACTVERIFY`, part of `OP_TX`), with refinement, completeness and lineage; a counter and a model of [layertree](https://github.com/roasbeef/layertree)'s tree coin (`EXIT_1` at any depth, `JOIN_0`) | Proved for those machines. `JOINK_2` and `UPDATE` are generated, not proved. The opcodes are proposals, not consensus |

Chapters: [getting started](LeanScript/docs/01-getting-started.md),
[conditions](LeanScript/docs/02-conditions.md),
[Taproot outputs](LeanScript/docs/03-taproot.md),
[state machines](LeanScript/docs/04-machines.md),
[proving](LeanScript/docs/05-proving.md),
[layertree](LeanScript/docs/06-layertree.md),
[architecture](LeanScript/docs/07-architecture.md),
[trust and limits](LeanScript/docs/08-trust-and-limits.md).

## Roadmap

The trail toward the larger artifacts is tracked as
[GitHub milestones](https://github.com/ProofOfKeags/btc-verified/milestones),
in dependency order. Each milestone page states its claims precisely and
tracks the work items; in outline:

1. [Consensus guards: transaction and block validity](https://github.com/ProofOfKeags/btc-verified/milestone/1):
   Write down the rules that decide whether a transaction or block is
   valid, and prove that every valid block updates the set of spendable
   coins exactly as specified.
2. [The supply limit theorem](https://github.com/ProofOfKeags/btc-verified/milestone/2):
   Prove that under those validity rules, the total number of bitcoins
   that can ever exist stays below 21 million.
3. [Proof of work and cumulative work](https://github.com/ProofOfKeags/btc-verified/milestone/3):
   Define what it means for a block to prove work, namely the hash target
   its header must meet, and prove how that work adds up along a chain.
4. [The block tree and fork choice](https://github.com/ProofOfKeags/btc-verified/milestone/4):
   Prove that when competing chains exist, Bitcoin's rule for choosing
   between them selects the valid chain backed by the most total work.
5. [The Core transcription track](https://github.com/ProofOfKeags/btc-verified/milestone/5):
   Translate consensus-critical functions from Bitcoin Core's actual
   source code into Lean and prove they satisfy the specification, as is
   already done for its merkle-root computation.
6. [Script: tokenization and the execution core](https://github.com/ProofOfKeags/btc-verified/milestone/6):
   Build a verified interpreter for the core of Bitcoin's Script
   language, and prove the standard payment types accept exactly the
   spends that present a correct signature.
7. [ByteArray transport and the full-chain demo](https://github.com/ProofOfKeags/btc-verified/milestone/7):
   Make the verified components efficient enough for real use, and
   demonstrate it by checking actual Bitcoin mainnet history with them.

## Build

The separate [Lean kernel boundary](Kernel/README.md) adapts this specification
to a small, pinned slice of the public `bitcoinkernel.h` C interface.
`lake build kernel` builds the optional native library; its Lean operations
and transport proofs are part of the default build. This is not yet a complete
kernel replacement or a differential comparison with Core.

With Nix, enter the development shell first:

```
nix develop
```

```
lake exe cache get     # fetch the mathlib cache (first build only)
lake build             # the library, plus the golden vectors and axiom audit
lake test              # block 481824 through the block codec (fetched on first run)
lake lint
lake exe module-audit  # one type per module and instance ownership
```

`lake build` also elaborates `Tests/`: golden vectors that run the verified
decoder over real mainnet bytes (the first Bitcoin payment, the SegWit
activation coinbase, the first SegWit spend, the genesis block, block 170,
and the genesis → block 1 chain link) and an axiom audit that fails the
build if any headline theorem depends on `sorry` or an unexpected axiom.
`lake exe module-audit` checks the compiled library's module discipline.
For project-defined classes, instances live with the target type when that
type belongs to this project, or with the class when the type comes from a
dependency. The checker selects a single type argument and rejects cases
where it cannot determine an owner; it needs no per-instance allowlist.
It also rejects a theorem in which the name of binary code is a variable.
`lake test` decodes the full SegWit activation block,
fetching it from a block explorer on first run and caching it locally (it is
public chain data, so it is not committed). See `CONTRIBUTING.md` for the
contribution workflow.

## License

Licensed under the Apache License, Version 2.0, which matches the Lean and Mathlib
ecosystem this builds on and carries an explicit patent grant. See
[`LICENSE`](LICENSE).

## About

`btclean` is a fork of `btc-verified`, which is built by Keagan McClelland
([@ProofOfKeags](https://x.com/ProofOfKeags),
[proofofkeags.com](https://proofofkeags.com)), an independent Bitcoin/Lightning
engineer working toward verified cores for the protocol's correctness-critical
surfaces. The Go-source and binary verification work in this fork is by
Olaoluwa Osuntokun ([@roasbeef](https://github.com/Roasbeef)).

The thesis behind the work, why AI-assisted authorship is making formal
verification the defensible posture for protocol engineering, rather than a
luxury, is laid out in
[Formal Vibefication](https://proofofkeags.com/research/2026-05-12-formal-vibefication.html).
