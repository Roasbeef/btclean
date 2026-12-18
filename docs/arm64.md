# Linux ARM64 as a third ISA

**Decision, December 18, 2026.** Keep the [four existing binaries](next.md#isa-proof-checkpoint-on-december-17-2026-utc)
as the target for P2PKH with consensus flags enabled. Adding Linux AArch64
would take us from four binaries to six. We'd still need to prove what
btcd and Core do with a non-DER signature or an unexpected witness on each
one. The next spend we'd tackle after P2PKH is native P2WPKH, which reuses
the key hash and signature checks and adds witness dispatch and the
[BIP 143 sighash](https://github.com/bitcoin/bips/blob/master/bip-0143.mediawiki).

## What carries over

All six calls would refer to the same `scriptCheck flags coins i tx`.
We can reuse the transaction and Script definitions, the
[client flag encodings](../BtcLean/Impl/ISA/Spend/ConsensusFlags.lean),
[rule for two P2PKH pushes](../BtcLean/Impl/ISA/Spend/KeyHashFlags.lean)
and [fixture inputs](../Verification/ISA/p2pkh/P2PKH.lean). We'd rerun
those inputs against each new binary.

Keep [the four-way proof](../BtcLean/Impl/ISA/Spend/KeyHashLaxFour.lean)
intact. Its [return observations](../BtcLean/Impl/ISA/Spend/KeyHashFourObserved.lean)
name specific registers, addresses and status words. Prove each ARM64
return equals the independent verdict on the same inputs. Then compose
the equalities on their common domain. For the existing theorem that
means two complete nonempty pushes of at most 520 bytes each, with all
flags clear, under the same transaction and representation hypotheses.
A claim about enabled flags needs the corresponding proof for every target.

The machine proofs account for most of the port. At `3230ed28`, following
Lean imports from `KeyHashLaxFour` reached 5,241 modules under
`BtcLean/Impl/ISA`. Of those, 2,235 live under `RV64` and 2,559 under
`X86`. These counts measure how much code names an architecture by
directory. They don't predict proof hours or how much automation can save.

## What we tried

We cross-compiled [btcd at `4024e569`](https://github.com/roasbeef/btcd/commit/4024e5693afc1284a35e3e4107b7e490ab2a666c)
with Go 1.26.11, using the [existing build recipe](../Verification/ISA/prepare.sh)
with `GOOS=linux GOARCH=arm64 GOARM64=v8.0 CGO_ENABLED=0`. The executable
had SHA-256 `43e29e09848ad7e5a0c8c9a05dae30561b79054bde68f5f812d9444aa0f663f4`.
All 99 [shared btcd symbols](../Verification/ISA/main.go) resolved, including
85 functions and 14 data objects.

We compiled the [DeepMind ARM64 instruction semantics](https://github.com/google-deepmind/code-verification/blob/d0650dd3a2ec5f02e3fb75f21ecaca0e26ebc979/arm64-semantics/Arm64/Trusted/ISA/Semantics.lean)
unchanged on Lean 4.34.1. We haven't tested the full proof library.
On both Lean 4.34.1 and 4.36.0, `Arm64.decode` decoded 10,475 of the
10,608 words in the 85 function ranges. The other 133 words were all
zero and occurred at the ends of functions. A proof still has to rule
out a fetch there. The model can halt on a failed fetch, so a halt alone
doesn't establish a return.

We ran the linked `IsFinalizedTransaction` bytes at `0x35c6a0` in that
model, using the Go arguments in X0 through X4 and a return address in
X30. The test varied seven lock times, six heights, six timestamps, both
Go time encodings and six input sequence lists. All 3,024 runs reached
`RET`, restored the expected PC and stack pointer, and wrote X4's entry
value to the spill at SP+40. The result in X0 matched
[`Btcd.finality`](../BtcLean/Impl/Btcd/Finality.lean) in 2,016 true and
1,008 false cases. The runs visited all 45 instructions and none of the
three trailing zero words. This finite experiment used a synthetic caller.
It establishes neither a universal finality theorem nor a Script result.

## What would justify adding ARM64

1. **Prove finality on both clients.** Start with btcd's
   [checked finality contract](../BtcLean/Impl/ISA/RV64/Finality.lean)
   and [Go's ARM64 ABI](https://github.com/golang/go/blob/go1.26.11/src/cmd/compile/abi-internal.md#arm64-architecture).
   For Core, use the unchanged [v28.0 AArch64 release and debug symbols](https://bitcoincore.org/bin/bitcoin-core-28.0/).
   Its `bitcoind` is a dynamically linked PIE (`ET_DYN`). DeepMind's
   [process loader](https://github.com/google-deepmind/code-verification/blob/d0650dd3a2ec5f02e3fb75f21ecaca0e26ebc979/arm64-semantics/Arm64/Trusted/Process/README.md#L20-L22)
   requires static `ET_EXEC`. Start at `IsFinalTx` in the loaded image.
   Pin the executable and debug file, read code from the executable
   segments and check the required relocations and indirect call targets.
   We haven't run Core's ARM64 instructions yet.
2. **Check a complete spend in each direction.** Run an empty scriptSig
   against `OP_1` and `OP_0`. Follow btcd through `NewEngine` and
   `Execute`, and Core through `VerifyScript`. Account for constructor
   failures separately. Require checked fetch and decode, permitted memory
   accesses, finite return and preservation of the caller's frame. List
   runtime and crypto contracts explicitly. None may supply the verdict.
3. **Measure the proof cost.** Compare handwritten proof lines per
   instruction, replay time and peak memory with the existing targets.
   Count shared automation separately. Repeat the
   [lock-time equality control](../Verification/ISA/FinalityControl.lean)
   on each binary. A legal branch mutation must change the observed result
   and break the proof after rebinding the bytes.

Expand to P2PKH only if those proofs replay under the current trust
requirements and the automation handles both clients without handwritten
instruction traces. Start with a hash mismatch, then prove the matching
key path through signature success and rejection. Keep the four-target
checks independent of ARM64 throughout.
