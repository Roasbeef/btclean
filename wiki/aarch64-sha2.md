# Proving btcd's four-lane SHA-256 on arm64 and amd64

btcd's SHRINCS code (Roasbeef/btcd PR 44, merged into the `shrincs` branch at 4f113e9) hashes four WOTS chains at once. A Go scheduler, `(*hasher).chains`, keeps up to four chains running. On arm64 an assembly routine, `compress4`, runs one SHA-256 compression for each of the four lanes, using the ARMv8 SHA-256 instructions. On amd64 a second `compress4` does the same with SHA-NI, two lanes at a time. The scheduler and the assembly need different kinds of proof. This page states what each must establish, then compares two ways to give the assembly an instruction semantics, and recommends building on LNSym. [Scheduler and contract](../Verification/Btcd/Shrincs/Lanes.lean) · [btcd lanes.go and lanes_arm64.s](https://github.com/Roasbeef/btcd/pull/44)

## What the assembly has to establish

Every F, H or PRF input after the `pk_seed` block is one 64-byte block. The blocks of one one-time key agree on their first 16 bytes, which are the address words that do not change from chain to chain. `lanes` stores that head once and a 48-byte tail per lane. `compress4` relies on the shared head: it does the first four rounds once, on the head alone, and starts all four lanes from that state. Its `LAST` macro then skips `SHA256H2`, because the scheduler keeps only `abcd`, which is the first 16 bytes of the digest. [Shared rounds and `LAST`](https://github.com/Roasbeef/btcd/blob/4f113e923876efb59ffeac410833dbfa94553621/shrincs/lanes_arm64.s)

`Compress4Contract` states the obligation in terms of the Go-shaped pure SHA-256 the existing proofs already use. Given chaining words `cv`, a 16-byte head and four 48-byte tails, `compress4` returns, for each tail, the first 16 bytes of the digest bytes of `compress cv (head ++ tail)`. The statement mentions neither SHRINCS nor an architecture, so one contract covers both kernels. An ISA-level proof of `lanes_arm64.s` or `lanes_amd64.s` would discharge it, and the Lean side takes it as a hypothesis, the same way `ShrincsCode` carries the other code assumptions.

Because the contract is a pure function, it cannot say three things the Go caller relies on, so the ISA-level proof owes them separately. The kernel writes only the `out` array, so the head, the tails and the state are intact for the next round. It finds the state as eight native-endian words a to h, the head at offset 0 of `lanes`, tail `i` at `16 + 48i` and output `i` at `208 + 16i`. And the state it is handed, `t.chaining`, holds the `pk_seed` chaining words, which `newHasher` reads out of the saved SHA-256 state. [Contract](../Verification/Btcd/Shrincs/Lanes.lean) · [Pure compression](../Verification/Btcd/Txscript/Crypto/Hash/Sha256Pure.lean)

Above the contract the argument is proved. `compress4_hashF` shows that, under the contract, the four outputs are the spec's `hashF` of the four lanes' addresses and nodes. It rests on `laneOut_seedState`, which shows that one lane started from the `pk_seed` midstate on a padded 38-byte message computes `hashF`, and on `laneTail_pack`, which shows that the head plus the tail `lanes.set` writes is the address and node `hashF` hashes, for any address type. That covers the WOTS-TW and WOTS+C chain steps and the PRF lanes, since `prf` is `hashF` with the secret seed as the node. `schedule_eq_serial` shows that a model of `chains` leaves every chain at its serial value, for any lane count and any order of the work list, so the longest-first sort cannot change a result. The model has no slots, so the copies of a moved lane's tail and output in Go's swap-remove are left to a proof of the Go code. The FORS lanes, whose tails carry two nodes, are not modelled yet.

The model is not the Go code. Under `-tags purego` Goose sees the serial fallback of `compress`, which repeats `finish`'s body for each lane, so the `wpFinish` argument carries over to it. Everything around it changes at 4f113e9, though: the hasher gains the `chaining` and `lanes` fields, `newHasher` gains the loop that fills `chaining`, WOTS verification calls `chains` instead of `fChain`, and FORS verification climbs four trees at a time through `compress`. Re-pinning there means a Goose-level proof that `chains` refines the model, plus new triples for `compress`, `newHasher` and the FORS loop. [Checked claims](../Verification/Btcd/Shrincs/Lanes.lean) · [Snapshot pin](../Verification/Btcd/generate_shrincs.py) [Checked claims](../Verification/Btcd/Shrincs/Lanes.lean) · [Snapshot pin](../Verification/Btcd/generate_shrincs.py)

## What the instruction model has to cover

`compress4` is one straight-line leaf function with no branches and no stack frame (`NOSPLIT, $0-16`). Expanded, it is about four hundred instructions. They use a small set of encodings:

| Go mnemonic | A64 instruction | Use |
| --- | --- | --- |
| `SHA256H`, `SHA256H2` | SHA256H, SHA256H2 | Four rounds on `abcd` and on `efgh` |
| `SHA256SU0`, `SHA256SU1` | SHA256SU0, SHA256SU1 | Message schedule, four words at a time |
| `VADD` | ADD (vector, `.4S`) | Round constants plus message words; final feed-forward |
| `VMOV` | ORR (vector, register), the MOV alias | Copies of state and the shared head |
| `VREV32` | REV32 (vector, `.16B`) | Big-endian words in and out |
| `VLD1`, `VLD1.P`, `VST1.P` | LD1, ST1 (multiple structures, with and without post-index) | Tails, state, round constants, output |
| `MOVD x+0(FP)`, `MOVD $roundK<>(SB)`, `ADD $off` | LDR (immediate), ADRP with ADD, ADD (immediate) | Arguments, constant table, output pointer |
| `RET` | RET | Return |

The routine touches neither R18 (platform register) nor R28 (`g`). Under ABI0 every vector register is caller-saved. The frame obligations are therefore the two pointer arguments in the caller's frame and the return. The proof also assumes FEAT_SHA256, which `cpu.ARM64.HasSHA2` gates at run time.

## Option (a): a minimal decoder and executor in btclean

This would follow the RV64 machine: a decoder for the dozen encodings above, a state of general registers, 32 vector registers and byte memory, and an `execute` per instruction. The four SHA-256 instructions would be transcribed from Arm's pseudocode (`SHA256hash`, `SHAchoose`, `SHAmajority`, `SHAhashSIGMA0` and `SHAhashSIGMA1`). It would share our toolchain, mathlib and axiom audit, and the module discipline would cover it.

Before weighing (a), one correction: the RV64 fragment is not machine-checked against Sail. Its architecture note says so directly. Sail is the reference we cite, and an independent emulator replays concrete inputs. Agreement with Sail remains a proof obligation for that model. Option (a) would start from the same position: hand-written semantics with a citation, and a replay harness we would still have to build for arm64. Generating or checking semantics against Arm's machine-readable ASL, or the Sail model derived from it, is new work under either option. [RV64 trust statement](../Verification/Btcd/RiscV/architecture.md#evidence-and-trust) · [ISA model comparison](isa-models.md)

## Option (b): LNSym, with four SHA-256 instructions added

LNSym is a Lean 4 model of the A64 subset that AWS-LC's crypto routines use. It has a decoder, a machine state with the vector file, and a symbolic simulator, `sym_n`, that steps straight-line code and simplifies the result. Its instruction semantics are checked against real hardware: `CosimM` runs random instances of each instruction on the host and compares the register state. An Apple M-series Mac can serve as that host. Its partial SHA-512 proof for AWS-LC's `sha512_block_armv8` is close to what `compress4` needs: a block function built from `SHA512H`, `SHA512H2`, `SHA512SU0` and `SHA512SU1`, with step lemmas and symbolic simulation of the block. The loop theorem relating it to the Lean specification is not finished: at 9dbef107 `Proofs/SHA512` still has `sorry` in `SHA512Loop.lean`, `SHA512BlockSym.lean` and `SHA512Prelude.lean`. [Repository at 9dbef107](https://github.com/leanprover/LNSym/tree/9dbef107) · [Co-simulation](https://github.com/leanprover/LNSym/blob/9dbef107/Arm/Insts/CosimM.lean) · [SHA-512 proof](https://github.com/leanprover/LNSym/tree/9dbef107/Proofs/SHA512)

LNSym already has LD1 and ST1 for multiple structures, the two-register miscellaneous SIMD group that contains REV32, vector ADD and ORR, the integer instructions and RET. It does not have SHA-256. Its decoder has the SHA-512 classes (`Crypto_two_reg_sha512`, `Crypto_three_reg_sha512`) and AES, but not the A64 classes "cryptographic three-register SHA" (SHA256H, SHA256H2, SHA256SU1) and "cryptographic two-register SHA" (SHA256SU0). Adding them means two decode structures in `Arm/Decode/DPSFP.lean` and two instruction files modelled on the SHA-512 ones, plus co-simulation tests. That change is self-contained and could be offered upstream. [Decoder classes](https://github.com/leanprover/LNSym/blob/9dbef107/Arm/Decode/DPSFP.lean) · [SHA-512 three-register semantics](https://github.com/leanprover/LNSym/blob/9dbef107/Arm/Insts/DPSFP/Crypto_three_reg_sha512.lean)

Two costs come with it. LNSym is on Lean v4.35.0 and does not depend on mathlib, while btclean is on v4.34.1 with mathlib and Perennial pinned to it. One workspace needs one toolchain, so either btclean moves to v4.35.0 or LNSym is pinned at a commit on v4.34.1. The other cost is trust. LNSym's semantics are hand-written from the Arm pseudocode and backed by co-simulation, not derived from ASL. That is a stronger check than our RV64 model has, but it is not a proof against the architecture.

## Recommendation

Build on LNSym. Every part of the job except the four SHA-256 instructions exists there: decoder, vector state, symbolic stepping, hardware co-simulation, and a partial proof of the SHA-512 analogue whose symbolic-simulation part carries over. In btclean we would build all of these, including the co-simulation harness, which is the part that makes hand-written crypto semantics credible. Option (a) only looks smaller because it counts instructions. The cost is in the SHA-256 semantics and their validation, and those are the same under both options.

The order of work:

1. Settle the toolchain. Moving btclean to v4.35.0 is the likely path, since mathlib and Perennial track Lean releases.
2. Add SHA256H, SHA256H2, SHA256SU0 and SHA256SU1 to LNSym, with co-simulation on an M-series host, and offer the change upstream.
3. Load `compress4`'s linked bytes from a default arm64 build (without the `purego` tag), step them with `sym_n`, and prove the final state meets `Compress4Contract`. The main lemma relates one `SHA256H`/`SHA256H2` pair on 128-bit vectors to four of `Sha256Pure`'s rounds on 32-bit words.

`Compress4Contract` stays the boundary throughout.

## The amd64 kernel

`lanes_amd64.s` meets the same contract with SHA-NI, running two lanes at a time, behind a CPUID check for SHA-NI, SSE4.1 and SSSE3. Besides SHA256RNDS2, SHA256MSG1 and SHA256MSG2 it uses PSHUFB, PALIGNR, PSHUFD, PBLENDW, PUNPCKLQDQ and PADDD, with MOVOU for loads and stores. The x86-64 model on `isa-binary-proofs` (`BtcLean/Impl/ISA/X86`) has none of the SHA-NI instructions, and none of PSHUFB or PALIGNR either, so a proof there needs the same kind of extension as LNSym does for arm64: the instruction semantics from Intel's pseudocode, and a check of them against hardware. LNSym does not model x86, so the two kernels share the contract and the lane proofs above it, but not an instruction model. The arm64 kernel comes first because LNSym already has the rest of what it needs. If the toolchain coupling turns out to be unworkable, an in-tree model can discharge the same hypothesis later, and nothing above it changes. [Contract](../Verification/Btcd/Shrincs/Lanes.lean) · [Wiki index](README.md)
