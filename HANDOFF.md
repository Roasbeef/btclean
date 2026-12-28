# Handoff: the cryptography under the spend theorems

This note is for the work that replaces the assumed contracts of the hash functions and of
secp256k1 with proofs about the linked machine code, against the definitions in `BtcLean/Crypto`.
It was written on 2026-12-28. The work stopped here to make a checkpoint.

The detail is in [BtcLean/Impl/ISA/README.md](BtcLean/Impl/ISA/README.md), in the section
"Core's secp256k1 functions on RV64" and its part "Work that remains for the signature checks".

## Proved

* Core and btcd on RV64 and Core on x86-64: the hash functions and the spend theorems run the
  linked hash code.
* btcd on x86-64: the spend theorem with the linked hash functions.
* secp256k1 of Core on RV64: field, scalar and point functions and the square root, and the
  parsing of public keys, x-only keys and signatures. The RV64 Core spend theorems run the four
  linked parsers.
* The modular inverse, in part: `update_de_62`, `update_fg_62_var`, `normalize_62`,
  `scalar_to_signed62`, the division steps as mathematics, and one turn of the inner loop of
  `modinv64_var` (`divsteps_step`).

The headline theorems are listed in `Tests/AxiomAudit.lean`.

## Half done

The variable time modular inverse, `secp256k1_modinv64_var`. There is no unfinished Lean code:
every module on the branch is imported and builds. What is missing:

1. The whole inner loop. Run the segment `divsteps` with `Function.reaches`, take the branch at
   `0x6a9c7c` with `branch_leads`, and use induction on the number of steps left. `divsteps_step`
   is the step of that induction.
2. The code around it: the start of a batch (`Batch.start`), the outer loop, the calls of the two
   updates, the test for `g = 0`, the shorter length, and `normalize_62` at the end.

## Next, after the inverse

1. The conversion back from 62-bit limbs, inside `secp256k1_ecdsa_sig_verify`.
2. `secp256k1_ecmult` (Strauss), with the tables of multiples of `G`. This is the largest part
   and the one with the most risk.
3. The join into the spend theorems, which removes the ECDSA contract from `Unparsed`.

After ECDSA come the Schnorr and tweaked key checks, then x86-64 and btcd. None of these is
started.

## Assumed

* secp256k1: the contracts for the ECDSA check, the Schnorr check and the tweaked key check.
* btcd: the contracts for secp256k1. Its parsers and checks are not replaced on either machine.
* Core on x86-64: the contracts for secp256k1.
* `__ctzdi2` of libgcc: it counts the zero bits (`CountsZeros`), and it keeps the saved
  registers and the return address.
* The Go runtime, and Core's allocator and exception runtime, belong to other work.

## Checks

```
lake build Tests.AxiomAudit
```

The only axioms are `propext`, `Classical.choice`, `Quot.sound` and `bv_decide` certificates.
Commits carry only the author's attribution.
