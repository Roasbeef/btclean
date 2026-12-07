# SHRINCS differential corpus from btcd

`main.go` is a deterministic generator. It drives btcd's Go SHRINCS package
(`github.com/btcsuite/btcd/shrincs`, btcd PR 2707) and writes three CSV files.
`Tests/ShrincsVectors.lean` then compares the Lean transcription
(`BtcLean/Crypto/Shrincs/`) against them. All randomness comes from a fixed
ChaCha8 seed, so every run writes the same bytes.

The generator runs against the shrincs package at btcd commit
`3212ee8e20b75a604fc4b5227da2b2581b30b7dd`. The later commit
`fb1633bf72b1aa63337054b5d981214f05a3a090` changes only `testdata/`, so either
checkout gives the same corpus.

| File | Header | Rows | SHA-256 |
| --- | --- | --- | --- |
| `keygen_cases.csv` | `seed,structure,seckey,pubkey` | 20 | `65be0e6a61a0ae10b749eaf54604c14ef67fab838aa984675f693e4f985e737c` |
| `sign_cases.csv` | `name,seckey,pubkey,message,ctx,opt_rand,state_ctr,signature` | 62 (4 stateless) | `f5ec18c780debca9cf073a6914c155317614b4551834d3293867e519df785b61` |
| `verify_cases.csv` | `name,pubkey,message,ctx,signature,valid` | 3,693 (48 valid) | `269ca381a940a0088f32e27c66601ddd05d475dbb1a045a628d6a8a85051de7e` |

- **Keygen rows** cover both shapes over a range of depths.
- **Sign rows** cover stateful signing up to unbalanced depth 255 and
  balanced depth 10, counters up to `2^64 - 1`, contexts of 0 to 255 bytes,
  and stateless fallback.
- **Verify rows** are valid signatures plus systematic mutations of each
  one. They include stateful signatures crafted at leaf positions that no key
  small enough to generate can reach (depths 56 to 255, indexes up to
  `2^64 - 1`), public keys of 0, 47 and 49 bytes, and 256-byte contexts. The
  `valid` column is the result of Go's `Verify`. A public key that Go's
  `ParsePublicKey` rejects is recorded as `0`.

The corpus is not committed.

To regenerate it, point the `replace` directive at a btcd checkout. Do this
in a copy outside the repository, so that the edited `go.mod` and the output
stay out of the tree:

```sh
cp main.go go.mod /some/scratch/dir/ && cd /some/scratch/dir
go mod edit -replace github.com/btcsuite/btcd/shrincs=/path/to/btcd/shrincs
mkdir out && GOFLAGS=-mod=mod GOPROXY=off go run . out
shasum -a 256 out/*.csv
```

A run takes about three seconds. Check the digests against the table above,
then run the Lean comparison:

```sh
BTCLEAN_SHRINCS_GO_CORPUS=/some/scratch/dir/out lake test
```

Two more modes exist for manual inspection; the Lean tests do not read their
output. `go run . out probes` prints Go's behaviour on inputs outside the
corpus format. `go run . out tampered` writes signatures made with secret
keys whose stored fields were altered.
