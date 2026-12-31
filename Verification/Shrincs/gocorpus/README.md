# SHRINCS differential corpus from btcd

`main.go` is a deterministic generator. It drives btcd's Go SHRINCS package
(`github.com/btcsuite/btcd/shrincs`, btcd PR 2707) and writes three CSV files.
`Tests/ShrincsVectors.lean` then compares the Lean transcription
(`BtcLean/Crypto/Shrincs/`) against them. All randomness comes from a fixed
ChaCha8 seed, so every run writes the same bytes.

Use the shrincs package at btcd commit
`d6721aac624b887d9b81c030984aaa28a751577e`. It caps serialized leaf
indexes at four bytes. State counters and the index fields in hash inputs
still use eight bytes. The Goose proof pin at
`285334a0fda70ae547c9f831b5c2a735f31fa917` reproduces the same three
files byte for byte.

| File | Header | Rows | SHA-256 |
| --- | --- | --- | --- |
| `keygen_cases.csv` | `seed,structure,seckey,pubkey` | 23 | `094e263c98ea96f05a437f9405b95d1e25f770f4cc6418f2a15a2251ea4ed0ff` |
| `sign_cases.csv` | `name,seckey,pubkey,message,ctx,opt_rand,state_ctr,signature` | 67 (4 stateless) | `1ee5e560e42a4041a650cce3e38e47230f7de603e407fa00560561d3289303e3` |
| `verify_cases.csv` | `name,pubkey,message,ctx,signature,valid` | 4,654 (58 valid) | `f149b17ff20deb07545aaae6c6731bf9cf9c872026b77dd7847bc9779b52ae7f` |

- **Keygen rows** cover both shapes over a range of depths.
- **Sign rows** cover stateful signing up to unbalanced depth 255 and
  balanced depth 10, counters up to `2^64 - 1`, contexts of 0 to 255 bytes,
  and stateless fallback.
- **Verify rows** are valid signatures plus systematic mutations of each
  one. Synthetic paths cover depths 31, 32, 33 and 255 with indexes up to
  `2^32 - 1`. The verifier rejects all 17 signatures with the previous
  draft's wider index encoding. Other cases cover public keys of 0, 47 and
  49 bytes and 256-byte contexts. The
  `valid` column is the result of Go's `Verify`. A public key that Go's
  `ParsePublicKey` rejects is recorded as `0`.

The corpus is not committed.

To regenerate it, point the `replace` directive at a btcd checkout. Do this
in a copy outside the repository, so that the edited `go.mod` and the output
stay out of the tree. The offline command assumes the btcd module's
`golang.org/x/sys` dependency is already in the Go module cache.

```sh
cp main.go go.mod /some/scratch/dir/ && cd /some/scratch/dir
go mod edit -replace github.com/btcsuite/btcd/shrincs=/path/to/btcd/shrincs
mkdir out && GOFLAGS=-mod=mod GOPROXY=off go run . out
shasum -a 256 out/*.csv
```

Check the digests against the table above, then run the Lean comparison
from the repository root.

```sh
BTCLEAN_SHRINCS_GO_CORPUS=/some/scratch/dir/out lake test
```

The generator also supports two manual checks in the scratch directory.
`go run . out probes` checks layout validation at balanced depths 31, 32
and 33 without computing the trees. `go run . out tampered` records the
signatures or errors for altered secret keys. Lean reads only the three
files in the table.
