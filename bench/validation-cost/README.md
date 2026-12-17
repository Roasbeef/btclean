# Timings behind the validation cost model

These programs measured the numbers in `Tests/ValidationCost.lean`. Each
prints the median of 15 batches in nanoseconds. On macOS with Homebrew:

```
S=$(brew --prefix secp256k1) O=$(brew --prefix openssl@4)
cc -O2 -I$S/include -I$O/include -L$S/lib -L$O/lib bench.c -lsecp256k1 -lcrypto -o bench
cc -O2 -I$S/include -L$S/lib tweak.c -lsecp256k1 -o tweak
c++ -O2 -std=c++20 ops.cc -o ops
c++ -O2 -std=c++20 roll.cc -o roll
c++ -O2 -std=c++20 moves.cc -o moves
```

`bench` times BIP340, SHA-256, RIPEMD-160 and the P-521 group equation,
`tweak` the Taproot output key check, `ops` element copies and truth tests,
`roll` `OP_ROLL` on 998 elements, and `moves` the opcodes that copy or test an
element and leave the stack as it was.
