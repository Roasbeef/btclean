#!/usr/bin/env bash
# Compare one input per row with clients built from pinned git archives.
set -euo pipefail

if [[ $# != 3 ]]; then
    echo "usage: bash run.sh BTCD_GIT BITCOIN_GIT NEW_OUTPUT_DIR" >&2
    exit 2
fi

here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../.." && pwd)
mkdir "$3"
out=$(cd "$3" && pwd)
mkdir "$out/btcd" "$out/core"
git -C "$1" archive 4024e5693afc1284a35e3e4107b7e490ab2a666c | tar -x -C "$out/btcd"
git -C "$2" archive 110183746150428e6385880c79f8c5733b1361ba | tar -x -C "$out/core"

cd "$root"
lake build BtcLean.Impl.ISA.Spend.ConsensusFlags BtcLean.Impl.ISA.Spend.LegacyHashUnexpected \
    BtcLean.Impl.ISA.Spend.LegacyHashModeFour BtcLean.Impl.ISA.Spend.LegacyHashEncodedFour \
    Tests.PinnedFixture >"$out/lake.log"
lake env lean --run "$here/P2PKH.lean" >"$out/full.tsv"

cd "$out"
export GOWORK=off GOTOOLCHAIN=go1.26.11 GOENV=off GOFLAGS= GOEXPERIMENT= CGO_ENABLED=0
go -C btcd build -mod=readonly -trimpath -buildvcs=false -o "$out/native-btcd" "$here/btcd.go"
./native-btcd <full.tsv >go.tsv

# Use the crypto targets selected by this host's Core configuration.
(
    cd core
    ./autogen.sh
    ./configure --disable-wallet --without-gui --disable-bench --disable-tests \
        --disable-fuzz-binary --without-miniupnpc --without-natpmp --disable-zmq
    make -C src -j3 -f Makefile -f - p2pkh-libs <<'MAKE'
p2pkh-libs: libbitcoin_consensus.a libbitcoin_util.a $(LIBBITCOIN_CRYPTO)
MAKE
    make -C src/secp256k1 -j2 libsecp256k1.la
) >build.log 2>&1

crypto=(core/src/crypto/.libs/libbitcoin_crypto_base.a)
for lib in core/src/crypto/.libs/libbitcoin_crypto_*.a; do
    if [[ $lib != "${crypto[0]}" ]]; then crypto+=("$lib"); fi
done
c++ -std=c++20 -O1 -DHAVE_CONFIG_H -Icore/src -Icore/src/config -Icore/src/secp256k1/include \
    "$here/core.cpp" core/src/libbitcoin_consensus.a core/src/libbitcoin_util.a \
    "${crypto[@]}" \
    core/src/secp256k1/.libs/libsecp256k1.a -o native-core
./native-core <full.tsv >core.tsv

# Freeze the complete inputs, error stages and status codes, including row order.
shasum -a 256 -c "$here/SHA256SUMS"
awk -F '\t' '$3 == "true" { passed++ } END {
    printf "%d P2PKH decisions matched per client (%d true, %d false)\n", NR, passed, NR-passed
}' go.tsv
