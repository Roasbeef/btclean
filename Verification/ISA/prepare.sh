#!/usr/bin/env bash
# Rebuild the fork from a Git object and extract the unmodified Core releases.
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
repo=${1:?Pass the path to a Roasbeef/btcd checkout containing 4024e569.}
out=${2:-"$here/../../.lake/isa"}
rev=4024e5693afc1284a35e3e4107b7e490ab2a666c
mkdir -p "$out/core28"
out=$(cd "$out" && pwd)

# The user's index, untracked files and local module replacements stay outside the build.
src=$(mktemp -d "$out/src.XXXXXXXX")
trap 'rm -rf "$src"' EXIT
git -C "$repo" archive "$rev" | tar -xf - -C "$src"
export GOENV=off GOFLAGS= GOEXPERIMENT= GOWORK=off GOTOOLCHAIN=go1.26.11
for arch in riscv64 amd64; do
    GOOS=linux GOARCH=$arch GOAMD64=v1 GORISCV64=rva20u64 CGO_ENABLED=0 \
        go -C "$src" build -mod=readonly -trimpath -buildvcs=false -o "$out/btcd-$arch" .
done

cd "$out/core28"
while read -r digest file; do
    if [[ ! -f "$file" ]]; then
        curl --fail --location --proto '=https' --output "$file.part" \
            "https://bitcoincore.org/bin/bitcoin-core-28.0/$file"
        mv "$file.part" "$file"
    fi
    printf '%s  %s\n' "$digest" "$file" | shasum -a 256 -c -
done < "$here/core.SHA256SUMS"
for arch in riscv64 x86_64; do
    mkdir -p "$arch"
    archive="bitcoin-28.0-$arch-linux-gnu"
    tar -xOf "$archive.tar.gz" bitcoin-28.0/bin/bitcoind > "$arch/bitcoind"
    tar -xOf "$archive-debug.tar.gz" bitcoin-28.0/bin/bitcoind.dbg > "$arch/bitcoind.dbg"
done
go -C "$here" run . "$out"
