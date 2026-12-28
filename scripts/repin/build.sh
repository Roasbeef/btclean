#!/usr/bin/env bash
# build.sh <rev> <toolchain> <label>
set -euo pipefail
rev=$1 tc=$2 label=$3
out=/home/user/work/bin/$label; mkdir -p "$out"
src=/home/user/work/src/$label; rm -rf "$src"; mkdir -p "$src"
git -C /home/user/roasbeef/btcd archive "$rev" | tar -xf - -C "$src"
export GOENV=off GOFLAGS= GOEXPERIMENT= GOWORK=off GOTOOLCHAIN=$tc
for arch in riscv64 amd64; do
  GOOS=linux GOARCH=$arch GOAMD64=v1 GORISCV64=rva20u64 CGO_ENABLED=0 \
    go -C "$src" build -mod=readonly -trimpath -buildvcs=false -o "$out/btcd-$arch" .
done
sha256sum "$out"/btcd-*
