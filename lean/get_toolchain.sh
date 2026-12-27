#!/bin/bash
# Downloads the official Lean release archive into ./toolchain, checks its SHA-256 and unpacks
# the parts that are needed (about 1 GB). Nothing is installed outside this folder.
# Needs: curl, shasum, tar, all part of macOS (its tar also opens zip files). Apple silicon only.
set -euo pipefail
cd "$(dirname "$0")"
V=4.37.1
SHA=9a8b6e4ada5a92736a48dbb841fe7ce8a87a716adaa1b55cf84734e6c73f409d
URL=https://github.com/leanprover/lean4/releases/download/v$V/lean-$V-darwin_aarch64.zip
[ ! -e toolchain ] || { echo "toolchain/ already exists"; exit 1; }
mkdir toolchain
curl -fL -sS -o toolchain/lean.zip "$URL"
echo "$SHA  toolchain/lean.zip" | shasum -a 256 -c -
tar -xf toolchain/lean.zip -C toolchain --strip-components 1 \
  --exclude '*.a' --exclude '*libclang-cpp*' --exclude '*libLLVM*' --exclude '*/bin/clang*' \
  --exclude '*/bin/*lld*' --exclude '*/bin/llvm-ar' --exclude '*.ilean' --exclude '*/src/*' \
  --exclude '*/lib/lean/Lake/*' --exclude '*/lib/lean/Lean/*' --exclude '*/lib/lean/Std/*'
rm toolchain/lean.zip
toolchain/bin/lean --version
du -sh toolchain
