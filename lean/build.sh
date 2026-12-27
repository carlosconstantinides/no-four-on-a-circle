#!/bin/zsh
# build.sh : compiles the proof (kernel check included) and turns the C code that Lean writes for Circ/Search.lean into a library, so that native_decide runs at full speed.
cd "$(dirname "$0")"; [ -x toolchain/bin/lean ] || { echo "no toolchain: run get_toolchain.sh first"; exit 1; }
export PATH=$PWD/toolchain/bin:$PATH LEAN_PATH=$PWD/build; mkdir -p build/Circ
for m in Defs Search Geom Sums Bound Words Sound Final; do lean -DwarningAsError=true -o build/Circ/$m.olean -c build/Circ/$m.c Circ/$m.lean || { echo "FAIL $m"; exit 1; }; done
I=(-O3 -mcpu=native -mno-outline -I toolchain/include -L toolchain/lib/lean -lleanshared)
cc $I -shared -fPIC -o build/libCirc.dylib build/Circ/Search.c 2> build/cc.txt || { cat build/cc.txt; exit 1; }
for m in Checks Path; do lean -o build/$m.olean -c build/$m.c tests/$m.lean && cc $I -Wl,-rpath,$PWD/toolchain/lib/lean -o build/$m build/Circ/{Defs,Search,Geom,Sums,Bound,Words,Sound,Final}.c build/$m.c 2>> build/cc.txt || exit 1; done
echo "PASS build: proof checked by the Lean kernel, library and test programs built"
