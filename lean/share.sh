#!/bin/zsh
# share.sh T M D K : share K of M as a Lean theorem "Circ.share T M D K = true". Lean runs the search and accepts the theorem only if the result is true.
# A finished share has an .olean file and is skipped, so the run can be stopped and resumed.
cd "$(dirname "$0")"; T=$1 M=$2 D=$3 K=$4; R=build/run_$M; [ -s $R/S$K.olean ] && exit 0; mkdir -p $R
export PATH=$PWD/toolchain/bin:$PATH LEAN_PATH=$PWD/build
printf 'import Circ.Search\ntheorem Circ.Run.s%s : Circ.share %s %s %s %s = true := by native_decide\n' $K $T $M $D $K > $R/S$K.lean
a=$(date +%s); nice -n 5 lean --load-dynlib=$PWD/build/libCirc.dylib -o $R/S$K.tmp.olean $R/S$K.lean > $R/S$K.log 2>&1 && mv $R/S$K.tmp.olean $R/S$K.olean && echo "S$K ok $(( $(date +%s) - a )) s" >> $R/done.txt || echo "S$K FAILED" >> $R/failed.txt
