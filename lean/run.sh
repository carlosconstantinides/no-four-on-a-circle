#!/bin/zsh
# run.sh [JOBS] : the whole search for 22 points as 400 Lean theorems (about 11 core-hours on an M1 Max), then the final theorem. Resumable: finished shares are skipped.
cd "$(dirname "$0")"; J=${1:-8} T=22 M=400 D=4; R=build/run_$M; mkdir -p $R; echo "start $(date)" >> $R/status.txt
[ -s $R/code.sha ] || shasum -a 256 Circ/Search.lean build/Circ/Search.olean build/Circ/Search.c build/libCirc.dylib > $R/code.sha
shasum -c $R/code.sha > /dev/null || { echo "the search code has changed since this run began"; exit 1; }
seq 0 $((M-1)) | xargs -P $J -L1 ./share.sh $T $M $D
echo "queue ended $(date), finished $(ls $R | grep -c '^S[0-9]*\.olean$') of $M" >> $R/status.txt; tail -1 $R/status.txt; ./final.sh
