#!/bin/sh
# run_q.sh N T JOBS   (V=it_ in the environment: the problem without isosceles trapezia)   resumable run: every unit of work in work/nN_T/queue.txt ("I R M") gets its own result file; finished ones are skipped.
N=$1; T=$2; J=$3; D=work/${V}n${N}_$T; mkdir -p $D/res; export N T D V
xargs -P $J -L1 sh -c 'f=$D/res/c$0_$1_$2.txt; [ -s $f ] && exit 0; nice -n 5 ./bin/${V}c4_n$N $T part $0 $1 $2 > $f.tmp.$$ && grep -q " done$" $f.tmp.$$ && mv $f.tmp.$$ $f' < $D/queue.txt
echo "queue ended $(date '+%F %T')" >> $D/status.txt
