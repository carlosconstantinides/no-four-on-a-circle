#!/bin/sh
# run_q4.sh N T SHARES JOBS   (Q4=name uses bin/name_nN instead of bin/q4_nN)   resumable run of program 2: share R of SHARES -> work2/nN_T/res/R.txt, finished shares are skipped
N=$1; T=$2; M=$3; J=$4; D=work2/${V}n${N}_$T; mkdir -p $D/res; export N T M D V; echo "$M" > $D/shares.txt
i=0; while [ $i -lt $M ]; do echo $i; i=$((i+1)); done | xargs -P $J -L1 sh -c 'f=$D/res/$0.txt; [ -s $f ] && exit 0; nice -n 5 ./bin/${V}${Q4:-q4}_n$N $T $0 $M sets > $f.tmp.$$ && grep -q " end$" $f.tmp.$$ && mv $f.tmp.$$ $f'
echo "queue ended $(date '+%F %T')" >> $D/status.txt
