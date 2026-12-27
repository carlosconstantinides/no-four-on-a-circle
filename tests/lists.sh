#!/bin/sh
# lists.sh N T JOBS (REUSE=1: only evaluate saved output) : both programs list all sets of T points on the N x N grid; the lists must be identical up to symmetry. Also runs T+1, which must give nothing.
# A run without a single position counts as a failure, except when T is above the bound (5N-3)/2 of Lemma 1: then there is nothing to search.
cd "$(dirname "$0")/.."; N=$1; T=$2; J=$3; U=$((T+1)); K=24; L=logs/${V}l${N}; [ "$REUSE" = 1 ] || rm -f ${L}_*; export N T U K L V; [ "$V" = it_ ] && export RULE=IT
[ "$REUSE" = 1 ] || { i=0; while [ $i -lt $K ]; do echo "$T $i"; echo "$U $i"; i=$((i+1)); done | xargs -P $J -L1 sh -c './bin/${V}c4_n$N $0 count $1 $K > ${L}_p1_$0_$1.txt; ./bin/${V}q4_n$N $0 $1 $K sets > ${L}_p2_$0_$1.txt'; }
for X in $T $U; do
 z=0; [ $X -gt $(((5*N-3)/2)) ] && z=1
 a=$(cat ${L}_p1_${X}_*.txt | python3 tools/checksets.py $N $X); b=$(cat ${L}_p2_${X}_*.txt | python3 tools/checksets.py $N $X)
 c1=$(cat ${L}_p1_${X}_*.txt | grep -c 'COMPLETE$'); c2=$(cat ${L}_p2_${X}_*.txt | grep -c ' end$'); s=$(cat ${L}_p2_${X}_*.txt | awk -v z=$z '/^share/{if($9!="subtrees"||$11!="done") bad=1; d+=$12; t=$10} END{print (!bad&&d==t&&(t>0||(z&&t==0&&NR>0)))?"all":"NOT ALL"}')
 p1=$(cat ${L}_p1_${X}_*.txt | awk '/^SHARD/{for(i=1;i<=NF;i++) if($i ~ /^nodes=/){split($i,q,"="); n+=q[2]}} END{print n}'); p2=$(cat ${L}_p2_${X}_*.txt | awk '/^share/&&$15=="steps"{n+=$16} END{print n}')
 na=$(echo "$a" | sed 's/.*symmetry //'); nb=$(echo "$b" | sed 's/.*symmetry //'); r=FAIL
 if [ $c1 = $K ] && [ $c2 = $K ] && [ "$s" = all ] && [ "$na" = "$nb" ] && echo "$a $b" | grep -q "invalid 0.*invalid 0"; then case "$X:$na" in $U:0,*) r=PASS;; $T:0,*) r=FAIL;; $T:*) r=PASS;; esac; fi
 echo "$r ${V}n=$N T=$X: sets up to symmetry, program 1: $na; program 2: $nb; positions $p1 and $p2$([ $z = 1 ] && echo " (above the bound, nothing to search)")"; done
