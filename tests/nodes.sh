#!/bin/sh
# nodes.sh N T Q4PROGRAM SEED K JOBS [MAXSTEPS [MAXCASE]] : reruns K random cases of the full run with the plain version of program 1, and K/2 random shares with program 2 (Q4PROGRAM = q4 or q4c3).
# Each must give exactly the number of positions (steps) recorded in results/nN_T. Pieces are drawn from the smaller ones: cases of 1e6 to MAXCASE positions, shares below MAXSTEPS steps (default 1.2e8 for both). The largest start first.
cd "$(dirname "$0")/.."; mkdir -p logs; export N=$1 T=$2 Q=$3 V; D=results/${V}n${N}_$T; python3 - "$D" "$4" "$5" "${7:-1.2e8}" "${8:-1.2e8}" <<'P' > logs/${V}pick$N.txt
import random,sys,re,collections
D=sys.argv[1]; random.seed(int(sys.argv[2])); k=int(sys.argv[3]); lim=float(sys.argv[4]); cap=float(sys.argv[5]); out=[]; s=collections.Counter()
for l in open(D+"/program1.log"):
    m=re.search(r"part (\d+) \d+/\d+ .* nodes (\d+) ",l); s[int(m[1])]+=int(m[2])
out+=[("1",i,s[i],0) for i in random.sample([i for i in s if 1e6<s[i]<cap],k)]
L=[re.search(r"share (\d+)/(\d+) .* steps (\d+) ",l) for l in open(D+"/program2.log")]; out+=[("2",m[1],m[3],m[2]) for m in random.sample([m for m in L if int(m[3])<lim],k//2)]
# the plain version is about 50 times slower per position than program 2
out.sort(key=lambda o:-int(o[2])*(50 if o[0]=="1" else 1)); [print(*o) for o in out]
P
xargs -P $6 -L1 sh -c 'if [ $0 = 1 ]; then r=$(./bin/${V}plain_n$N $T case $1 | awk "/^case/{print \$9}"); else r=$(./bin/${V}${Q}_n$N $T $1 $3 | awk "/^share/{print \$16}"); fi; [ "$r" = "$2" ] && echo "same $0 $1 $2" || echo "DIFFERENT $0 $1 recorded $2 now $r"' < logs/${V}pick$N.txt > logs/${V}nodes$N.txt
for p in 1 2; do w=$(grep -c "^$p " logs/${V}pick$N.txt); s=$(grep -c "^same $p " logs/${V}nodes$N.txt); d=$(grep -c "^DIFFERENT $p " logs/${V}nodes$N.txt); [ "$s" = "$w" ] && [ "$d" = 0 ] && [ "$w" -gt 0 ] && echo "PASS ${V}n=$N, program $p: $s of $w random pieces of the full run repeated with the same count" || echo "FAIL ${V}n=$N, program $p: $s of $w the same, $d different"; done
