#!/bin/sh
# nodes.sh N T Q4PROGRAM SEED K JOBS [MAXSTEPS] : reruns K random cases of the full run with the plain version of program 1, and K/2 random shares with program 2 (Q4PROGRAM = q4 or q4c3).
# Each must give exactly the number of positions (steps) recorded in results/nN_T. Pieces are drawn from the smaller ones: cases of 1e6 to 1.2e8 positions, shares below MAXSTEPS steps (default 1.2e8).
cd "$(dirname "$0")/.."; mkdir -p logs; export N=$1 T=$2 Q=$3; D=results/n${N}_$T; python3 - "$D" "$4" "$5" "${7:-1.2e8}" <<'P' > logs/pick$N.txt
import random,sys,re,collections
D=sys.argv[1]; random.seed(int(sys.argv[2])); k=int(sys.argv[3]); lim=float(sys.argv[4]); s=collections.Counter()
for l in open(D+"/program1.log"):
    m=re.search(r"part (\d+) \d+/\d+ .* nodes (\d+) ",l); s[int(m[1])]+=int(m[2])
[print("1",i,s[i],0) for i in random.sample([i for i in s if 1e6<s[i]<1.2e8],k)]
L=[re.search(r"share (\d+)/(\d+) .* steps (\d+) ",l) for l in open(D+"/program2.log")]; [print("2",m[1],m[3],m[2]) for m in random.sample([m for m in L if int(m[3])<lim],k//2)]
P
xargs -P $6 -L1 sh -c 'if [ $0 = 1 ]; then r=$(./bin/plain_n$N $T case $1 | awk "/^case/{print \$9}"); else r=$(./bin/${Q}_n$N $T $1 $3 | awk "/^share/{print \$16}"); fi; [ "$r" = "$2" ] && echo "same $0 $1 $2" || echo "DIFFERENT $0 $1 recorded $2 now $r"' < logs/pick$N.txt > logs/nodes$N.txt
for p in 1 2; do w=$(grep -c "^$p " logs/pick$N.txt); s=$(grep -c "^same $p " logs/nodes$N.txt); d=$(grep -c "^DIFFERENT $p " logs/nodes$N.txt); [ "$s" = "$w" ] && [ "$d" = 0 ] && [ "$w" -gt 0 ] && echo "PASS n=$N, program $p: $s of $w random pieces of the full run repeated with the same count" || echo "FAIL n=$N, program $p: $s of $w the same, $d different"; done
