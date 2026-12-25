#!/bin/sh
# nodes11.sh SEED K JOBS : reruns K random cases of the n = 11, 22 point search with the plain version of program 1, and K/2 random shares with program 2.
# Each must give exactly the number of positions (steps) recorded in results/n11_22.
cd "$(dirname "$0")/.."; mkdir -p logs; python3 - "$1" "$2" <<'P' > logs/pick.txt
import random,sys,re,collections
random.seed(int(sys.argv[1])); k=int(sys.argv[2]); s=collections.Counter()
for l in open("results/n11_22/program1.log"):
    m=re.search(r"part (\d+) \d+/\d+ .* nodes (\d+) ",l); s[int(m[1])]+=int(m[2])
[print("1",i,s[i]) for i in random.sample([i for i in s if 1e6<s[i]<1.2e8],k)]
L=[re.search(r"share (\d+)/\d+ .* steps (\d+) ",l) for l in open("results/n11_22/program2.log")]; [print("2",m[1],m[2]) for m in random.sample([m for m in L if int(m[2])<1.2e8],k//2)]
P
xargs -P $3 -L1 sh -c 'if [ $0 = 1 ]; then r=$(./bin/plain_n11 22 case $1 | awk "/^case/{print \$9}"); else r=$(./bin/q4_n11 22 $1 400 | awk "/^share/{print \$16}"); fi; [ "$r" = "$2" ] && echo "same $0 $1 $2" || echo "DIFFERENT $0 $1 recorded $2 now $r"' < logs/pick.txt > logs/nodes11.txt
for p in 1 2; do w=$(grep -c "^$p " logs/pick.txt); s=$(grep -c "^same $p " logs/nodes11.txt); d=$(grep -c "^DIFFERENT $p " logs/nodes11.txt); [ "$s" = "$w" ] && [ "$d" = 0 ] && [ "$w" -gt 0 ] && echo "PASS n=11, program $p: $s of $w random pieces of the full run repeated with the same count" || echo "FAIL n=11, program $p: $s of $w the same, $d different"; done
