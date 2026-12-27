#!/bin/sh
# recheck.sh [JOBS] : builds everything and repeats all checks except the full runs. Each line starts with PASS or FAIL. About 20 minutes with 8 jobs.
cd "$(dirname "$0")"; J=${1:-8}; mkdir -p logs; O=logs/recheck.txt; : > $O; say(){ tee -a $O; }
./build.sh | say; grep -q "^PASS build" $O || exit 1
for k in 11 12; do ./bin/c4_n$k 9 selftest > logs/st$k.txt && echo "PASS $(cat logs/st$k.txt)" || echo "FAIL $(cat logs/st$k.txt)"; done | say
./tests/quick.sh | say
for e in 1 2 3; do ./bin/q4err${e}_n8 15 0 1 sets > logs/qe$e.txt; r=$(python3 tools/checksets.py 8 15 logs/qe$e.txt); case "$r" in *"invalid 0, different sets up to symmetry 421,"*) echo "FAIL deliberate error $e in program 2 is not noticed";; *) echo "PASS deliberate error $e in program 2 is noticed ($r)";; esac; done | say
for a in "5 9" "6 11" "7 14" "8 15" "9 18"; do ./tests/lists.sh $a $J; done | say
( python3 tests/plant.py 11 22 tests/sets/near22.txt bin/c4x_n11 45 1 3 & python3 tests/plant.py 11 21 tests/sets/set21.txt bin/c4x_n11 40 1 3 & python3 tests/plant.py 12 24 tests/sets/n12near24.txt bin/c4x_n12 45 1 3 & python3 tests/plant2.py 11 22 tests/sets/near22.txt bin/q4_n11 25 1 & python3 tests/plant2.py 11 21 tests/sets/set21.txt bin/q4_n11 25 1 & python3 tests/plant2.py 12 24 tests/sets/n12near24.txt bin/q4c3_n12 30 1 & python3 tests/plant.py 12 23 tests/sets/n12set23.txt bin/c4x_n12 40 1 1 & python3 tests/plant2.py 12 23 tests/sets/n12set23.txt bin/q4c3_n12 25 1 & wait ) | say
( python3 tests/plant.py 11 22 tests/sets/near22.txt bin/c4x_bug_n11 45 1 3; python3 tests/plant2.py 11 21 tests/sets/set21.txt bin/q4err3_n11 25 1 ) | sed -e 's/^FAIL \(.*\)$/PASS broken program is noticed: \1/;t' -e 's/^PASS /FAIL broken program is not noticed: /' | cut -c1-190 | say
for a in "11 22" "12 24"; do set -- $a; D=results/n$1_$2; live=$(./bin/c4_n$1 $2 cases x | grep -c ^LIVE); python3 tools/checklogs.py $1 $2 $live $D/program1.log $D/program2.log
sed '9d' $D/program1.log > logs/cut1.log; sed '17d' $D/program2.log > logs/cut2.log; [ $(python3 tools/checklogs.py $1 $2 $live logs/cut1.log logs/cut2.log | grep -c ^FAIL) = 2 ] && echo "PASS n=$1: logs with one line removed are refused" || echo "FAIL n=$1: incomplete logs are accepted"; done | say
r=$(cd p3 && python3 tally.py) && echo "PASS program 3, n=11, 22 points: $r" | say || echo "FAIL program 3, n=11, 22 points: $r" | say
./tests/tally3.sh | say
./tests/nodes.sh 11 22 q4 7 16 $J | say; ./tests/nodes.sh 12 24 q4c3 7 12 $J 3e8 | say
for a in "11 21 sets/n11_21points.txt" "12 23 sets/n12_23points.txt"; do r=$(python3 tools/checksets.py $a) && echo "PASS stored sets: $r" || echo "FAIL stored sets: $r"; done | say
./tests/it.sh $J | say        # the second problem, A399894
if [ -x lean/toolchain/bin/lean ]; then ./lean/check.sh | grep -v "^----" | sed 's/^\(....\) /\1 Lean: /' | say; else echo "(Lean proof not checked: run lean/get_toolchain.sh first, see lean/README.md)"; fi
p=$(grep -c ^PASS $O); f=$(grep -vc ^PASS $O | tr -d ' '); echo "---- $p passed, $((f)) not passed"; grep ^FAIL $O && exit 1 || exit 0
