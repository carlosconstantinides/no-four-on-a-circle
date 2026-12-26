#!/bin/sh
# tally3.sh : the log check of program 3 must refuse a log with a missing case, a repeated case, a cut-off line, or a set that was found.
cd "$(dirname "$0")/.."; mkdir -p logs; A=p3/n11_22_0.log; B=p3/n11_22_1.log; L=logs/p3bad.log; n=0
python3 p3/tally.py 6056 $A $B > /dev/null || { echo "FAIL program 3: the complete log is refused"; exit 1; }
t(){ if python3 p3/tally.py 6056 $L $B > logs/p3bad.txt; then echo "FAIL program 3: a log with $1 is accepted"; else n=$((n+1)); fi; }
sed '100d' $A > $L; t "a missing case"
sed '100p' $A > $L; t "a repeated case"
sed '100s/ end$//' $A > $L; t "a cut-off line"
sed '100s/found 0/found 1/' $A > $L; t "a set that was found"
cmp -s $A $L && echo "FAIL program 3: the test did not change the log"
[ $n = 4 ] && echo "PASS program 3: logs with a missing case, a repeated case, a cut-off line or a set are refused"
