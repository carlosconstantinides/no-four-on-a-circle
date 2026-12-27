#!/bin/zsh
# errors.sh : five deliberate errors in the search. For each one the soundness proof must fail to compile.
cd "$(dirname "$0")/.."; export PATH=$PWD/toolchain/bin:$PATH
one(){ # NAME OLD NEW
 W=build/err_$1; rm -rf $W; mkdir -p $W/build/Circ; cp -r Circ $W/; python3 - $W/Circ/Search.lean "$2" "$3" <<'P' || { echo "FAIL error $1 could not be inserted"; return }
import sys; p,a,b=sys.argv[1:]; s=open(p).read(); sys.exit(1) if s.count(a)!=1 else open(p,"w").write(s.replace(a,b))
P
 for m in Defs Search Geom Sums Bound Words Sound Final; do ( cd $W; LEAN_PATH=$PWD/build lean -o build/Circ/$m.olean Circ/$m.lean > $m.log 2>&1 ) || { [ $m = Search ] && echo "FAIL error $1: the changed search does not compile" || echo "PASS deliberate error ($1): the proof fails in $m.lean"; return }; done; echo "FAIL deliberate error ($1): the proof still compiles"; }
one bound_too_small 'n1 + u + (if v < n3 then v else n3)' 'n1 + u + (if v < n3 then v else n3) - 1' &
one table_check_too_weak '(p != a && p != b && a != b && detN p a b q == 0)' '(p != a && p != b && a != b)' &
one open_branch_closed $'let l\' := pick t T s\n      if l\' = 63 then false else srch t T n s l\'' $'let l\' := pick t T s\n      if l\' = 63 then true else srch t T n s l\'' &
one chosen_points_lost '{ r0 := (s.r0 &&& ~~~g0) ||| i0,' '{ r0 := (s.r0 &&& ~~~g0),' &
one share_left_out 'if s.hash % M = k then srch t T n s l else true' 'if s.hash % M = k + 1 then srch t T n s l else true' & wait
