#!/bin/zsh
# final.sh : puts the 400 shares together to the theorem Circ.a11 : IsMax 11 21 and lists everything it depends on.
cd "$(dirname "$0")"; M=400 D=4; export PATH=$PWD/toolchain/bin:$PATH LEAN_PATH=$PWD/build; n=$(ls build/run_$M | grep -c '^S[0-9]*\.olean$')
[ $n = $M ] || { echo "FAIL only $n of $M shares are finished"; exit 1; }
python3 assemble.py $M $D && lean --load-dynlib=$PWD/build/libCirc.dylib -o build/Main.olean build/Main.lean || { echo "FAIL final theorem"; exit 1; }
printf 'import Main\n#check (Circ.a11 : Circ.IsMax 11 21)\n#print axioms Circ.a11\n' > build/Audit.lean; lean build/Audit.lean > build/axioms.txt || { echo "FAIL audit"; exit 1; }
python3 tests/axioms.py build/axioms.txt $M
