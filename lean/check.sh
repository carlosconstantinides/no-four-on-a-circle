#!/bin/zsh
# check.sh : checks the proof without repeating the long run (about 3 minutes). Each line starts with PASS or FAIL.
cd "$(dirname "$0")"; mkdir -p build; O=build/check.txt; : > $O; say(){ tee -a $O }; export PATH=$PWD/toolchain/bin:$PATH LEAN_PATH=$PWD/build
grep -rnwE 'sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|csimp|debug.skipKernelTC' Circ > build/words.txt && echo "FAIL forbidden word: $(head -1 build/words.txt)" | say || echo "PASS the proof files contain no sorry, axiom, native_decide or similar" | say
./build.sh | say; grep -q "^PASS build" $O || exit 1
printf 'import Circ.Final\n#print axioms Circ.max_of_shares\n#print axioms Circ.concyclic_iff\n#print axioms Circ.S21_valid\n' > build/A.lean
[ $(lean build/A.lean | grep -c "depends on axioms: \[propext, Classical.choice, Quot.sound\]$") = 3 ] && echo "PASS the soundness proof uses only the three standard axioms" | say || echo "FAIL axioms" | say
leanexport Circ.Final -- Circ.max_of_shares Circ.concyclic_iff Circ.S21_valid > build/sound.ndjson
r=$(nanoda_bin nanoda.json 2>&1 | tail -1); case "$r" in Checked*"with no errors") echo "PASS second proof checker, nanoda: $r";; *) echo "FAIL nanoda: $r";; esac | say
r=$(con-ron --jobs=1 build/sound.ndjson 2>&1 | tail -1); case "$r" in con-ron:\ accepted*) echo "PASS third proof checker, $r";; *) echo "FAIL $r";; esac | say
./tests/errors.sh | say
r=$(./build/Checks 22 400 4 | tr '\n' ' '); case "$r" in *"okInf true okInit true okTab true"*) echo "PASS table checks: $r";; *) echo "FAIL table checks: $r";; esac | say
# shares that must be refused: with target 21, a share that contains a known set with 21 points
k=$(head -1 tests/sets21.txt | ./build/Path 21 20000 4); rm -rf build/run_20000; ./share.sh 21 20000 4 $k; grep -q "is false" build/run_20000/S$k.log && [ ! -e build/run_20000/S$k.olean ] && echo "PASS with target 21, share $k contains a known set, and Lean refuses the theorem" | say || echo "FAIL share $k is accepted with target 21" | say
if [ -e build/run_400/S0.olean ]; then ./final.sh | say; fi
f=$(grep -vc "^PASS" $O | tr -d ' '); echo "---- $(grep -c ^PASS $O) passed, $f not passed"; [ "$f" = 0 ]
