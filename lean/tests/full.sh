#!/bin/zsh
# full.sh : after the full run, nanoda checks the finished theorem Circ.a11 as a whole. The 403 evaluated facts are the only extra axioms it is allowed to use, and each must literally say "share 22 400 4 K = true" (K = 0..399) or that a table check is true.
cd "$(dirname "$0")/.."; export PATH=$PWD/toolchain/bin:$PATH LEAN_PATH=$PWD/build; [ -e build/Main.olean ] || { echo "FAIL run ./final.sh first"; exit 1; }
leanexport Main -- Circ.a11 > build/full.ndjson || { echo "FAIL export"; exit 1; }
python3 - <<'P'
import json; c=json.load(open("nanoda.json")); c["export_file_path"]="build/full.ndjson"; n="._native.native_decide.ax_1_1"
c["permitted_axioms"]+=[f"Circ.Run.s{k}{n}" for k in range(400)]+[f"Circ.table{k}{n}" for k in (1,2,3)]; json.dump(c,open("build/nanoda_full.json","w"))
P
nanoda_bin build/nanoda_full.json > build/nanoda_full.txt 2>&1; tail -1 build/nanoda_full.txt | grep -q "^Checked .* with no errors" && echo "PASS nanoda, complete theorem: $(tail -1 build/nanoda_full.txt)" || echo "FAIL nanoda: $(tail -1 build/nanoda_full.txt)"
python3 tests/facts.py build/nanoda_full.txt
# con-ron does not support evaluated facts; check.sh uses it for the soundness proof only
