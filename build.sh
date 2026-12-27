#!/bin/sh
# builds everything into bin/ (Apple clang; other compilers on arm64 should work, x86 needs a port of the vector code in p1/c4.cpp)
cd "$(dirname "$0")"; mkdir -p bin logs; F="-O3 -mcpu=native -std=c++17 -Icompat"; e=bin/errors.txt; : > $e
for k in 5 6 7 8 9 10 11 12; do clang++ $F -DNN=$k -o bin/c4_n$k p1/c4.cpp 2>>$e & cc -O3 -mcpu=native -DN=$k -o bin/q4_n$k p2/q4.c 2>>$e & done; wait
cc -O3 -mcpu=native -DN=12 -DCUT=3 -o bin/q4c3_n12 p2/q4.c 2>>$e &   # the build used for the full run at n = 12
for k in 8 11 12; do clang++ $F -DAVAIL -DNN=$k -o bin/plain_n$k ref/c4_plain.cpp 2>>$e & done
for k in 11 12; do clang++ $F -DEXEMPT -DNN=$k -o bin/c4x_n$k p1/c4.cpp 2>>$e & done
for b in 1 2 3 4; do clang++ $F -DBUG=$b -DNN=8 -o bin/bug${b}_n8 p1/c4.cpp 2>>$e & done; clang++ $F -DBUG=2 -DEXEMPT -DNN=11 -o bin/c4x_bug_n11 p1/c4.cpp 2>>$e &
for b in 1 2 3; do cc -O3 -mcpu=native -DERR=$b -DN=8 -o bin/q4err${b}_n8 p2/q4.c 2>>$e & done; cc -O3 -mcpu=native -DERR=3 -DN=11 -o bin/q4err3_n11 p2/q4.c 2>>$e & clang++ $F -o bin/near tests/near.cpp 2>>$e & wait
# the second problem (A399894, no isosceles trapezium): the same sources with -DIT
for k in 5 6 7 8 9 10 11 12; do clang++ $F -DIT -DNN=$k -o bin/it_c4_n$k p1/c4.cpp 2>>$e & cc -O3 -mcpu=native -DIT -DN=$k -o bin/it_q4_n$k p2/q4.c 2>>$e & done; wait
cc -O3 -mcpu=native -DIT -DN=12 -DCUT=3 -o bin/it_q4c3_n12 p2/q4.c 2>>$e &   # the build used for the full run at n = 12
for k in 8 11 12; do clang++ $F -DIT -DAVAIL -DNN=$k -o bin/it_plain_n$k ref/c4_plain.cpp 2>>$e & done
for k in 11 12; do clang++ $F -DIT -DEXEMPT -DNN=$k -o bin/it_c4x_n$k p1/c4.cpp 2>>$e & done
for b in 1 2 3 4; do clang++ $F -DIT -DBUG=$b -DNN=8 -o bin/it_bug${b}_n8 p1/c4.cpp 2>>$e & done; clang++ $F -DIT -DBUG=2 -DEXEMPT -DNN=11 -o bin/it_c4x_bug_n11 p1/c4.cpp 2>>$e &
for b in 1 2 3; do cc -O3 -mcpu=native -DIT -DERR=$b -DN=8 -o bin/it_q4err${b}_n8 p2/q4.c 2>>$e & done; cc -O3 -mcpu=native -DIT -DERR=2 -DN=11 -o bin/it_q4err2_n11 p2/q4.c 2>>$e & clang++ $F -o bin/near_it tests/near_it.cpp 2>>$e & wait
n=$(ls bin | grep -vc errors); if grep -q "error:" $e || [ $n -ne 64 ]; then echo "FAIL build ($n of 64 programs, see $e)"; exit 1; fi; echo "PASS build: $n programs"
