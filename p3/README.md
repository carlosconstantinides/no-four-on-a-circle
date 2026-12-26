# Program 3: the n = 11 search on a different type of computer

`third.cpp` was written in a separate chat that had read `PROOF.md` but had not seen programs 1 and 2. It ran on an Intel Xeon and was compiled with GCC.

- **22 points at n = 11:** all 6056 cases finished, no set found. 43,998,202,398 positions, 1.3 core-hours. The log has one line per case: `n11_22_0.log`, `n11_22_1.log`. Check it with `python3 tally.py`.
- **Known values:** for n = 5 to 10 it finds 13, 58, 2, 421, 1 and 403 optimal sets up to symmetry, and none with one more point.
- **Hidden sets:** `near22.txt` has 20 sets of 22 points that break the rule in at most three quadruples. With exactly those quadruples switched off, all 20 are found among random extra cells. The same holds for 7 valid sets of 21 points in `valid21.txt`.
- **Deliberate errors:** with the pair budget one too small it finds 21 instead of 421 sets at n = 8. With one branch missing on some lines it finds 1 instead of 421, and none of the 20 hidden sets.

It branches like program 1: it takes the row or column that leaves the fewest choices. The rest is different. It stores the grid as 16-bit rows, looks up a table of circles made from the equation of the circle through three points, and uses the symmetry of the square until none is left. That gives 6056 cases.

## One rule that is not in PROOF.md

The bound is Lemma 2 with a stricter count of rows. Let r be the number of values y₁ + y₂ that occur among the available cells of the row and are not used by a pair of chosen points yet.

- A row counts for a₁ only if r ≥ 1.
- A row with two chosen points counts for a₂ only if r ≥ 2, any other row only if r ≥ 3.

Reason: the second point in a row makes one new pair and the third makes two. By Lemma 1 all pairs of a valid set have different values, so the new values must be unused, and they must occur in that row. The same holds for columns.

## Run it

Needs GCC and an x86 processor with AVX-512 (Intel Ice Lake or newer, AMD Zen 4 or newer).

    g++ -O3 -march=native -std=c++17 -DN=11 -DKINC=6 -o t11 third.cpp
    W=5,2,12 ./t11 22 par 8 n11_22        # full run with 8 processes, can be stopped and restarted
    ./t11 22 hide near22.txt 45 1         # hidden-set test
    ./t11 21 hide valid21.txt 45 1
    g++ -O3 -march=native -std=c++17 -DN=10 -DKINC=6 -o t10 third.cpp
    ./t10 19 count                        # 403 sets, about 10 minutes
    ./t10 20 count                        # 0 sets

GCC prints one harmless warning about ignored attributes. With `-DIT` the program solves the sister problem OEIS A399894 (no four on a line, no isosceles trapezium).

`W` sets the weights for choosing the next line. It changes the number of positions, not the answer.
