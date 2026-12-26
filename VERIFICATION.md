# Checks

`recheck.sh` repeats everything in this list except the full runs, the tests of program 3 (they need an x86 processor), the complete lists at n = 10 and some repeats with other random numbers.

## The upper bounds: no 22 points at n = 11, no 24 points at n = 12

1. **Two full runs for each n.** At n = 11, program 1 finished all 538 cases, each exactly once, and program 2 finished all 400 shares; the shares number the same 72,611 subtrees and together cover all of them. At n = 12 it was 707 cases, and 2000 shares that cover all 639,317 subtrees. No run found a set. At n = 11 a third program finished all 6056 of its cases and found no set either. `tools/checklogs.py` checks this from the logs and refuses them if one line is missing; `p3/tally.py` does the same for program 3.
2. **Different methods.** The programs share no code. They differ in the test for circles, the bound, the way of branching and the handling of symmetry (`PROOF.md`).
3. **Same lists of sets.** For each n from 5 to 10, both programs were asked for all sets of a(n) points and all sets of a(n) + 1 points. The lists agree up to symmetry: 13, 58, 2, 421, 1 and 403 sets, and none with one point more. Program 3 finds the same numbers.
4. **Hidden sets.** Sets were hidden among random extra cells, and the programs had to find them.
   - 21 points at n = 11: 15 sets, all found by both programs.
   - 22 points at n = 11: valid sets do not exist, so we used 23 sets that break the rule in at most three quadruples, and switched off exactly those circles or lines. All were found: 33 of 33 runs in each of three repeats for program 1, 23 of 23 sets for program 2. This tests the search at the size that matters.
   - 23 points at n = 12: all 3 sets found by both programs. 24 points at n = 12: 26 sets that break the rule in at most three quadruples, all found by both programs.
   - Program 3 at n = 11: 20 other sets of 22 points that break the rule in at most three quadruples, and 7 valid sets of 21 points. All were found.
5. **Plain version.** `ref/c4_plain.cpp` computes the bound of program 1 with simple loops. It visits the same number of positions in all 221 cases at n = 8 and in 24 random cases at n = 11 (509,815,623 positions). At n = 12 it does so in 12 random cases. Shares of program 2 were also repeated with the same number of steps: 8 at n = 11 and 13 at n = 12. All repeated pieces were drawn from the smaller ones; the largest cases were run once by each program.
6. **Arithmetic.** The 16-bit circle test of program 1 agrees with exact integers for all quadruples at n = 11 and 12.

## The tests can fail

Seven deliberate errors were built into the programs, one at a time. All are noticed:

| Error | How it shows |
|---|---|
| Program 1: pair budget one too small | 6 instead of 421 sets at n = 8 |
| Program 1: some circles not blocked | an invalid set is reported; hidden-set test finds 8 of 33 at n = 11 and 0 of 3 at n = 12 |
| Program 1: one wrong cell removed by the symmetry step | 410 instead of 421 sets |
| Program 1: one branch missing on some lines | 32 instead of 421 sets |
| Program 2: a few circles missing from the table | 32 invalid sets |
| Program 2: pair budget one too small | no sets at n = 8 |
| Program 2: one wrong cell removed by the symmetry step | 391 instead of 421 sets; hidden-set test finds 13 of 15 at n = 11 and 2 of 3 at n = 12 |

Mistakes we made and corrected on the way:

- A first comparison with the plain version left out the position counts and compared only case numbers and sets found. It was repeated with the counts.
- An early version of deliberate error 3 changed nothing and so could not be noticed. It was replaced.
- The first hidden-set test at 22 points failed for two sets. Both had four points in one row or column, which the search rightly excludes. Such sets are now rejected as test material.

## The lower bounds: 21 points at n = 11, 23 points at n = 12

`sets/n11_21points.txt` holds 15 sets and `sets/n12_23points.txt` holds 3, no two of them equal up to symmetry. `tools/checksets.py` tests all 5985 or 8855 quadruples of each with a third method, the cross ratio in exact integers.

## What still has to be trusted

- All three programs have the same author (an AI model), who also wrote the tests. Program 3 was written in a separate chat that had not seen the code of programs 1 and 2, but it uses the bound of `PROOF.md`. An error in that reasoning would affect all three.
- The compiler and the computer: at n = 12 all runs used the same machine, an M1 Max, and Apple's compiler. At n = 11 program 3 adds an Intel Xeon and GCC.
- There is no machine-checked proof.
- Program 2 was changed twice between its runs at n = 11 and n = 12. The limit of its table of shapes went from 30,000 to 60,000, because n = 12 has 34,357 shapes; n = 11 has 21,079. And the size of the subtrees that are shared out became selectable (`-DCUT=3` for n = 12, the old value 2 otherwise). The changed program repeats shares of the n = 11 run with the same number of steps.
- The run times and tree sizes were estimated beforehand by random sampling. The full runs of program 1 were 3% (n = 11) and 6% (n = 12) larger than estimated, more than the error margins we had given. This does not affect the results, because the full runs count every case.
