# Checks

`recheck.sh` repeats everything in this list except the two full runs and the complete lists at n = 10.

## The upper bound: no 22 points at n = 11

1. **Two full runs.** Program 1 finished all 538 cases, each exactly once. Program 2 finished all 400 shares; the shares number the same 72,611 subtrees and together cover all of them. Neither found a set. `tools/checklogs.py` checks this from the logs and refuses them if one line is missing.
2. **Different methods.** The programs share no code. They differ in the test for circles, the bound, the way of branching and the handling of symmetry (`PROOF.md`).
3. **Same lists of sets.** For each n from 5 to 10, both programs were asked for all sets of a(n) points and all sets of a(n) + 1 points. The lists agree up to symmetry: 13, 58, 2, 421, 1 and 403 sets, and none with one point more.
4. **Hidden sets.** Sets were hidden among random extra cells, and the programs had to find them.
   - 21 points at n = 11: 15 sets, all found by both programs.
   - 22 points at n = 11: valid sets do not exist, so we used 23 sets that break the rule in at most three quadruples, and switched off exactly those circles or lines. All were found: 33 of 33 runs in each of three repeats for program 1, 23 of 23 sets for program 2. This tests the search at the size that matters.
5. **Plain version.** `ref/c4_plain.cpp` computes the bound of program 1 with simple loops. It visits the same number of positions in all 221 cases at n = 8 and in 24 random cases at n = 11 (509,815,623 positions).
6. **Arithmetic.** The 16-bit circle test of program 1 agrees with exact integers for all quadruples at n = 11 and 12.

## The tests can fail

Seven deliberate errors were built into the programs, one at a time. All are noticed:

| Error | How it shows |
|---|---|
| Program 1: pair budget one too small | 6 instead of 421 sets at n = 8 |
| Program 1: some circles not blocked | an invalid set is reported; hidden-set test finds 8 of 33 |
| Program 1: one wrong cell removed by the symmetry step | 410 instead of 421 sets |
| Program 1: one branch missing on some lines | 32 instead of 421 sets |
| Program 2: a few circles missing from the table | 32 invalid sets |
| Program 2: pair budget one too small | no sets at n = 8 |
| Program 2: one wrong cell removed by the symmetry step | 391 instead of 421 sets; hidden-set test finds 13 of 15 |

Mistakes we made and corrected on the way:

- A first comparison with the plain version left out the position counts and compared only case numbers and sets found. It was repeated with the counts.
- An early version of deliberate error 3 changed nothing and so could not be noticed. It was replaced.
- The first hidden-set test at 22 points failed for two sets. Both had four points in one row or column, which the search rightly excludes. Such sets are now rejected as test material.

## The lower bound: 21 points at n = 11

`sets/n11_21points.txt` holds 15 sets that differ by more than a symmetry. `tools/checksets.py` tests all 5985 quadruples of each with a third method, the cross ratio in exact integers.

## What still has to be trusted

- Both programs have the same author (an AI model), who also wrote the tests. An error in the shared reasoning of `PROOF.md` would affect both.
- The compiler and the computer: both runs used the same machine, an M1 Max, and Apple's compiler.
- There is no machine-checked proof.
- Program 2 was run with a table limit of 30,000 shapes. The limit was later raised to 60,000 for n = 12, where it was too small. n = 11 has 21,079 shapes, so its run is not affected.
