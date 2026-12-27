# Checks

`recheck.sh` repeats everything on this page except the full runs, the tests of program 3 (they need an x86 processor), the complete lists at n = 10 and some repeats with other random numbers.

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
- Only a(11) = 21 has a machine-checked proof (next section). a(12) = 23 rests on programs 1 and 2 and on `PROOF.md`.
- Program 2 was changed twice between its runs at n = 11 and n = 12. The limit of its table of shapes went from 30,000 to 60,000, because n = 12 has 34,357 shapes; n = 11 has 21,079. And the size of the subtrees that are shared out became selectable (`-DCUT=3` for n = 12, the old value 2 otherwise). The changed program repeats shares of the n = 11 run with the same number of steps.
- The run times and tree sizes were estimated beforehand by random sampling. The full runs of program 1 were 3% (n = 11) and 6% (n = 12) larger than estimated, more than the error margins we had given. This does not affect the results, because the full runs count every case.

## The second problem: no isosceles trapezium (A399894), 24 at n = 11 and 27 at n = 12

The searches are programs 1 and 2 with another rule for "four bad points" (`PROOF.md`, section 7; option `-DIT` in the same source files). `tests/it.sh` repeats all checks below except the full runs, the lists at n = 10 and some repeats with other random numbers.

1. **Two full runs for each n.** 25 points at n = 11: 311 cases, and 400 shares that cover all 73,788 subtrees. 28 points at n = 12: 414 cases, and 1000 shares that cover all 869,936 subtrees. No run found a set. `tools/checklogs.py` refuses the logs if one line is missing.
2. **The rule.** Both programs were compared with the definition for every quadruple of cells, for n = 5 to 12. There is no difference; at n = 11 there are 43,190 bad quadruples and at n = 12 there are 69,762.
3. **Same lists of sets.** Both programs give 10, 13, 15, 17, 20 and 22 for n = 5 to 10 and list the same optimal sets: 15, 1, 5, 337, 3 and 173 up to symmetry. The first five numbers were also known to us beforehand from a separate program written in another chat.
4. **Hidden sets.** Sets were hidden among random extra cells, as for the first problem, and all were found.
   - 24 points at n = 11: 8 valid sets; 12 of 12 runs of program 1, 8 of 8 sets with program 2.
   - 25 points at n = 11: 21 sets that break the rule in 2 to 8 quadruples, with exactly those quadruples allowed; 34 of 34 runs of program 1, 21 of 21 sets with program 2.
   - 28 points at n = 12: 8 such sets, with 5 to 8 broken quadruples; 16 of 16 runs of program 1, 8 of 8 sets with program 2.
   - The test can fail: program 1 with error 2 below finds 3 of 34, and program 2 with error 2 finds 0 of 8.
5. **Plain version.** Program 1 visits the same number of positions as the plain version in all cases at n = 8, in 16 random cases at n = 11 and in 22 at n = 12. Shares of program 2 were repeated with the same number of steps: 8 at n = 11 and 12 at n = 12. All repeated pieces were drawn from the smaller ones.
6. **Lower bounds.** `sets/it_n11_24points.txt` holds 224 sets, no two of them equal up to symmetry, and `sets/it_n12_27points.txt` holds one, found by a local search (`tests/lns_it.cpp`). `tools/checksets.py` tests every quadruple directly from the definition.

The tests can fail. Each of these deliberate errors is noticed at n = 8, where 337 sets are correct:

| Error | How it shows |
|---|---|
| Program 1: pair budget one too small | no sets |
| Program 1: some cells not blocked | an invalid set is reported |
| Program 1: one wrong cell removed by the symmetry step | 335 sets |
| Program 1: one branch missing on some lines | 11 sets |
| Program 2: some entries missing from the table | 142 invalid sets |
| Program 2: pair budget one too small | no sets |
| Program 2: one wrong cell removed by the symmetry step | 329 sets |

Program 2 with its third error still finds all 8 hidden sets of 24 points at n = 11, so that test alone would miss it. The list at n = 8 notices it. For the hidden-set test the second error is used.

What has to be trusted is the same as for the first problem, with less support: there is no third program, no machine-checked proof, and all runs used one computer. The number of positions was estimated beforehand to within 2% at n = 12, but the run took more than twice the time we had expected, because each position costs more than at n = 11.

## The machine-checked proof of a(11) = 21

`lean/` contains a proof in Lean 4 of the statement `IsMax 11 21`: 21 points are possible and 22 are not. The definition of "on a common circle or line" in it is the equation A(x² + y²) + Bx + Cy + D = 0.

- **The argument** (geometry, Lemma 1, the bound, the search, symmetry) is proved without gaps: no `sorry`, only Lean's three standard axioms. Two other proof checkers, nanoda and con-ron, accept it.
- **The search** is a fourth program, written in Lean. It ran as 400 separate theorems in 12.7 core-hours, and all 400 returned `true`. nanoda also accepts the complete theorem.
- **It can fail.** Five deliberate errors in the search (bound one too small, a table check too weak, an open branch closed, chosen points lost, a share left out) each make the proof fail. With target 21 instead of 22, the 15 shares that contain one of the 15 known sets of 21 points are all refused. A final theorem put together from shares with `sorry` is refused by the dependency check.
- **What has to be trusted for this result:** the definitions in `lean/Circ/Defs.lean`, the Lean kernel, and for the run the Lean compiler, Apple's C compiler and the computer. Programs 1 to 3 and `PROOF.md` are not needed for it.
