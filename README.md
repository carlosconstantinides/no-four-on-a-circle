# No four points on a circle: a(11) = 21

How many points of an n × n grid can be chosen so that no four of them lie on a common circle or a common line? This is the no-four-on-a-circle problem of Erdős and Purdy, OEIS [A395821](https://oeis.org/A395821). The sequence was known exactly up to n = 10:

| n | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | **11** |
|---|---|---|---|---|---|---|---|---|---|---|---|
| a(n) | 1 | 3 | 5 | 7 | 9 | 11 | 14 | 15 | 18 | 19 | **21** |

**Result.** a(11) = 21. A set of 21 points was already known. Two exhaustive computer searches that share no code both show that 22 points are impossible.

A set of 21 points, checked exactly (`sets/n11_21points.txt` has 15 different ones):

```
# # . . # . . . . . .
. . . . . # . . . # .
. . . # . . . . # . .
. . . . # . . . . . .
. # . . . . # . . . .
. . . . . . . . . . #
. . . . . # . . . . .
. . . . . . # . . # #
. . . # . . . . . . .
# . # . . . . . . . .
. . # . . . . # . . #
```

| Search for 22 points at n = 11 | Work units | Positions | Core-hours | Sets found |
|---|---|---|---|---|
| Program 1 (`p1/c4.cpp`) | 538 of 538 cases | 67,109,590,143 | 1.9 | 0 |
| Program 2 (`p2/q4.c`) | 400 of 400 shares | 44,500,158,158 | 2.6 | 0 |

Both programs also reproduce the known values for n = 5 to 10, and list the same optimal sets: up to symmetry there are 13, 58, 2, 421, 1 and 403 of them for n = 5, 6, 7, 8, 9 and 10.

This is a computer proof. It has not been checked by anyone outside this project. A search on 25 December 2026 found no earlier exact value for n = 11 (`SOURCES.md`).

## Files

| Path | Content |
|---|---|
| `PROOF.md` | why the searches miss nothing |
| `VERIFICATION.md` | what was checked, and what still has to be trusted |
| `SOURCES.md` | earlier work, and where was searched |
| `p1/c4.cpp` | program 1. `ref/c4_plain.cpp` is a slow, simple version with the same search tree |
| `p2/q4.c` | program 2, no shared code |
| `results/n11_22/` | one line per work unit of both full runs |
| `sets/` | point sets that reach the best known sizes at n = 11 and 12 |
| `tests/`, `tools/` | hidden-set tests, deliberate errors, exact checker |
| `recheck.sh` | repeats all checks except the full runs |

## Repeat it

Needs an Apple silicon Mac with the command line tools. Nothing is installed.

```sh
./recheck.sh 8        # all checks, about 3 minutes on 8 cores

./build.sh            # the full n = 11 run with program 1, about 15 minutes on 8 cores
mkdir -p work/n11_22 && ./bin/c4_n11 22 list 60 > work/n11_22/list.txt
python3 mkqueue.py 11 22 3e9 && ./run_q.sh 11 22 8 && python3 tally.py 11 22

./run_q4.sh 11 22 400 8 && python3 tally2.py 11 22      # program 2, about 20 minutes
```

Both runs can be stopped and started again; finished work units are skipped.

## Credit

The programs, tests and text were written by Claude Opus 5.6 (Anthropic), working in Claude Code. The owner of this repository set the problem, the method to start from and the checks to make. Program 1 follows the structure of the search used earlier in the same project for four points on a plane (A280537).
