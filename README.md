# No four points on a circle: a(11) = 21 and a(12) = 23

How many points of an n × n grid can be chosen so that no four of them lie on a common circle or a common line? This is the no-four-on-a-circle problem of Erdős and Purdy, OEIS [A395821](https://oeis.org/A395821). The sequence was known exactly up to n = 10:

| n | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | **11** | **12** |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| a(n) | 1 | 3 | 5 | 7 | 9 | 11 | 14 | 15 | 18 | 19 | **21** | **23** |

**Result.** a(11) = 21 and a(12) = 23. Sets of these sizes were already known. For each n, two exhaustive computer searches that share no code both show that one more point is impossible. For n = 11 a third program, run on a different type of computer, confirms it.

A set of 21 points for n = 11 and one of 23 points for n = 12, both checked exactly (`sets/` has 15 and 3 different ones):

```
# # . . # . . . . . .          . # . . # . . . . . # .
. . . . . # . . . # .          . . . . . . . . . . # #
. . . # . . . . # . .          # . . # # . . . . . . .
. . . . # . . . . . .          . . . . . . . . . # . #
. # . . . . # . . . .          . . . # . . . . . # . .
. . . . . . . . . . #          . # . . . . . . . . . .
. . . . . # . . . . .          . . # . . . . . . . . .
. . . . . . # . . # #          # . # . . . . . . . . .
. . . # . . . . . . .          . . . . . # . . # . . .
# . # . . . . . . . .          # . . . . . . . . . . .
. . # . . . . # . . #          . . . . . . . # # . . .
                               . . . . . # . . . . . #
```

| Search | Program | Work units | Positions | Core-hours | Sets found |
|---|---|---|---|---|---|
| 22 points, n = 11 | 1 (`p1/c4.cpp`) | 538 of 538 cases | 67,109,590,143 | 1.9 | 0 |
| 22 points, n = 11 | 2 (`p2/q4.c`) | 400 of 400 shares | 44,500,158,158 | 2.6 | 0 |
| 22 points, n = 11 | 3 (`p3/third.cpp`, on an Intel Xeon) | 6056 of 6056 cases | 43,998,202,398 | 1.3 | 0 |
| 24 points, n = 12 | 1 | 707 of 707 cases | 2,084,468,540,301 | 72.5 | 0 |
| 24 points, n = 12 | 2 | 2000 of 2000 shares | 1,334,276,192,866 | 89.2 | 0 |

Programs 1 and 2 also reproduce the known values for n = 5 to 10, and list the same optimal sets: up to symmetry there are 13, 58, 2, 421, 1 and 403 of them for n = 5, 6, 7, 8, 9 and 10. Program 3 finds the same six numbers.

These are computer proofs. They have not been checked by anyone outside this project. Searches on 25 and 26 December 2026 found no earlier exact value for n = 11 or 12 (`SOURCES.md`).

## Files

| Path | Content |
|---|---|
| `PROOF.md` | why the searches miss nothing |
| `VERIFICATION.md` | what was checked, and what still has to be trusted |
| `SOURCES.md` | earlier work, and where was searched |
| `p1/c4.cpp` | program 1. `ref/c4_plain.cpp` is a slow, simple version with the same search tree |
| `p2/q4.c` | program 2, no shared code |
| `p3/` | program 3 for x86 processors, with its n = 11 log |
| `results/n11_22/`, `results/n12_24/` | one line per work unit of the four full runs of programs 1 and 2 |
| `sets/` | point sets that reach the best known sizes at n = 11 and 12 |
| `tests/`, `tools/` | hidden-set tests, deliberate errors, exact checker |
| `recheck.sh` | repeats all checks except the full runs |
| `SHA256SUMS` | checksums of all other files: `shasum -a 256 -c SHA256SUMS` |

## Repeat it

Needs an Apple silicon Mac with the command line tools. Nothing is installed. Program 3 needs an x86 processor with AVX-512 instead, see `p3/README.md`.

```sh
./recheck.sh 8        # all checks, about 5 minutes on 8 cores

./build.sh            # the full n = 11 run with program 1, about 15 minutes on 8 cores
mkdir -p work/n11_22 && ./bin/c4_n11 22 list 60 > work/n11_22/list.txt
python3 mkqueue.py 11 22 3e9 && ./run_q.sh 11 22 8 && python3 tally.py 11 22

./run_q4.sh 11 22 400 8 && python3 tally2.py 11 22      # program 2, about 20 minutes

mkdir -p work/n12_24 && ./bin/c4_n12 24 list 60 > work/n12_24/list.txt      # n = 12, about 9 hours
python3 mkqueue.py 12 24 3e9 && ./run_q.sh 12 24 8 && python3 tally.py 12 24

Q4=q4c3 ./run_q4.sh 12 24 2000 8 && python3 tally2.py 12 24     # program 2, about 11 hours
```

All runs can be stopped and started again; finished work units are skipped. `list 60` estimates the case sizes for 60 seconds, so the work may be cut into slightly different units each time. The number of positions per case does not depend on that.

## Credit

The programs, tests and text were written by Claude Opus 5.6 (Anthropic), an AI model, working in Claude Code. The same model also suggested the problem, a first version of the search and the checks to make, and wrote program 3, in a separate chat. The owner of this repository set up and directed the sessions and provided the computer for the main runs. Program 1 follows the structure of the search used earlier in the same project for four points on a plane (A280537).
