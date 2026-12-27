# Machine-checked proof of a(11) = 21

Lean 4.37.1, core library only (no Mathlib). The final theorem is

```lean
theorem Circ.a11 : Circ.IsMax 11 21
```

It says: there is a set of 21 points in the 11 × 11 grid with no four on a common circle or line, and no such set has more points.

## What to read

`Circ/Defs.lean` (about 50 lines) holds every definition used in the statement. "On a common circle or line" is defined by the equation A(x² + y²) + Bx + Cy + D = 0 with (A, B, C) ≠ (0, 0, 0). Everything else is proof, and Lean checks it.

| File | Content |
|---|---|
| `Circ/Defs.lean` | definitions |
| `Circ/Search.lean` | the search program, the tables it uses, and checks of these tables |
| `Circ/Geom.lean` | `concyclic_iff`: four points satisfy such an equation exactly when the determinant used by the search is zero. Lemma 1 of `PROOF.md` |
| `Circ/Sums.lean`, `Circ/Bound.lean` | the simple bound of program 2 (`PROOF.md`, section 3) |
| `Circ/Words.lean` | the bound as it is computed in 64-bit words |
| `Circ/Sound.lean` | `srch_sound`: if the search returns `true`, no valid set with that many points fits the state |
| `Circ/Final.lean` | symmetry, the way back to the definition, the 21-point set, and `max_of_shares` |
| `results/` | log of the full run, and the list of what the final theorem depends on |
| `*.sh`, `assemble.py`, `tests/` | scripts for the run and the checks |

## How it works

1. **The proof about the search.** `max_of_shares` says: if the three table checks and all 400 shares of the search return `true`, then a(11) = 21. This part is checked by the Lean kernel alone. It uses only the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and two other proof checkers that come with Lean, nanoda and con-ron, accept it as well.
2. **The run.** The 400 shares and the three checks are evaluated with `native_decide`: Lean translates the search to C, the C compiler translates it to machine code, and Lean accepts the theorem if the result is `true`. Each evaluation appears as one extra axiom in `results/axioms.txt`, 403 in all.

The search is a new program. It chooses or excludes one cell at a time on one row or column, and its bound is the simple one of program 2. The first point is moved by symmetry to one of 10 cells off the mirror lines of the square; an eleventh case covers sets that lie on the mirror lines only.

## The run

26 December 2026 on an M1 Max with 8 jobs: all 400 shares `true`, none failed, 12.7 core-hours, 97 minutes (`results/shares.txt`). The final theorem compiled afterwards. nanoda also accepts the complete theorem, with exactly these 403 facts as extra axioms, and `tests/facts.py` checks that each of them literally says that a share or a table check is `true`. con-ron does not support evaluated facts, so it covers only part 1.

## What still has to be trusted

- the definitions in `Circ/Defs.lean`,
- the Lean kernel,
- for the run also the Lean compiler, Apple's C compiler and the computer.

The programs in `p1/`, `p2/` and `p3/` and the argument in `PROOF.md` do **not** have to be trusted for this result.

Two limits of the statement: a finite set is modelled as a list without repetitions, and the numbers A, B, C, D are integers. For points with integer coordinates this is the same as real numbers, because a linear system with integer coefficients that has a real solution with (A, B, C) ≠ 0 also has an integer one. That standard fact is not formalised.

## Repeat it

```sh
./get_toolchain.sh   # official Lean release into ./toolchain, SHA-256 checked, 1 GB download
./check.sh           # everything except the long run, about 3 minutes
./run.sh 8           # the long run and the final theorem, about 100 minutes; can be stopped and resumed
./tests/full.sh      # after the run: nanoda checks the complete theorem
```

`check.sh` also builds five deliberate errors into the search, one at a time, and the proof must fail for each. And it asks for 21 instead of 22 points in a share that contains a known set: Lean must refuse that theorem. For the other 14 known sets (`tests/sets21.txt`) this was done once, with the same outcome.
