# Status: circle problem, session 2

Updated Saturday 26 December 2026, 2:40 pm Eastern. Work began at 12:54 pm Eastern. This file is only on the `status` branch.

**Done**
- **Step 1** (publish): finished. The update is in the repository, the recheck from a fresh clone passed all 48 tests, tagged v1.0. The repository is still private.
- **Step 2** (A399894), checks before the long runs: both programs give 10, 13, 15, 17, 20, 22 for n = 5 to 10. They list the same best sets: 15, 1, 5, 337, 3 and, for n = 10, 173. Hidden sets are found and deliberate errors are noticed.
- **Step 2**, 25 points at n = 11: program 1 has finished all 311 cases (60 billion positions) and found no set.
- **Step 3** (Lean): the soundness proof is finished. It has no `sorry` and uses only Lean's three standard axioms, and two other proof checkers accept it. The long run has not started yet.

**Running now, on the M1 Max**
- 25 points at n = 11 with program 2: about 60% done, about 10 minutes left.

**Next, starting by itself**
- The Lean run for a(11) = 21: 400 parts, measured at about 11 core-hours, so about 1.5 hours with 8 jobs.
- After that, 28 points at n = 12 for A399894: about 1.5 to 2 hours for both programs.

**Hours left:** about 4.

**Missing**
- `verified-search-kit/README.md` was not in the zip and is not on either Mac, and neither is the soundness proof from session 4. I wrote the Lean proof from my own plan, with the parts you listed.
