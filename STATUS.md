# Status: circle problem, session 2

Updated Saturday 26 December 2026, 3:40 pm Eastern. Work began at 12:54 pm Eastern. This file is only on the `status` branch.

**Done**
- **Step 1** (publish): finished. The update is in the repository, the recheck from a fresh clone passed all 48 tests, tagged v1.0. The repository is still private.
- **Step 2** (A399894), n = 11: the value is 24. Both programs finished the whole search for 25 points and found no set (311 of 311 cases, 400 of 400 shares). 24 random pieces were repeated with the same counts. There are 224 different checked sets with 24 points.
- **Step 2**, n = 12: hidden sets are found and broken programs are noticed. One set with 27 points is found and checked.
- **Step 3** (Lean): the soundness proof is finished. It has no `sorry` and uses only Lean's three standard axioms, and two other proof checkers accept it. Five deliberate errors in the search each break the proof.

**Running now, on the M1 Max, 8 jobs**
- The Lean run for a(11) = 21: 173 of 400 parts done, no failures. About 1 hour left. a(11) = 21 counts as machine-checked only when all 400 are done and the final theorem compiles.

**Next, starting by itself**
- 28 points at n = 12 for A399894, both programs: about 1.5 to 2 hours.
- Then the texts, a full recheck from a fresh clone, and the push to `main`.

**Hours left:** about 3.5 to 4.

**Missing**
- `verified-search-kit/README.md` was not in the zip and is not on either Mac, and neither is the soundness proof from session 4. I wrote the Lean proof from my own plan, with the parts you listed.
