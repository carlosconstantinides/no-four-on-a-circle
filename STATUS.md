# Status: circle problem, session 2

Updated Saturday 26 December 2026, 4:38 pm Eastern. Work began at 12:54 pm Eastern. This file is only on the `status` branch.

**Done**
- **Step 1** (publish): finished. The update is in the repository, the recheck from a fresh clone passed all 48 tests, tagged v1.0. The repository is still private.
- **Step 3** (Lean): finished. a(11) = 21 has a complete machine-checked proof. All 400 parts of the run are done, none failed (12.7 core-hours, 97 minutes), and the final theorem compiles. A second proof checker accepts it as a whole. It is not in the repository yet.
- **Step 2** (A399894), n = 11: the value is 24. Both programs finished the whole search for 25 points and found no set.
- **Step 2**, n = 12: one set with 27 points is found and checked.

**Running now, on the M1 Max, 8 jobs**
- 28 points at n = 12 for A399894, program 1 (started 4:31 pm). Program 2 follows by itself. Together about 1.5 to 2 hours. No set so far.

**Next**
- The texts, a full recheck from a fresh clone (about 15 minutes), and the push to `main`.

**Hours left:** about 2 to 2.5.

**Step 4**, a(13), has not been started. It needs a yes first.

**Missing**
- `verified-search-kit/README.md` was not in the zip and is not on either Mac, and neither is the soundness proof from session 4. I wrote the Lean proof from my own plan, with the parts you listed.
