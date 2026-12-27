# Status: circle problem, session 2

Updated Saturday 26 December 2026, 9:15 pm Eastern. Work began at 12:54 pm Eastern. This file is only on the `status` branch. (The updates due around 7:20 and 8:20 pm are missing: this session was held up between steps. The runs were not affected.)

**Done**
- **Step 1** (publish): finished. The update is in the repository, the recheck from a fresh clone passed all 48 tests, tagged v1.0. The repository is still private.
- **Step 2** (A399894): all runs finished.
  - n = 11: the value is 24. Both programs searched every case for 25 points and found no set.
  - n = 12: the value is 27. Both programs searched every case for 28 points and found no set (program 1: 414 of 414 cases, 156 billion positions, 13.0 core-hours; program 2: 1000 of 1000 shares, 161 billion positions, 10.9 core-hours; it ended at 7:31 pm). One set with 27 points is stored and checked.
- **Step 3** (Lean): finished. a(11) = 21 has a complete machine-checked proof.

**Running now, on the M1 Max**
- The new checks for step 2, for the first time as a whole. Then the Lean checks.

**Next**
- The texts, a full recheck from a fresh clone, and the push to `main`. Steps 2 and 3 are not in the repository yet.

**Hours left:** about 1.

**Step 4**, a(13), has not been started. It needs a yes first.

**Missing**
- `verified-search-kit/README.md` was not in the zip and is not on either Mac, and neither is the soundness proof from session 4. I wrote the Lean proof from my own plan, with the parts you listed.
