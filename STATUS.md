# Status: circle problem, session 2

Updated Saturday 26 December 2026, 6:20 pm Eastern. Work began at 12:54 pm Eastern. This file is only on the `status` branch. (This update is about 40 minutes late.)

**Done**
- **Step 1** (publish): finished. The update is in the repository, the recheck from a fresh clone passed all 48 tests, tagged v1.0. The repository is still private.
- **Step 3** (Lean): finished. a(11) = 21 has a complete machine-checked proof. All 400 parts of the run are done, none failed, and the final theorem compiles. A second proof checker accepts it as a whole. It is not in the repository yet.
- **Step 2** (A399894), n = 11: the value is 24. Both programs finished the whole search for 25 points and found no set.
- **Step 2**, n = 12: one set with 27 points is found and checked. Program 1 finished the whole search for 28 points and found no set (414 of 414 cases, 156 billion positions, 13.0 core-hours).

**Running now, on the M1 Max, 8 jobs**
- Step 2, n = 12, program 2: 83 of 1000 parts done, no set so far. About 1 hour 20 minutes left. The value 27 counts as settled only when this run is complete too.

**Next**
- The texts, a full recheck from a fresh clone (about 15 minutes), and the push to `main`.

**Hours left:** about 2.

**Correction:** I had said 1.5 to 2 hours for both n = 12 runs. It will be a little over 3. The number of positions was estimated well (2% off), but each position takes about 2.5 times as long as at n = 11.

**Step 4**, a(13), has not been started. It needs a yes first.

**Missing**
- `verified-search-kit/README.md` was not in the zip and is not on either Mac, and neither is the soundness proof from session 4. I wrote the Lean proof from my own plan, with the parts you listed.
