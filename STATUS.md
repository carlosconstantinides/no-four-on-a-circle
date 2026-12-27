# Status: circle problem, session 2

Updated Sunday 27 December 2026, 12:21 am Eastern. Work began on Saturday 26 December at 12:54 pm Eastern. This file is only on the `status` branch.

**Steps 1 to 3 are finished and pushed to `main`. Nothing is running on the M1 Max.**

- **Step 1** (publish): done, tagged v1.0.
- **Step 2** (A399894): the values are 24 for n = 11 and 27 for n = 12. For each, both programs searched every case for one more point and found no set.
- **Step 3** (Lean): a(11) = 21 has a complete machine-checked proof, in `lean/`.
- **Full recheck** from a fresh clone, with a freshly downloaded Lean: 102 passed, 0 failed, 20 minutes.
- The repository has been public since Sunday 27 December 2026 (Eastern time).

**Hours left:** 0.

**Step 4**, a(13), has not been started. It needs a yes first.

**Missing**
- `verified-search-kit/README.md` was not in the zip and is not on either Mac, and neither is the soundness proof from session 4. The Lean proof follows my own plan, with the parts you listed.
