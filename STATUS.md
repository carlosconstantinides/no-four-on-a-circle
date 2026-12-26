# Status: circle problem, session 2

Updated Saturday 26 December 2026, 1:20 pm Eastern. Work began at 12:54 pm Eastern.

**Done**
- Step 1 (publish) is finished: the update is in the repository, the recheck from a fresh clone passed all 48 tests, and the version is tagged v1.0. The repository is still private.
- Step 2: no newer values for A399894 on OEIS, arXiv or GitHub. Both programs have the new rule and give 10, 13, 15, 17, 20 for n = 5 to 9, with 15, 1, 5, 337 and 3 best sets.

**Running now**
- Step 2: both programs list all best sets for n = 10 (a few minutes left).

**Next**
- Step 2: hidden-set tests and deliberate errors at n = 11 and 12. Then 25 points at n = 11 (about 2 core-hours per program) and 28 points at n = 12 (about 5 core-hours per program). With 8 jobs that is about 2 to 3 hours in all.
- Step 3: the Lean proof of a(11) = 21. The search is written and runs fast enough: about 2 hours on 8 cores, measured on samples. The soundness proof is not written yet, so nothing long will run before it is.

**Missing**
- `verified-search-kit/README.md` was not in the zip and is not on either Mac. I am working from my own proof plan, which covers the parts you listed.
