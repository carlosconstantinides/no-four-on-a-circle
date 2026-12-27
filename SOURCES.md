# Sources and earlier work

- **OEIS A395821**, Azmi C. Özgen, September 2026: a(1) to a(10), found by exhaustive SAT search, and a(11) ≥ 21. <https://oeis.org/A395821>
- **A. Ghosal, R. Goenka, A. Grebennikov, P. Keevash, M. Kwan, H. T. Pham**, *No-(k+1)-in-line problem for k ≥ 3*, arXiv:2607.05255, Appendix B: lower bounds for n ≤ 30 found with AlphaEvolve, among them 21 for n = 11 and 23 for n = 12. <https://arxiv.org/abs/2607.05255>
- **T. Thiele**, *The no-four-on-circle problem*, J. Combin. Theory Ser. A 71 (1995), 332–334: a(n) ≤ ⌊(5n − 3)/2⌋. Our bound inside the search uses the same argument about pairs in rows. We cite it from the OEIS entry and have not read the paper itself.
- **NicklasNielsen1/no-four-on-circle**, GitHub, December 2026: better lower bounds for nine sizes from n = 15 to 30. Says that the exact value is unknown for every n ≥ 11. <https://github.com/NicklasNielsen1/no-four-on-circle>
- **bezthom/grid-lines-circles**, GitHub, December 2026: a different problem (no three on a line, no four on a circle), solved up to n = 11.

## The second problem, A399894

- **OEIS A399894**, Azmi C. Özgen, September 2026: exact values for n ≤ 10, found by exhaustive SAT search, and at least 24 for n = 11. <https://oeis.org/A399894>
- **Ghosal et al.**, arXiv:2607.05255, Appendix B, define the problem and give lower bounds for n ≤ 30, among them 24 for n = 11 and 27 for n = 12. The values found here show that both are best possible.
- We looked for newer values in the same places as below on 26 December 2026 and found none. The same two gaps apply.

## Where we looked for earlier values of a(11) and a(12), 25 and 26 December 2026

- The OEIS entry and its edit history. It ends at n = 10.
- arXiv, by search for the problem's names.
- GitHub, by search for the sequence number and the problem's names, and the repository Frostbyrne/oeis-extend, which does not contain this sequence.
- General web search.

None of them gives an exact value for n = 11 or 12. Two gaps: work that is not public cannot be found this way, and one GitHub repository of the author of the OEIS entry (open-math-agents) was blocked by GitHub, so we could not read it.
