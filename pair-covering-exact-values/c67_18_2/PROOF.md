# C(67,18,2) = 19: 18 blocks are impossible
Status: candidate new exact value (live coveringrepository.com 5 Dec 2026 shows the gap; no prior proof found, see ../NOVELTY.md). Nothing submitted, posted or sent.
Lemma inputs (same as c36_10_2/PROOF.md): for a block B0 through a low point with A low and h=k-A non-low points (total extra degree e>=h), and the other b-1 blocks with a_j low / c_j non-low points of B0: sum a_j=(r0-1)A, sum c_j=(r0-1)h+e, a_j<=A, c_j<=h, sum a_j(a_j+c_j-1) <= s0*A (repeats at low points), sum n_j(n_j-1) <= k*s0+(k-1)e (all repeats in B0). check_lower_bound.py enumerates every histogram by DP.
Cross-checks: tool/local_ip.py (CP-SAT) and tool/indep_check.py (HiGHS) also rule out b.
Upper bound 19: live repository entry (LJCR, 08/01/2009); design not re-verified here unless witness file present.

1. d >= 4 (66 others, 17 per block); low: d=4, s0=2. 18*18 = 324 = 67*4 + 56, so E = 56 and at least 11 points are low.
2. Lemma (finite check): a block through a low point has at most 4 low points; if exactly 4, its non-low points carry extra degree e >= 20.
3. A low point x has 4 blocks with at most 3 other low points each, so L - 1 <= 12 (and at most 2 repeats). To fit >= 10 others, at least two blocks have A = 4.
   The cheapest pattern is (4,4,3,3), with extra degree >= 20+20+15+15 = 70 (a block with A <= 3 has h >= 15 non-low points).
   Available: E = 56 plus at most 2 repeated points with extra degree <= 56 - (H - 1) = L - 10 <= 3 each, so <= 62 < 70. Contradiction.
