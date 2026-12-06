# C(80,22,2) = 18: 17 blocks are impossible
Status: exact value proved here (live coveringrepository.com 5 Dec 2026 shows the gap). To our knowledge the lower bound 18 is new: Hall–Horsley–Stinson 2024 misses it by about 6e-5 in F(17)-k/v and gives 17, the previous repository value (see ../NOVELTY.md). Nothing submitted, posted or sent.
Lemma inputs (same as c36_10_2/PROOF.md): for a block B0 through a low point with A low and h=k-A non-low points (total extra degree e>=h), and the other b-1 blocks with a_j low / c_j non-low points of B0: sum a_j=(r0-1)A, sum c_j=(r0-1)h+e, a_j<=A, c_j<=h, sum a_j(a_j+c_j-1) <= s0*A (repeats at low points), sum n_j(n_j-1) <= k*s0+(k-1)e (all repeats in B0). check_lower_bound.py enumerates every histogram by DP.
Cross-checks: tool/local_ip.py (CP-SAT) and tool/indep_check.py (HiGHS) also rule out b.
Upper bound 18: live repository (LJCR, 08/01/2009); design not re-verified here unless witness file present.

1. d >= 4 (79 others, 21 per block); low: d=4, s0=5. 17*22 = 374 = 80*4 + 54, so E = 54 and at least 26 points are low.
2. Lemma (finite check): a block through a low point has at most 7 low points.
3. A low point's 4 blocks hold at most 4*6 = 24 other low points, but >= 25 must appear. Contradiction.
