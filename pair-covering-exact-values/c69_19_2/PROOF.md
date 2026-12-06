# C(69,19,2) = 18: 17 blocks are impossible
Status: exact value proved here (live coveringrepository.com 5 Dec 2026 shows the gap). To our knowledge the lower bound is new: the best published bound we evaluated, including Hall–Horsley–Stinson 2024, is the previous repository value (see ../NOVELTY.md). Nothing submitted, posted or sent.
Lemma inputs (same as c36_10_2/PROOF.md): for a block B0 through a low point with A low and h=k-A non-low points (total extra degree e>=h), and the other b-1 blocks with a_j low / c_j non-low points of B0: sum a_j=(r0-1)A, sum c_j=(r0-1)h+e, a_j<=A, c_j<=h, sum a_j(a_j+c_j-1) <= s0*A (repeats at low points), sum n_j(n_j-1) <= k*s0+(k-1)e (all repeats in B0). check_lower_bound.py enumerates every histogram by DP.
Cross-checks: tool/local_ip.py (CP-SAT) and tool/indep_check.py (HiGHS) also rule out b.
Upper bound 18: Flavio Perona (live entry 28/09/2011). witness18_perona.txt (archived LJCR page) covers all 2,346 pairs.

1. d >= 4 (68 others, 18 per block); low: d=4, s0=4. 17*19 = 323 = 69*4 + 47, so E = 47 and at least 22 points are low.
2. Lemma (finite check): a block through a low point has at most 6 low points.
3. A low point's 4 blocks hold at most 4*5 = 20 other low points, but >= 21 must appear. Contradiction.
