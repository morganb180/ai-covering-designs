# C(66,18,2) = 18: 17 blocks are impossible
Status: exact value C(66,18,2)=18 proved here (live coveringrepository.com 5 Dec 2026 shows the gap). The lower bound 18 already follows from Hall–Horsley–Stinson 2024, Theorem 1.5 and Lemma 3.4 (3/11 < F(17); see ../NOVELTY.md). The exact value was not found previously recorded, and the proof in this folder is independent of that paper. Nothing submitted, posted or sent.
Lemma inputs (same as c36_10_2/PROOF.md): for a block B0 through a low point with A low and h=k-A non-low points (total extra degree e>=h), and the other b-1 blocks with a_j low / c_j non-low points of B0: sum a_j=(r0-1)A, sum c_j=(r0-1)h+e, a_j<=A, c_j<=h, sum a_j(a_j+c_j-1) <= s0*A (repeats at low points), sum n_j(n_j-1) <= k*s0+(k-1)e (all repeats in B0). check_lower_bound.py enumerates every histogram by DP.
Cross-checks: tool/local_ip.py (CP-SAT) and tool/indep_check.py (HiGHS) also rule out b.
Upper bound 18: live repository entry (LJCR, 08/01/2009); design not re-verified here unless witness file present.

1. d >= 4 (65 others, 17 per block); low: d=4, s0=3. 17*18 = 306 = 66*4 + 42, so E = 42 and at least 24 points are low.
2. Lemma (finite check): a block through a low point has at most 5 low points.
3. A low point x has 4 blocks, so at most 4*4 = 16 slots for other low points. But all >= 23 other low points must appear. Contradiction.
