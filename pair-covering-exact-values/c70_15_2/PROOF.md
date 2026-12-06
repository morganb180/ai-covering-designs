# C(70,15,2) = 28: 27 blocks are impossible
Status: exact value proved here (live coveringrepository.com 5 Dec 2026 shows the gap). To our knowledge the lower bound is new: the best published bound we evaluated, including Hall–Horsley–Stinson 2024, is the previous repository value (see ../NOVELTY.md). Nothing submitted, posted or sent.
Lemma inputs (same as c36_10_2/PROOF.md): for a block B0 through a low point with A low and h=k-A non-low points (total extra degree e>=h), and the other b-1 blocks with a_j low / c_j non-low points of B0: sum a_j=(r0-1)A, sum c_j=(r0-1)h+e, a_j<=A, c_j<=h, sum a_j(a_j+c_j-1) <= s0*A (repeats at low points), sum n_j(n_j-1) <= k*s0+(k-1)e (all repeats in B0). check_lower_bound.py enumerates every histogram by DP.
Cross-checks: tool/local_ip.py (CP-SAT) and tool/indep_check.py (HiGHS) also rule out b.
Upper bound 28: Franco Atzeni, local search (live repository 05/02/2026; LJCR 1.2.1 lists 28). VERIFIED here (5 Dec 2026): `witness28_ljcr121.txt` (LJCR 1.2.1 covers.json) has 28 blocks of 15 covering all 2,415 pairs (`python3 ../tool/verify_cover.py witness28_ljcr121.txt 70 15 28`).

1. d >= 5 (69 others, 14 per block); low: d=5, s0=1. 27*15 = 405 = 70*5 + 55, so E = 55 and at least 15 points are low.
2. Lemma (finite check): a block through a low point has at most 4 low points, and if it has exactly 4, its non-low points carry extra degree e >= 18.
3. A low point x has 5 blocks with 70 slots for 69 points (one repeat), and at most 3 other low points per block. So L - 1 <= 15, i.e. L is 15 or 16.
   Fitting >= 14 other low points needs at least four blocks with A = 4, so extra degree >= 4*18 + 11 = 83 (the fifth block has >= 11 non-low points, each with extra degree >= 1).
   The available total is E = 55 plus at most one repeated point's extra degree, which is <= 55 - (H - 1) = L - 14 <= 2. That gives <= 57 < 83. Contradiction.
