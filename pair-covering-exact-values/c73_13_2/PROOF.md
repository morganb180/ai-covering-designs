# C(73,13,2) = 39: 38 blocks are impossible
Status: exact value proved here (live coveringrepository.com 5 Dec 2026 shows the gap). To our knowledge the lower bound 39 is new: Todorov 1989 and Hall–Horsley–Stinson 2024 give 38, the previous repository value (see ../NOVELTY.md). Nothing submitted, posted or sent.
Lemma inputs (same as c36_10_2/PROOF.md): for a block B0 through a low point with A low and h=k-A non-low points (total extra degree e>=h), and the other b-1 blocks with a_j low / c_j non-low points of B0: sum a_j=(r0-1)A, sum c_j=(r0-1)h+e, a_j<=A, c_j<=h, sum a_j(a_j+c_j-1) <= s0*A (repeats at low points), sum n_j(n_j-1) <= k*s0+(k-1)e (all repeats in B0). check_lower_bound.py enumerates every histogram by DP.
Cross-checks: tool/local_ip.py (CP-SAT) and tool/indep_check.py (HiGHS) also rule out b.
Upper bound 39: Terenzio Lazzarotto (LJCR, 28/09/2014). VERIFIED here (5 Dec 2026): `witness39_ljcr121.txt` (LJCR 1.2.1 covers.json) has 39 blocks of 13 covering all 2,628 pairs (`python3 ../tool/verify_cover.py witness39_ljcr121.txt 73 13 39`).
Not covered by Xiong's q-cut bound (which gives 38) or by Ball.

1. d >= 6 (72 others, 12 per block); low: d=6, s0=0, so every low point meets every other point exactly once. 38*13 = 494 = 73*6 + 56, so E = 56 and at least 17 points are low.
2. Lemma (finite check): a block through a low point has at most 5 low points; with A=5 its 8 non-low points carry e >= 20, with A=4 e >= 11, and otherwise e >= h = 13 - A.
3. A low point x: its 6 blocks partition the other 72 points exactly (s0 = 0). So the other L - 1 >= 16 low points split as sum (A_i - 1) = L - 1,
   and the extra degrees add up to exactly E = 56. Over all 6-block patterns with sum (A_i - 1) >= 16 the minimum extra degree is 64 (pattern A = 3,3,4,4,4,4), and 64 > 56. Contradiction.
