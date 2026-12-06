# C(62,17,2) = 18: 17 blocks are impossible
Status: exact value C(62,17,2)=18 proved here (live coveringrepository.com 5 Dec 2026 shows the gap). The lower bound 18 already follows from Hall–Horsley–Stinson 2024, Theorem 1.5 and Lemma 3.4 (17/62 < F(17); see ../NOVELTY.md). The exact value was not found previously recorded, and the proof in this folder is independent of that paper. Nothing submitted, posted or sent.
Lemma inputs (same as c36_10_2/PROOF.md): for a block B0 through a low point with A low and h=k-A non-low points (total extra degree e>=h), and the other b-1 blocks with a_j low / c_j non-low points of B0: sum a_j=(r0-1)A, sum c_j=(r0-1)h+e, a_j<=A, c_j<=h, sum a_j(a_j+c_j-1) <= s0*A (repeats at low points), sum n_j(n_j-1) <= k*s0+(k-1)e (all repeats in B0). check_lower_bound.py enumerates every histogram by DP.
Cross-checks: tool/local_ip.py (CP-SAT) and tool/indep_check.py (HiGHS) also rule out b.
Upper bound 18: Peter S., live repository 30/09/2026 (subscriber-only there, not in Zenodo 1.2.1). VERIFIED here (5 Dec 2026) with our own design: `witness18_sa_seed2.txt`, found by `tool/sa/cover_sa 62 17 18 2 6000000000 0.8` (success at iteration 2579703198), covers all 1,891 pairs with 18 blocks of 17 (`python3 ../tool/verify_cover.py witness18_sa_seed2.txt 62 17 18`). A rerun reproduced the identical file (`witness18_sa_seed2_rerun.log`).

1. d >= 4 (61 others, 16 per block); low: d=4, s0=3. 17*17 = 289 = 62*4 + 41, so E = 41 and at least 21 points are low.
2. Lemma (finite check): a block through a low point has at most 6 low points; if exactly 6, its non-low points carry extra degree e >= 19.
3. A low point x has 4 blocks with at most 5 other low points each, i.e. 20 slots. So L - 1 <= 20, which forces L = 21 and all four blocks have A = 6.
   That needs extra degree >= 4*19 = 76. The total is E = 41 plus at most 3 repeated non-low points, each with extra degree <= 41 - (H - 1) = 1, so <= 44 < 76. Contradiction.
