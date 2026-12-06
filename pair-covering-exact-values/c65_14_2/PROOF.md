# C(65,14,2) = 28: 27 blocks are impossible
Status: exact value proved here (live coveringrepository.com 5 Dec 2026 shows the gap). To our knowledge the lower bound is new: the best published bound we evaluated, including Hall–Horsley–Stinson 2024, is the previous repository value (see ../NOVELTY.md). Nothing submitted, posted or sent.
Lemma inputs (same as c36_10_2/PROOF.md): for a block B0 through a low point with A low and h=k-A non-low points (total extra degree e>=h), and the other b-1 blocks with a_j low / c_j non-low points of B0: sum a_j=(r0-1)A, sum c_j=(r0-1)h+e, a_j<=A, c_j<=h, sum a_j(a_j+c_j-1) <= s0*A (repeats at low points), sum n_j(n_j-1) <= k*s0+(k-1)e (all repeats in B0). check_lower_bound.py enumerates every histogram by DP.
Cross-checks: tool/local_ip.py (CP-SAT) and tool/indep_check.py (HiGHS) also rule out b.
Upper bound 28: Arhan Canli (Quantavane), live repository 25/10/2026 (LJCR 1.2.1 lists 29). VERIFIED here (5 Dec 2026): `witness28_canli.txt` is file coverings/C_65_14_2_28.txt from github.com/arhancanli/quantavane-covering-records (commit ad8554a, 21 Nov 2026); 28 blocks of 14 cover all 2,080 pairs (`python3 ../tool/verify_cover.py witness28_canli.txt 65 14 28`).

1. d >= 5 (64 others, 13 per block); low: d=5, s0=1. 27*14 = 378 = 65*5 + 53, so E = 53 and at least 12 points are low.
2. Lemma (finite check): a block through a low point has at most 4 low points; with A=4 its 10 non-low points carry e >= 14; otherwise e >= h = 14 - A (>= 11).
3. A low point x has 5 blocks, 65 slots for 64 points (at most one repeat), and at most 3 other low points per block, so L <= 16.
   For each L from 12 to 16, the cheapest pattern of A-values that fits L - 1 other low points needs more extra degree than is available
   (E = 53 plus one repeated point's extra degree <= 53 - (H - 1)):
   L=12: 58 > 54; L=13: 61 > 55; L=14: 64 > 56; L=15: 67 > 57; L=16: 70 > 58. Contradiction.
