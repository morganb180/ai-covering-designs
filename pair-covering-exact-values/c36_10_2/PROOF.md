# C(36,10,2) = 18: 17 blocks are impossible
Status: exact value proved here (live coveringrepository.com 5 Dec 2026: 17 <= C <= 18, LB from Horsley). To our knowledge the lower bound 18 is new: Hall–Horsley–Stinson 2024 gives 17, equal to the previous repository bound (see ../NOVELTY.md).
Nothing submitted, posted or sent.
Upper bound 18: double an 18-block (18,5,2) covering (LJCR: "Multiple of (18,5,2) covering"; C(18,5,2)=18 is classical).
`witness18_doubled.txt` was rebuilt here by `find_18_5_2.py` and covers all 630 pairs.

Proof. Suppose 17 blocks of 10 points cover all pairs of 36 points (pad short or missing blocks).
1. Degrees d >= 4 (35 others, 9 per block), excess s = 9d - 35; low points have d=4, s=1. 170 = 36*4 + 26, so E = 26 and at least 10 points are low.
2. Local lemma (exhaustive finite check): **a block that contains a low point contains at most 3 low points.**
   Inputs: for a block B0 with A low and h = 10-A non-low points (total extra degree e), and the 16 other blocks with a_j low / c_j non-low points of B0:
   sum a_j = 3A; sum c_j = 3h + e; a_j <= A; c_j <= h;
   repeats at low points: sum a_j (a_j + c_j - 1) <= A (each low point has 1 repeated pair);
   all repeats inside B0: sum n_j(n_j-1) <= 10*1 + 9e, n_j = a_j + c_j (equivalent to covering the 10*26 pairs from B0 to the outside).
   `check_lower_bound.py` enumerates all (a_j, c_j) histograms by DP and finds no solution for any A >= 4 and any e in [h, 26].
3. Counting. Take a low point x. The other >= 9 low points each lie in one of x's 4 blocks. Those blocks hold 4*9 = 36 slots for 35 points, so there is at most 1 repeat.
   By the lemma each block holds at most 2 low points besides x, so there are at most 8 low slots. 8 < 9, contradiction.

Cross-checks: tool/local_ip.py (CP-SAT, per-point model) and tool/indep_check.py (HiGHS, block-type model) also rule out 17.
