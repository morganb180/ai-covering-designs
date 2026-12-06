# C(52,14,2) = 19: 18 blocks are impossible
Status: exact value proved here (live: 18 <= C <= 19). To our knowledge the lower bound 19 is new: the best published bound we evaluated, including Hall–Horsley–Stinson 2024, is 18 (see ../NOVELTY.md). Nothing submitted, posted or sent.
Upper bound 19: LJCR "Multiple of (26,7,2) covering"; `witness19.txt` covers all 1,326 pairs.

Proof. Suppose 18 blocks of 14 points cover all pairs of 52 points.
1. d >= 4, s = 13d - 51; low points have d=4, s=1. 252 = 52*4 + 44, so E = 44 and at least 8 points are low.
2. Local lemma (exhaustive finite check): a block through a low point has at most 3 low points, and if it has exactly 3,
   its 11 non-low points carry total extra degree e >= 14.
3. Counting. Take a low point x. Its 4 blocks have 52 slots for 51 points (at most 1 repeat). So at most 8 low slots, which gives L - 1 <= 8, i.e. L is 8 or 9.
   To fit L - 1 >= 7 low points, at least three of x's blocks have exactly 3 low points, so their extra degree is >= 3*14 = 42.
   The fourth block has >= 11 non-low points with extra degree >= 11, for a total >= 53.
   But the extra degree of all points is E = 44. The single repeated slot can add at most one more point's extra degree,
   which is <= 44 - (H - 1) = L - 7 <= 2 (each of the H = 52 - L non-low points has extra degree >= 1). So the total is <= 46 < 53. Contradiction.
Cross-checks: local_ip.py and indep_check.py agree.
