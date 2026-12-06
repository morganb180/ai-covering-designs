# C(56,15,2) = 19: 18 blocks are impossible
Status: exact value proved here (live coveringrepository.com 5 Dec 2026: 18 <= C <= 19, 19-block design LJCR dated 08/01/2009). To our knowledge the lower bound 19 is new: Hall–Horsley–Stinson 2024 and Bryant et al. 2011 give at most 18 and 16 (see ../NOVELTY.md).
Nothing submitted, posted or sent.

Proof. Suppose 18 blocks of 15 points cover all pairs of 56 points.
1. d >= 4 (55 others, 14 per block), s = 14d - 55; low points have d=4, s=1. 270 = 56*4 + 46, so E = 46 and at least 10 points are low.
2. Local lemma (exhaustive finite check in check_lower_bound.py, same inputs as c36_10_2 with 17 other blocks):
   **a block that contains a low point contains at most 3 low points.**
3. Counting. A low point x has 4 blocks with 56 slots for 55 points (at most 1 repeat), and at most 2 other low points per block, so at most 8 low slots.
   But there are >= 9 other low points. Contradiction.
Cross-checks: tool/local_ip.py (CP-SAT) and tool/indep_check.py (HiGHS) agree.
