# C(46,13,2) = 17: 16 blocks are impossible
Status: exact value C(46,13,2)=17 proved here (live repository gap was 16 <= C <= 17). The lower bound 17 already follows from Hall–Horsley–Stinson 2024, Theorem 1.5 and Lemma 3.4 (13/46 < F(16); see ../NOVELTY.md). The exact value was not found previously recorded, and the proof in this folder is independent of that paper. Nothing submitted, posted or sent.
Upper bound 17: Karsten Schölzel (exhaustive search), LJCR; `witness17.txt` covers all 1,035 pairs.

Proof. Suppose 16 blocks of 13 points cover all pairs of 46 points.
1. d >= 4 (45 others, 12 per block), s = 12d - 45; low points have d=4, s=3. 208 = 46*4 + 24, so E = 24 and at least 22 points are low.
2. Local lemma (exhaustive finite check, same inputs as in c36_10_2 with s0=3, 15 other blocks):
   **a block that contains a low point contains at most 6 low points.**
3. Counting. Take a low point x, which has 4 blocks. Each holds at most 5 low points besides x, so at most 20 low slots. But the other >= 21 low points must each appear. Contradiction.
Cross-checks: local_ip.py and indep_check.py agree. verify_witness.log: the lemma's facts hold on all 11 blocks of the real 17-block design that pass through low points.
