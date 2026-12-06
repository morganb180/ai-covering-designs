# C(73,17,2) = 23: 22 blocks are impossible

Status (corrected 6 Dec 2026): exact value C(73,17,2)=23 proved here. Not submitted, posted or sent anywhere. The lower bound 23 already follows from Hall–Horsley–Stinson 2024, Theorem 1.5 and Lemma 3.4: F(22)=(239+sqrt(3529))/1276 > 17/73 (see ../NOVELTY.md). The repository had recorded only the Schönheim bound 22. The exact value was not found previously recorded, and the proof in this folder is independent of that paper.
- Upper bound 23: Franco Atzeni, local search (live coveringrepository.com entry dated 12/11/2024; LJCR / Zenodo 1.2.1 lists the same 23).
  The block list is in `witness23_atzeni.txt`, taken from the archived LJCR page. It is checked here: 23 blocks of 17 points, all 2,628 pairs covered.
- Previous lower bound recorded on LJCR 1.2.1 and the live site: 22 (Schönheim). Hall–Horsley–Stinson 2024 already gives 23.
- Novelty check, see `../NOVELTY.md`. The lower bound follows from that 2024 theorem; the exact value was not found previously recorded. Brink's 14-block theorem, Xiong's Max-Cut bound
  (needs v = r(k-1)+1, but 72/16 is not an integer) and Ball's C(41,9,2), C(36,8,2), C(51,11,2), C(56,12,2) preprints don't apply.
  Todorov (1989) and Bryant et al. (2011) were read in full (5 Dec 2026): neither gives anything beyond Schoenheim 22 for (73,17) (see ../NOVELTY.md).

## Proof
Suppose 22 blocks of size 17 cover all pairs of a 73-set. (A smaller cover can be padded with repeated blocks, and a short block can be padded with points.)

1. **Degrees.** A point meets at most 16 others per block and has 72 to meet, so its degree is d >= 5.
   Its excess s = 16d - 72 = sum over other points z of (lambda_yz - 1). A *low* point has d = 5 and s = 8.
   The incidences total 22*17 = 374 = 73*5 + 9, so the degree excesses d - 5 sum to E = 9.
   So at most 9 points are non-low and at least 64 are low.
2. **Local lemma: every block B0 that contains a low point contains at least 4 non-low points.**
   Say B0 has A low and h = 17 - A non-low points. For each of the other 21 blocks j, let a_j and c_j be the numbers of
   low and non-low points of B0 that it contains. Then:
   - (i) sum a_j = 4A, since each low point has 4 other blocks.
   - (ii) sum c_j >= 5h, since each non-low point has at least 5 other blocks, and c_j <= h.
   - (iii) Each low point y of B0 meets every point of B0 inside B0 already. Each further B0-point in one of y's other 4 blocks is a
     repeated pair, and y has only 8 repeats in total. Summing over the low points: sum a_j (a_j + c_j - 1) <= 8A,
     that is, sum a_j^2 + sum a_j c_j <= 12A.

   Let m be the number of blocks with a_j >= 1. Blocks with a_j = 0 hold at most h(21 - m) of the c-incidences, so
   sum a_j c_j >= 5h - h(21 - m). Also sum a_j^2 >= the balanced minimum of 4A split into m integers. So:
   - A = 17: 68 split 21 ways gives sum a^2 >= 224 (five 4s and sixteen 3s; corrected 5 Dec 2026, the earlier text said 221, which is only the Cauchy-Schwarz bound) > 204.  A = 16: 64 split 21 ways gives >= 196 > 192.
   - A = 15 (h=2): m=21 gives min 174 (eighteen 3s and three 2s) against an allowance of 180-10 = 170. m=20 gives min 180 against 172. m<=19 gives >= 190 > 180.
   - A = 14 (h=3): m=21 gives min 154 (fourteen 3s, seven 2s) against 168-15 = 153. m=20: 160 against 156. m=19: 166 against 159.
     m=18: 176 > 168. m<=17: > 184.
   So A <= 13, i.e. h >= 4. (`check_lower_bound.py` checks this by exhaustive DP. It also shows A = 13 is impossible, so in fact h >= 5.)
3. **Counting.** Fix a low point x. Its 5 blocks contain 5*16 = 80 slots for the other 72 points, and every point appears at least once.
   So at most 8 slots are repeats. Non-low points then fill at most 9 + 8 = 17 slots, but step 2 needs at least 5*4 = 20. Contradiction.

Hence C(73,17,2) >= 23, and with Atzeni's design C(73,17,2) = 23.

## Files
- `check_lower_bound.py` / `.log`: standalone pure-Python check of steps 1-3 (exhaustive DP for the lemma).
- `witness23_atzeni.txt`: the 23-block covering. `python3 ../tool/verify_on_design.py witness23_atzeni.txt 73 17` checks
  that it covers every pair and that facts (i)-(iii) hold for each of its blocks through a low point (20 blocks).
- Cross-checks: `../tool/local_ip.py 73 17 22` (CP-SAT per-point model) and `../tool/indep_check.py 73 17 22` (HiGHS block-type model) both rule out 22.
