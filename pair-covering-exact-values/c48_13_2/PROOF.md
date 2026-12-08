# C(48,13,2) = 19

Status: exact value proved here. To our knowledge the lower bound 19 is new. The repository recorded 18; Hall–Horsley–Stinson 2024 also gives 18 (see ../NOVELTY.md). Nothing submitted, posted or sent.

Upper bound: `witness19_ljcr121.txt`, 19 blocks of 13 points (LJCR 1.2.1, "simple construction from (49,13,2)", D. Gordon, 2010); every one of the 1128 pairs is covered (`python3 ../tool/verify_cover.py witness19_ljcr121.txt 48 13 19`).

Lower bound: suppose 18 blocks of size 13 cover all pairs of a 48-set (indexed family, padding as in the paper).
r0 = ceil(47/12) = 4, s0 = 4*12-47 = 1, E = 18*13 - 48*4 = 42 < 48, so at least 6 points are low (degree 4).

* Pooled local conditions (F1)-(F3) (tool/standalone_check.py) leave, for a block through a low point with A low points and extra degree e on its h = 13-A non-low points: A <= 3, and for A = 3 every e from 11 to 42.
* The per-point conditions (F4) (paper, Section 5.2) exclude, for this parameter set, cells that the pooled model leaves. They are not strictly stronger in general: the implemented (F4) omits the block-composition coupling, and on a frozen set of 298 cells the two engines are incomparable (10 cells only the pooled engine, 6 only the per-point model). For A = 3 they exclude e = 11 and e = 12 (the other cells are unchanged). `tool/perpoint_dp.py 48 13 18 3 11 12` proves this exhaustively without any solver: for every distribution of the extra degrees t_y >= 1 over the 10 non-low points (all partitions of e-10 into at most 10 parts), with the points grouped in classes of equal t and the conditions pooled inside each class (a relaxation of F4), a Pareto-front DP over the other 17 blocks finds no solution.
* The knapsack over the 4 blocks through a low point (accounting lemma) with these local tables has no solution for any number L >= 6 of low points: `python3 ../tool/promoted_check.py 48 13 18 3:11 3:12`, which first re-runs the two cells and refuses to continue unless both are infeasible.
* The CP-SAT per-point model (`tool/local_ip.py 48 13 18`) and the HiGHS per-point model (`tool/case_perpoint_milp.py 48 13 18`) independently rule out 18 blocks.

Hence C(48,13,2) >= 19 and with the design above C(48,13,2) = 19. Prior lower bound on the repository: 18.
