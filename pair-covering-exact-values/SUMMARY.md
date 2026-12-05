# Pair covering numbers C(v,k,2): exact values settled by degree counting (5 Dec 2026)

None of this has been submitted, posted, emailed, or peer reviewed. "New" means no prior proof was found on the live
coveringrepository.com table, LJCR / Zenodo 1.2.1, a paginated Zenodo search, arXiv, or the papers listed in NOVELTY.md.
Todorov (1989) and Bryant et al. (2011) have now been read in full and checked case by case (NOVELTY.md): neither proves any of our bounds; Todorov Thm 3.1(A) gives the weaker (previously known) 38 for (73,13) and 19 for (81,21); BBHMS Thm 4.2 gives 16 for (56,15).

Method: every block is padded to k points, so all points have degree >= r0 and "low" points have degree exactly r0.
(1) A local lemma limits how many low points a block through a low point can hold, and how much extra degree its other points must carry.
(2) A count over the r0 blocks through one low point gives a contradiction. This generalizes T. Ball's C(41,9,2) argument.
"Checks" lists the three independent implementations that rule out U-1:
- **CP**: tool/local_ip.py, per-point model in OR-tools CP-SAT.
- **MILP**: tool/indep_check.py, block-type model in scipy/HiGHS.
- **DP**: tool/standalone_check.py, pure-Python exhaustive DP; copied into each case folder as check_lower_bound.py.

## New exact values (all three checks agree)
| C(v,k,2) | was (live) | now | blocks ruled out | upper-bound source | UB re-verified here | folder |
|---|---|---|---|---|---|---|
| C(73,17,2) | 22-23 | **23** | 22 | Franco Atzeni (local search) | yes | c73_17_2 (lemma also proved by hand) |
| C(36,10,2) | 17-18 | **18** | 17 | LJCR: two copies of a (18,5,2) covering | yes (rebuilt) | c36_10_2 |
| C(46,13,2) | 16-17 | **17** | 16 | Karsten Schölzel (exhaustive search) | yes | c46_13_2 |
| C(52,14,2) | 18-19 | **19** | 18 | LJCR: multiple of (26,7,2) | yes | c52_14_2 |
| C(56,15,2) | 18-19 | **19** | 18 | LJCR: from (57,15,2) by deleting a point | yes | c56_15_2 |
| C(66,18,2) | 17-18 | **18** | 17 | LJCR: multiple of (33,9,2) (Dambmann) | yes (rebuilt) | c66_18_2 |
| C(69,19,2) | 17-18 | **18** | 17 | Flavio Perona | yes | c69_19_2 |
| C(80,22,2) | 17-18 | **18** | 17 | LJCR: multiple of (40,11,2) | yes | c80_22_2 |
| C(67,18,2) | 18-19 | **19** | 18 | LJCR: from (68,18,2) | yes (verified 5 Dec, see PROOF.md) | c67_18_2 |
| C(70,15,2) | 27-28 | **28** | 27 | Franco Atzeni (Feb 2026) | yes (verified 5 Dec, see PROOF.md) | c70_15_2 |
| C(73,13,2) | 38-39 | **39** | 38 | Terenzio Lazzarotto | yes (verified 5 Dec, see PROOF.md) | c73_13_2 |
| C(62,17,2) | 17-18 | **18** | 17 | Peter S. (30 Sep 2026, live site only) | yes (verified 5 Dec, see PROOF.md) | c62_17_2 |
| C(65,14,2) | 27-28 | **28** | 27 | Arhan Canli / Quantavane (25 Oct 2026, live only) | yes (verified 5 Dec, see PROOF.md) | c65_14_2 |

All thirteen upper bounds are now verified by explicit designs (tool/verify_cover.py). (62,17) uses our own annealed design (reproduced from the seed); (65,14) is from Canli's public repo commit ad8554a; (67,18), (70,15), (73,13) are from LJCR 1.2.1 covers.json ((67,18) also rebuilt from an annealed (34,9,2)).

Revision v2 (5 Dec 2026): hand-proof arithmetic for C(73,17,2) corrected (A=17: 224, not 221); Section 2.3 rewritten as an accounting lemma; Pareto pruning proved sound; partial Lean formalization (lean/PairCover); Gardiner index compared (no overlap); Todorov 1989 and Bryant et al. 2011 still unread in full. See preprint/main.pdf and preprint/response.md.

Real record designs were also checked against the lemma's ingredients (tool/verify_on_design.py): (73,17), (46,13), (69,19), (66,18), (80,22), (56,15). All passed.

## Ruled out by our method but already known
| case | value | prior result |
|---|---|---|
| C(47,14,2), C(64,19,2), C(67,20,2), C(81,24,2), C(84,25,2) (and C(70,21,2)) | 15 | Adam Brink, Zenodo 10.5281/zenodo.24484544 (23 Nov 2026): 3v >= 10k implies C >= 15 |
| C(56,12,2) | 28 | Thomas Ball, Zenodo 10.5281/zenodo.24697581 (30 Nov 2026) |
| C(41,11,2), C(45,12,2), C(77,20,2) | 19, 19, 20 | Zhiyu Xiong, Zenodo 10.5281/zenodo.24550537 (26 Nov 2026), Remark 2.1 (q-cut bound) |

## Disagreement cases RESOLVED (round 2) - supplementary, not in the thirteen
| case | upper bound U (LJCR 1.2.1 designs, verified: supplementary/) | finding |
|---|---|---|
| C(58,16,2) b=17, C(48,13,2) b=18, C(76,21,2) b=17 | 18, 19, 18 | CP-SAT uses a per-point local model (F4); MILP and DP use pooled (F2),(F3). F4 is sound and strictly stronger (ablation: only the pooled budget over the non-low points matters; e_min(A=6)=15 per-point vs 12 pooled for (58,16)). HiGHS re-solve of the per-point model (tool/perpoint_milp.py, case_perpoint_milp.py) agrees with CP-SAT: all three ruled out. DP (pooled) leaves L = 19-21, 7-9, 24-25. So the per-point model gives C(58,16,2)=18, C(48,13,2)=19, C(76,21,2)=18, but there is no third independent (solver-free) implementation of F4, so they are NOT added to the thirteen. |

## Pending
- C(91,25,2) b=17 and C(81,21,2) b=19: CP and MILP agree, DP still running (tool/sa_*.log). Upper bound for (81,21) rebuilt and verified (three copies of (27,7,2)), in c81_21_2/.
- About 25 newly listed live gap-1 cases not yet run (tool/run_live_new.py, results_live_new.jsonl).
