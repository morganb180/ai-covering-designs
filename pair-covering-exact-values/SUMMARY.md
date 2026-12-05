# Pair covering numbers C(v,k,2): exact values settled by degree counting (5 Dec 2026)

None of this has been submitted, posted, emailed, or peer reviewed. "New" means no prior proof was found on the live
coveringrepository.com table, LJCR / Zenodo 1.2.1, a paginated Zenodo search, arXiv, or the papers listed in NOVELTY.md.
One caveat remains: Todorov, Combinatorica 9 (1989) could not be read in full (see NOVELTY.md). Nothing found suggests it covers these cases.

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
| C(67,18,2) | 18-19 | **19** | 18 | LJCR: from (68,18,2) | no (repository value) | c67_18_2 |
| C(70,15,2) | 27-28 | **28** | 27 | Franco Atzeni (Feb 2026) | no (repository value) | c70_15_2 |
| C(73,13,2) | 38-39 | **39** | 38 | Terenzio Lazzarotto | no (repository value) | c73_13_2 |
| C(62,17,2) | 17-18 | **18** | 17 | Peter S. (30 Sep 2026, live site only) | no (repository value) | c62_17_2 |
| C(65,14,2) | 27-28 | **28** | 27 | Arhan Canli / Quantavane (25 Oct 2026, live only) | no (repository value) | c65_14_2 |

Real record designs were also checked against the lemma's ingredients (tool/verify_on_design.py): (73,17), (46,13), (69,19), (66,18), (80,22), (56,15). All passed.

## Ruled out by our method but already known
| case | value | prior result |
|---|---|---|
| C(47,14,2), C(64,19,2), C(67,20,2), C(81,24,2), C(84,25,2) (and C(70,21,2)) | 15 | Adam Brink, Zenodo 10.5281/zenodo.24484544 (23 Nov 2026): 3v >= 10k implies C >= 15 |
| C(56,12,2) | 28 | Thomas Ball, Zenodo 10.5281/zenodo.24697581 (30 Nov 2026) |
| C(41,11,2), C(45,12,2), C(77,20,2) | 19, 19, 20 | Zhiyu Xiong, Zenodo 10.5281/zenodo.24550537 (26 Nov 2026), Remark 2.1 (q-cut bound) |

## Dropped (checks disagree, so not claimed)
| case | reason |
|---|---|
| C(58,16,2) b=17, C(48,13,2) b=18, C(76,21,2) b=17 | CP rules it out, but the weaker MILP model does not. Not counted. |

## Pending
- C(91,25,2) b=17 and C(81,21,2) b=19: CP and MILP agree, DP still running (tool/sa_*.log). Upper bound for (81,21) rebuilt and verified (three copies of (27,7,2)), in c81_21_2/.
- About 25 newly listed live gap-1 cases not yet run (tool/run_live_new.py, results_live_new.jsonl).
