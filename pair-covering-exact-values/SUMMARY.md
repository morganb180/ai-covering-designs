# Pair covering numbers C(v,k,2): FOURTEEN exact values settled by degree counting (6 Dec 2026, v6)

None of this has been submitted, posted, emailed, or peer reviewed. "New" means that no published lower bound we could evaluate implies the value (Schönheim, Horsley 2017 Theorems 1, 11 and 14, Todorov 1989, Bryant et al. 2011, Mills 1979 via Hall–Horsley–Stinson, Hall–Kelly–Tian, and Hall–Horsley–Stinson 2024, plus the 2026 preprints in NOVELTY.md), and that the exact value was not found on the live coveringrepository.com table, LJCR / Zenodo 1.2.1, a paginated Zenodo search, or arXiv.
Todorov (1989) and Bryant et al. (2011) have been read in full and checked case by case (NOVELTY.md): neither proves any of our bounds; Todorov Thm 3.1(A) gives the weaker (previously known) 38 for (73,13) and 19 for (81,21); BBHMS Thm 4.2 gives 16 for (56,15). Hall, Horsley and Stinson, Des. Codes Cryptogr. 92 (2024) 2863-2879, Theorem 1.5 and Lemma 3.4, already give the lower bounds C(46,13,2)≥17, C(62,17,2)≥18, C(66,18,2)≥18 and C(73,17,2)≥23. Those four exact values were not found previously recorded; the proofs here are independent. The other ten lower bounds are, to our knowledge, new. The same paper also gives C(45,12,2)≥19, C(91,25,2)≥18, and C≥15 for (47,14), (64,19), (67,20), (81,24) and (84,25). For C(73,17,2), F(22)=(239+sqrt(3529))/1276 > 17/73.

Method: every block is padded to k points, so all points have degree >= r0 and "low" points have degree exactly r0.
(1) A local lemma limits how many low points a block through a low point can hold, and how much extra degree its other points must carry.
(2) A count over the r0 blocks through one low point gives a contradiction. This generalizes T. Ball's C(41,9,2) argument.
"Checks" lists the three independent implementations that rule out U-1:
- **CP**: tool/local_ip.py, per-point model in OR-tools CP-SAT.
- **MILP**: tool/indep_check.py, block-type model in scipy/HiGHS.
- **DP**: tool/standalone_check.py, pure-Python exhaustive DP; copied into each case folder as check_lower_bound.py.

## Exact values (all three checks agree)

Rows (46,13), (62,17), (66,18) and (73,17): the lower bound already follows from Hall–Horsley–Stinson 2024 (Theorem 1.5 + Lemma 3.4). The other ten lower bounds are, to our knowledge, new.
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

All thirteen original upper bounds (and the fourteenth, the LJCR 19-block design for (48,13), c48_13_2/) are verified by explicit designs (tool/verify_cover.py). (62,17) uses our own annealed design (reproduced from the seed); (65,14) is from Canli's public repo commit ad8554a; (67,18), (70,15), (73,13) are from LJCR 1.2.1 covers.json ((67,18) also rebuilt from an annealed (34,9,2)).

Revision v2 (5 Dec 2026): hand-proof arithmetic for C(73,17,2) corrected (A=17: 224, not 221); Section 2.3 rewritten as an accounting lemma; Pareto pruning proved sound; partial Lean formalization (lean/PairCover); Gardiner index compared (no overlap); Todorov 1989 and Bryant et al. 2011 still unread in full. See preprint/main.pdf and preprint/response.md.

Real record designs were also checked against the lemma's ingredients (tool/verify_on_design.py): (73,17), (46,13), (69,19), (66,18), (80,22), (56,15). All passed.

## Ruled out by our method but already known
| case | value | prior result |
|---|---|---|
| C(47,14,2), C(64,19,2), C(67,20,2), C(81,24,2), C(84,25,2) (and C(70,21,2)) | 15 | Adam Brink, Zenodo 10.5281/zenodo.24484544 (23 Nov 2026): 3v >= 10k implies C >= 15. All except (70,21) also follow from Hall–Horsley–Stinson 2024. |
| C(56,12,2) | 28 | Thomas Ball, Zenodo 10.5281/zenodo.24697581 (30 Nov 2026) |
| C(41,11,2), C(45,12,2), C(77,20,2) | 19, 19, 20 | Zhiyu Xiong, Zenodo 10.5281/zenodo.24550537 (26 Nov 2026), Remark 2.1 (q-cut bound). C(45,12,2)≥19 also follows from Hall–Horsley–Stinson 2024. |

## Disagreement cases (round 2); (48,13) was later promoted to the fourteenth value; (58,16) and (76,21) are unresolved further cases, not claimed
| case | upper bound U (LJCR 1.2.1 designs, verified: supplementary/) | finding |
|---|---|---|
| C(58,16,2) b=17, C(48,13,2) b=18, C(76,21,2) b=17 | 18, 19, 18 | CP-SAT uses a per-point local model (F4); MILP and DP use pooled (F2),(F3). The implemented (F4) is sound on the cells it states, but it does not record the block-composition coupling, so it does not imply (F1)-(F3). The two engines are incomparable: on a frozen set of 298 cells the per-point model rules out 6 cells the pooled engine does not, (48,13;18), (58,16;17), (76,21;17), (82,22;18), (90,19;28), (93,20;27), and the pooled engine rules out 10 the per-point model does not, (47,11;22), (50,15;14), (60,18;14), (68,13;32), (70,21;14), (71,19;18), (77,23;14), (80,24;14), (94,22;22), (98,23;22). Adding the composition coupling recovers the latter ten. The ablation on (58,16) still stands for that cell (e_min(A=6)=15 per-point vs 12 pooled). HiGHS re-solve of the per-point model (tool/perpoint_milp.py, case_perpoint_milp.py) agrees with CP-SAT: all three ruled out. DP (pooled) leaves L = 19-21, 7-9, 24-25. So the per-point solvers report that b is impossible in all three cases. C(48,13,2)=19 was later promoted (Round 4 below). C(58,16,2) and C(76,21,2) were later stated only as a conjecture (Conjecture 13 of the paper), not as established equalities; they are not among the fourteen results. |

## Pending (historical; the research scope was later frozen at the fourteen values, and these items were not pursued for this paper)
- C(91,25,2) b=17 and C(81,21,2) b=19: CP and MILP agree, DP still running (tool/sa_*.log). Upper bound for (81,21) rebuilt and verified (three copies of (27,7,2)), in c81_21_2/.
- About 25 newly listed live gap-1 cases not yet run (tool/run_live_new.py, results_live_new.jsonl).

## Round 3 (v4) update
- (48,13) b=18: the two cells where the per-point model differs from the pooled one, (A,e)=(3,11),(3,12), are proved infeasible by the solver-free tool/perpoint_dp.py (class-pooled relaxation of F4, exhaustive over all extra-degree distributions); tool/promoted_check.py then rules out b=18 without any solver. C(48,13,2)>=19, with the verified 19-block LJCR design, meets the three-implementation standard (not yet merged into the headline 'thirteen').
- (58,16) b=17 cells (6,12),(6,13),(6,14) and (76,21) b=17 cells (7,16),(7,17): perpoint_dp.py jobs still running when v4 was cut (logs tool/perpoint_dp_*.log in the working directory, not in the archive); these two stay supplementary.
- C(73,17,2)=23: Section 3 of the paper now uses the linear tangent-line proof (a^2+ac >= 5a-6+c, summed to 8A+5h <= 126, so every block has >= 4 non-low points).

## Round 4 (v5): C(48,13,2)=19 PROMOTED to the fourteenth main result
- Lower bound: C(48,13,2) >= 19 (b=18 impossible) by the per-point local conditions (F4). Three implementations: CP-SAT (tool/local_ip.py), HiGHS (tool/perpoint_milp.py, case_perpoint_milp.py), solver-free (tool/perpoint_dp.py proves cells (A,e)=(3,11),(3,12) infeasible; tool/promoted_check.py then runs the pooled DP with them removed). verify_all.sh re-runs the cells every time and fails loudly otherwise.
- Upper bound: LJCR 1.2.1, 19 blocks of 13, 1128/1128 pairs (c48_13_2/witness19_ljcr121.txt).
- Novelty (free sources): repository LB was 18 (Horsley-type), Schonheim 15; Todorov 1989 / BBHMS give nothing beyond 15 (paper_check.py); Xiong q-cut needs v=r(k-1)+1 (47/12 not integral); Brink gives 15; Ball's four cases differ; Gardiner has no t=2 record at (48,13); citing works of Todorov contain no such bound. Mills / Todorov 1981-85 only via reviews and citations.
- Remaining further cases, later stated only as a conjecture and not as equalities: (58,16) and (76,21) (see 'Round 3' above); perpoint_dp cells for them were still pending at that time.
- Paper: Section 5.2 F4 statement corrected (sum_n c_n <= b-1; code: tool/local_ip.py line 41, tool/perpoint_milp.py line 37). Section 6 rewritten (indexed-family definition; CoveringC73 described; placeholder for the general framework).

Round 5 (v5, 5 Dec 2026): fourteenth value C(48,13,2)=19 promoted; F4 constraint corrected (sum_n c_n <= b-1); verify_all.sh re-proves the two (48,13) cells solver-free before the promoted check; Section 6 rewritten: all 14 values formalized end to end in Lean 4 (project lean/CoveringC73 v2, built on the box; checkers assume 1<=E<v), with a pure-count remark (six cases); complete Lean project included in the archive. The two further cases (58,16) and (76,21) remain unclaimed (stated in v6 as a conjecture).

## Round 5 (v5): scope frozen at fourteen; paper reframed around integer certificates and their Lean verification
- Research scope frozen at fourteen exact values. The jobs for (58,16) and (76,21) were stopped; status in tool/perpoint_dp_further_cases_status.txt: (58,16) cell (6,12) infeasible, (6,13), (6,14), (76,21) (7,16), (7,17) unfinished. Both cases are reported as unresolved further cases (paper Section 6.3), not claimed, not formalized.
- Soundness run sanity2: 527 of 527 entries done, 0 false exclusions (tool/sanity2_combined.log).
- Title at that revision: "Fourteen Exact Pair-Covering Numbers via Degree Counting and Formally Verified Integer Certificates" (changed on 6 Dec 2026 to "Exact Pair-Covering Numbers via Degree Counting and Formally Verified Integer Certificates"; see the novelty correction below). New Section 4 (certificate criterion, tangent inequalities, pure count, LP discovery and why the solver is not trusted, domain 1 <= E < v, Appendix A with the certificates of the six pure-count cases). Lean (Section 7): all 14 values machine-checked end to end; project lean/CoveringC73 (v2) is in the archive; checkers assume 1 <= E < v; the aggregate leanchecker (CoveringC73.Cases) runs out of memory on a 15 GB box, so replay is per module (tools/leanchecker_per_module.py, CI matrix job; per-module log with times and peak RAM). The v5 CI workflow later passed on GitHub Actions on PR #2 at head 06c5167.
- tool/check_certificates.py: independent exact Python re-check of all 162 certificates (verify_all.sh --quick).

## Round 6 (v6, 6 Dec 2026): final referee corrections; scope still frozen at fourteen
- No new searches or formalization extensions. The two further cases are stated only as a conjecture (paper Conjecture 13): we conjecture C(58,16,2)=18 and C(76,21,2)=18; the upper bounds are verified, the matching lower bounds are not established.
- Editorial corrections from the final review of v5: LP profiles with a nonpositive margin are "not excluded by the LP relaxation" (absence of a certificate does not establish feasibility); a valid certificate implies DP infeasibility, but not conversely; the broken Table ?? in Corollary 11 now points to the provenance table; the duplicate (48,13) row in the domain table is removed; stale "thirteen" wording is corrected, keeping historical references; certificate counts are 6 to 16 pooled certificates per case (162 in total), plus seven additional per-point certificates for (48,13), checked in Lean only; E=0 means every point has minimum degree, and is a perfect covering only if also s0=0; attribution and third-party licensing are clarified.
- PR #2 (v5) was merged into main (commit 7e4ae52) after CI passed at head 06c5167. At the time of that commit, pull request #3 had not yet been opened. The novelty correction below is on the open pull request #3, which is not merged. Nothing has been posted to Zenodo or submitted.

## Novelty correction (6 Dec 2026, on the open PR #3; not a new claim set)

The fourteen exact values are unchanged. An exact-arithmetic comparison with published bounds qualifies the novelty wording. It is an author-side correction, not an independent professional review.

- Title is now "Exact Pair-Covering Numbers via Degree Counting and Formally Verified Integer Certificates".
- Lower bounds already implied by Hall, Horsley and Stinson, Des. Codes Cryptogr. 92(10) (2024) 2863-2879, arXiv:2309.00213, Theorem 1.5 (= arXiv Theorem 1.3) and Lemma 3.4: C(46,13,2)≥17, C(62,17,2)≥18, C(66,18,2)≥18, C(73,17,2)≥23. For (73,17), F(22)=(239+sqrt(3529))/1276 > 17/73. The repository had recorded only the Schönheim numbers. The exact values were not found previously stated. The proofs and the Lean formalization are independent of that paper.
- To our knowledge new lower bounds (best published bound evaluated is the previous repository value, one below): (36,10), (48,13), (52,14), (56,15), (65,14), (67,18), (69,19), (70,15), (73,13), (80,22).
- The same 2024 bound also gives C(91,25,2)≥18, C(45,12,2)≥19, and C≥15 for Brink's cells (47,14), (64,19), (67,20), (81,24), (84,25). (70,21) does not already follow from it. Brink is still credited for the Lean formalization of 3v≥10k ⇒ C≥15.
- The per-point model is not strictly stronger than the pooled model. On 298 frozen cells, 10 are settled only by the pooled engine and 6 only by the per-point engine. The implemented (F4) omits the block-composition coupling, so it does not imply (F1)-(F3).
- tool/paper_check.py now includes the published BBHMS hypotheses (k≥4, the equality/parity/perfect-square clause and the exception list in Theorem 3.4, and the (4,3) exception in Theorem 4.2). The sixteen case verdicts are unchanged. Without the (4,3) exception the conditions would assert the false bound C(4,3,2)≥4.
