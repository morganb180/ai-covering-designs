---
title: "Response to the third-round referee report on v4, the round-4 revision directions, and the final review of v5: v6"
author: "Morgan Brown (with computational assistance from Grok, xAI)"
date: "6 December 2026"
---

We thank the referee for independently checking the 159 checksums of v4, the 19-block witness for $(48,13)$ and the three per-point implementations, and later for independently extracting the v5 archive, verifying both checksum manifests, and executing `verify_witnesses.sh` and `tool/check_certificates.py`. This document answers (Part I) the seven points of the third-round report, (Part II) the ten revision directions of round 4 (research scope frozen at fourteen values; paper reframed around the integer certificates and their Lean verification), and (Part III) the eleven points of the final referee review of v5. Part IV records the 6 December 2026 novelty correction. **Nothing has been posted to a preprint server or submitted to a journal.** The correction is an author-side exact-arithmetic check against published bounds. It is not an independent professional review. Pull request #2, which added the v5 materials, was merged into `main` (merge commit `7e4ae52`) after CI passed at head `06c5167` (jobs `pure-python-checks`, `lean-covering`, `lean-kernel-replay`; https://github.com/morganb180/ai-covering-designs/pull/2). The v5 snapshot is therefore publicly visible in the repository. The v6 release candidate is pull request #3 (https://github.com/morganb180/ai-covering-designs/pull/3), which is open and not merged. The novelty correction of Part IV is an additional commit on that pull request's existing branch. The archive is `pair-covering-revision-v6.tgz`; the paper is `preprint/main.pdf` (v6, 27 pages after the novelty correction, no overfull boxes, no undefined references).

# Part I. Round 3

## R3.1 Section 5.2 (now Section 6.2), (F4): the constraint $\sum_n c_n\le b-1$

*Done.* The manuscript now states, in (F4): for every $n\ge1$, $\sum_{y\in B_0}M_y(n)=n\,c_n$, where $c_n$ is the number of blocks other than $B_0$ meeting $B_0$ in exactly $n$ points, and, separately, $\sum_{n\ge1}c_n\le b-1$. The justification now says: a block $B\ne B_0$ with $|B\cap B_0|=n$ is counted once in $M_y(n)$ for each of its $n$ points $y\in B\cap B_0$ (so it contributes $n$ to the left side and $1$ to $c_n$), and the classes counted by $c_1,c_2,\dots$ are disjoint classes of the $b-1$ other blocks, so their sum is at most $b-1$; it is *not* $n c_n\le b-1$.

*Code check (both solver models use the correct constraint).*

* CP-SAT: `tool/local_ip.py`, line 41: `m.Add(sum(c[1:])<=b-1)`; the identity $\sum_yM_y(n)=nc_n$ is `m.Add(sum(M[y][n] for y in range(npts))==n*c[n])` (line 52). The docstring (line 11) also reads `sum_n c_n <= b-1`.
* HiGHS: `tool/perpoint_milp.py`, line 37: `add({ic(n):1 for n in range(1,k+1)},0,b-1)` (a row with all coefficients 1 on the $c_n$ and bound $b-1$), and line 36: `d[ic(n)]=-n` for the identity.
* The solver-free `tool/perpoint_dp.py` does not use $c_n$; it places exactly $b-1$ block types (the empty type $a=c=0$ is allowed), which is the same constraint by construction.

So this was a manuscript error only; the computations were not affected.

## R3.2 `verify_all.sh` must reproduce the cell proofs

*Done.* `tool/promoted_check.py v k b A:e ...` now (i) runs `perpoint_dp.py`'s decision procedure for every listed cell, prints `INFEASIBLE (proved)` or `FEASIBLE`, and **exits with status 1 and a message on stderr if any cell is not proved infeasible**; (ii) only then runs the pooled DP with exactly those cells removed. No saved log is read. `verify_all.sh` calls it for $(48,13;b{=}18)$ with cells $(3,11)$ and $(3,12)$, checks that the output contains two `INFEASIBLE (proved)` lines and the line `C(48,13,2) >= 19`, and fails the whole run otherwise. `c48_13_2/check_lower_bound.py` does the same, so `run_all_checks.sh` includes it.

*Quick or full?* It is in `--quick`. The two cells take about 54 CPU seconds in total and the pooled DP about 25 s (measured while the box was heavily loaded: about 2 min wall for the cells); the default quick run is therefore a few minutes, which is documented in `README.md` and in the header of `verify_all.sh`.

## R3.3 Promotion of $C(48,13,2)=19$ to the fourteenth main result

*Done.* Upper bound: the LJCR 1.2.1 design (19 blocks of 13, 1,128/1,128 pairs; `c48_13_2/witness19_ljcr121.txt`). Lower bound by three implementations (CP-SAT and HiGHS on the per-point model, and the solver-free `perpoint_dp.py` + `promoted_check.py`), and, in v5, also in Lean (item R4.2). Novelty (free sources only): the Covering Repository lists $18\le C(48,13,2)\le19$ (D. Gordon, 2010), so the previous lower bound was $18$; Todorov (1989) and Bryant et al. (2011) give nothing beyond the Schönheim bound $15$ (`tool/paper_check.py` now includes $(48,13)$); Xiong's Remark 2.1 needs $v=r(k-1)+1$; Brink gives $15$; none of Ball's four cases applies; Gardiner's index has no $t=2$ record at $(48,13)$; the eight works citing Todorov 1989 contain no such bound. The claim for $(48,13)$ stays "to our knowledge, no prior proof": Hall, Horsley and Stinson (2024) give 18, the previous repository bound (Part IV). Title, abstract, tables, domain table, provenance and prior-bounds tables, related work, data availability, `README.md`, `SUMMARY.md`, `NOVELTY.md` and `LITERATURE.md` all say fourteen, and they now separate the ten lower bounds that are, to our knowledge, new from the four that already follow from that 2024 paper.

## R3.4 Section 6 (Lean): indexed-family definition, no outdated PairCover text

*Done* (and then replaced by the full formalization, see R4.2/R4.6): the definition is the indexed family `B : Fin b → Finset (Fin v)`, every block of size exactly $k$, repeats allowed, padding and well-posedness lemmas; the description of the earlier partial `PairCover` formalization is gone. Reported facts are labelled as reported: the "about 97 s in the CI of PR #2" figure belongs to the earlier single-theorem project, was not observed by us, and is mentioned only as such. The placeholder box for the general framework was removed when the framework was delivered.

## R3.5 Complete Lean project in the archive

*Done:* `lean/CoveringC73/` (72 files; the finished v2 project) is in the archive: source, `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`, README, notes, `certs/` (generators and certificates), `witnesses/`, `ci/`, `tools/`, `logs/` (build, axioms, forbidden-token scan, leanchecker); no `.lake`, no `.git`, no `__pycache__`, no machine-specific paths.

## R3.6 Sanity run and the per-point DP for $(58,16)$ and $(76,21)$

*Sanity run:* **all 527 of 527 entries done, 0 false exclusions** (every entry survives; `tool/sanity2_combined.log`).
*Per-point DP:* only the $(58,16;b{=}17)$ cell $(A,e)=(6,12)$ finished (infeasible, `tool/perpoint_dp_58_16_17_6_12.log`). The cells $(6,13)$, $(6,14)$, $(76,21)$ $(7,16)$, $(7,17)$ were stopped without a result (many CPU-hours; box load average 15 to 27) when the scope was frozen (R4.0). Status file: `tool/perpoint_dp_further_cases_status.txt`. The two cases are reported as unresolved further cases (paper Section 6.3), not claimed.

## R3.7 Section 3 proof, response, build, archive test

The Section 3 inequality proof of $C(73,17,2)=23$ is retained unchanged (and is now the case $s=2$ of the tangent inequality of Section 4.2). This is `response3`, answering rounds 3 and 4. `main.pdf` is rebuilt with no overfull boxes. The archive was extracted into an empty directory and tested there; the results are in R4.8.

# Part II. Round 4 (scope frozen at fourteen; reframing)

## R4.0 Scope freeze

No further covering-number searches were run. The `perpoint_dp.py` jobs for $(58,16)$ and $(76,21)$ and all remaining sanity workers were stopped after their state was logged (R3.6). $(58,16)$ and $(76,21)$ appear only in a short "Further cases, not claimed" subsection (Section 6.3) as unresolved candidates; they are not formalized.

## R4.1 Title

At that revision the title was "Fourteen Exact Pair-Covering Numbers via Degree Counting and Formally Verified Integer Certificates." Part IV changes it to "Exact Pair-Covering Numbers via Degree Counting and Formally Verified Integer Certificates."

## R4.2 Reframing around the certificate method and its Lean verification

The abstract, a new "Contributions and structure" paragraph in the introduction, a new Section 4 ("Integer certificates") and a rewritten Section 7 ("Formalization in Lean 4") put the compact integer (Lagrangian) certificates and their machine verification at the centre; the dynamic program and the CP-SAT/MILP models are kept, as Section 6 "Independent computational corroboration". All fourteen values are formalized in Lean 4 end to end (`coveringNumber v k 2 = U` and `IsLeast`, 28 final theorems; no `sorry`, no `native_decide`; axioms only `propext`, `Classical.choice`, `Quot.sound`), including $(48,13)$ with per-point certificates. The paper says explicitly that the Lean project was built on the box and has not run in GitHub CI.

## R4.3 The six pure-count proofs as corollaries of reusable inequalities

Section 4 now has: the **certificate criterion** (Proposition 4.1: a Lagrangian certificate $(m_1,m_2,\ell_a,\ell_c,\beta)$ with margin inequality refutes a local profile); the **tangent inequality** (Lemma 4.2: $a^2+ac\ge(2s+1)a-s(s+1)+c$ for $0\le c\le s(s+1)$; $s=2$ is the inequality of Section 3) and its **tangent criterion** (Corollary 4.3); the **pure-count proposition** (Prop. 4.4: if $r_0(A_{\max}-1)<v-E-1$ no covering exists); and **Corollary 4.5** deriving $C(73,17,2)=23$, $C(36,10,2)=18$, $C(46,13,2)=17$, $C(56,15,2)=19$, $C(66,18,2)=18$, $C(80,22,2)=18$ from them, with the numerical comparisons ($55<63$, $8<9$, $20<21$, $8<9$, $16<23$, $24<25$) and the certificates for every $A>A_{\max}$ in Appendix A (64 integer rows, generated from the archive's `certs.json` and re-verified by `tool/check_certificates.py`). *Honest limitation, stated in the paper:* the tangent criterion alone settles only the large-$A$ profiles in these six cases ($A\ge14,8,8,9,11,12$ respectively); the remaining profiles need certificates with $m_2>0$ or $\ell_c>1$, which are listed in the appendix rather than derived by a closed-form inequality.

## R4.4 How the LP finds certificates, and why it need not be trusted

Section 4.4 explains: for a profile $(A,e)$ or an interval of $e$ the multipliers solve a small LP (maximize the margin subject to the box inequalities at every integer point and the margin at the interval's endpoints, normalization $m_1+m_2\le1$) in `certs/gencert.py` (HiGHS via `scipy.optimize.linprog`); the real solution is rounded to integers over a list of common denominators, $\beta$ is recomputed exactly as the integer-box minimum, the margin is re-checked in exact integers, and the interval of $e$ is bisected on failure; `gencert4.py` does the same for the per-point three-class model with the term $\nu[a\ge1]$ and a bisection on $N$. The generated files contain only integers and Lean's `not_covers_of_caseOK` / `not_covers_of_caseOK4` are proved from the definition of a covering with the checker as hypothesis, so the LP solver is outside the trusted base; tampered or rounded certificates are rejected by the checker (negative tests in `Sanity.lean`). The same arithmetic is repeated in plain Python (`tool/check_certificates.py`: 162 certificates, run by `verify_all.sh --quick`).

## R4.5 Formalized domain $1\le E<v$

Stated explicitly in Section 4.5, in the Lean section, in the domain-table caption, in the abstract and in the READMEs: the checkers require $2\le k\le v$, $(k-1)(r_0-1)+1<v$ and $1\le E<v$; **zero excess ($E=0$, a perfect configuration) is outside the formalized checker's scope**. All fourteen cases lie inside ($E=9,24,26,41,42,42,44,46,47,53,54,55,56,56$).

## R4.6 Aggregate `leanchecker` out of memory: per-module replay in CI

Disclosed in the paper (Section 7) and the Lean README: replaying `CoveringC73.Cases` in one process was killed (exit 137) after 75 s on a 15 GB machine, so it is *not* claimed. Instead `tools/leanchecker_per_module.py` replays each of the 27 theorem-declaring modules in its own process and records wall-clock time and peak RAM; the adapted workflow `lean/CoveringC73/ci/pair-covering-exact-values.yml` has a `lean-kernel-replay` matrix job with one entry per module (27 entries; YAML syntax checked, **not run on GitHub**). Measured on the box (8 cores, load average about 15, mathlib already built; `logs/leanchecker_per_module.log`): all 27 modules exit 0; 5.5 to 29.3 s wall each (257 s total, sequential); peak resident memory 2.9 to 3.6 GB per module, 4.9 GB for `CoveringC73.Upper`. A runner needs about 6 GB of RAM per module replay.

## R4.7 References, tables, scripts, CI jobs and novelty checks updated to fourteen

Paper (abstract, introduction, tables 1 to 5, domain and provenance tables, Section 7 caveats, data availability, Section 6.3), `SUMMARY.md`, `NOVELTY.md` (new v5 freeze paragraph), `LITERATURE.md`, `README.md`, `verify_all.sh` (steps relabelled; new step 5c re-checks all 162 certificates), `verify_witnesses.sh`, `run_all_checks.sh` (picks up `c48_13_2` automatically), the CI workflow (all fourteen solver-free checks, `check_certificates.py`, the per-module replay matrix) and `tool/paper_check.py`. Wording about Mills and Todorov's 1981 to 1985 papers is unchanged: they could be checked only through reviews and citations, and the qualified claim "to our knowledge, no prior proof" stays for the ten lower bounds that do not follow from Hall, Horsley and Stinson (2024); see Part IV.

## R4.8 Package and tests

`pair-covering-revision-v5.tgz` contains the complete Lean source, certificate generators (`gencert.py`, `gencert4.py`, `lagr.py`, `f3.py`, `pp_lp*.py`), certificates (`certs.json`, `certs_extra.json`, `certs4.json`), witnesses, pinned toolchain and manifest, build logs, axiom reports, the per-module replay log and script, and the CI workflow; no `.lake`, no `.git`, no copyrighted PDFs, no absolute machine paths. Tests from a fresh extract: Extracted into an empty directory: `sha256sum -c SHA256SUMS` all 239 files OK (and the Lean project's own `SHA256SUMS`, 73 files, all OK); `verify_witnesses.sh` all 18 designs OK (including `c48_13_2/witness19_ljcr121.txt`: 19 blocks of 13, 1,128/1,128 pairs); `./verify_all.sh --quick` passed in 2 min 47 s wall (1 min 39 s user): step 5b re-proved cells (3,11) and (3,12) infeasible and then `C(48,13,2) >= 19`, and step 5c verified all 162 integer certificates; `./verify_all.sh --full` passed in 17 min 58 s wall (18 min 46 s user), including all fourteen solver-free case checks and per-point HiGHS `RULED_OUT` for (48,13), (58,16) and (76,21). In the same extract, independently: `lake exe cache get` then `lake build` succeeded (18,413 jobs) in 3 min 37 s wall; `lake env lean Axioms.lean` printed 51 axiom lines, all `propext`, `Classical.choice`, `Quot.sound`; `tools/gen_cases.py` left the shipped case files unchanged; the forbidden-token scan was empty; and `tools/leanchecker_per_module.py` on `CoveringC73.Cases.C48_13` and `CoveringC73.General.Checker4` both exited 0 (12.3 s / 3.4 GB and 4.8 s / 3.2 GB). After typographical updates to this response, the paper (a sentence recording the fresh Lean build) and the README (Lean build time set to the 3 min 37 s figure), the archive was rebuilt; checksums, witnesses and `--quick` were re-run on a fresh extract of the final archive (scripts and Lean sources unchanged).

## R4.9 v4 corrections

F4 ($\sum_nc_n\le b-1$) and `verify_all.sh` running `perpoint_dp.py` before `promoted_check.py` with fail-loud behaviour: see R3.1 and R3.2 (code locations `tool/local_ip.py:41`, `tool/perpoint_milp.py:37`; both `--quick`).

## R4.10 This response

`response3.md` / `response3.pdf` originally answered rounds 3 and 4. Part III below was added in v6 and answers the final review of v5.

# Part III. Round 5 (final referee review of v5)

The research scope remains frozen at the fourteen exact covering numbers. No additional mathematical searches or formalization extensions were made. The archive is `pair-covering-revision-v6.tgz`. Pull request #2 is already merged; the corrected files are prepared for pull request #3, which is unmerged.

## R5.1 Section 4.4: nonpositive LP margins are not “feasible”

*Done.* Profiles for which the LP returns a nonpositive margin are now described as *not excluded by the LP relaxation*. The text states that the absence of a certificate does not establish feasibility (the profile may still be infeasible for the dynamic program, for the per-point system (F4), or for a finer certificate), and that the allowed table is an over-approximation used only in that role. The same wording is used for the linear relaxation of cell $(3,10)$ of $(48,13)$.

## R5.2 Section 4.1: certificates imply DP infeasibility, but not conversely

*Done.* Section 4.1 now states that a valid certificate implies infeasibility for the exact local lemma (the dynamic program), because the proof of Proposition 4 shows that no histogram satisfying (F1)--(F3) can exist. The converse need not hold: the criterion is a Lagrangian-dual relaxation with integer multipliers, so a duality or integrality gap is possible, and a profile that is infeasible for the dynamic program need not admit a certificate of this particular form. A profile without a certificate is therefore not excluded by this method; it is kept in the allowed table, which can only weaken the local lemma and cannot make it unsound.

## R5.3 The “Table ??” reference in Corollary 11

*Done.* The broken `
ef{tab:prov}` now points to Table 3 (`tab:wit`, the provenance of the fourteen upper-bound designs). The v6 PDF has no undefined references and no “??” in the text (checked in the LaTeX log and in the extracted PDF text).

## R5.4 Duplicate $(48,13)$ row in Table 1

*Done.* The second $(48,13)$ row, which had been repeated below the rule among the further cases, is removed, as is the double midrule. The caption now says that each of the fourteen claimed cases appears exactly once above the rule, and that the two rows below the rule are the further cases of Section 6.3 (Conjecture 13).

## R5.5 Stale references to thirteen results

*Done.* Current-state wording in the manuscript, `README.md`, `SUMMARY.md`, `NOVELTY.md`, `LITERATURE.md`, the response, the Lean README and notes, and `Axioms.lean` (a comment only) now refers to fourteen results. Historical references are retained where they are intentional (for example the original thirteen cases in the literature discussion, and “the other thirteen values” for the cases that do not need the per-point refinement). $(81,21)$ and $(91,25)$ are marked as not claimed in Table 5.

## R5.6 The two unresolved supplementary results are conjectures

*Done.* Section 6.3 now states Conjecture 13: $C(58,16,2)=18$ and $C(76,21,2)=18$. The upper bounds are established by the verified LJCR 1.2.1 designs. The matching lower bounds are not: what is on record is a two-solver statement (CP-SAT and HiGHS on the per-point model) that $b=17$ is impossible, together with an unfinished solver-free cell check and no Lean verification. The paper no longer writes these as established equalities or as singleton sets.

## R5.7 Certificate counts

*Done, and checked against the certificate files and `tool/check_certificates.py`.* There are between 6 and 16 pooled Lagrangian certificates per case, 162 in total (the column of Table 4 sums to 162). For $(48,13)$ there are seven additional per-point certificates in `certs4.json`. `tool/check_certificates.py` re-checks the 162 pooled certificates and does not cover the seven per-point certificates, which are checked in Lean only; this is now stated in Section 4.4 and in the caption of Table 4.

## R5.8 $E=0$ is not automatically a perfect covering

*Done.* Section 4.5 now says that zero degree excess, $E=0$, means that every point has the minimum degree $r_0$. It is a perfect covering (every pair covered exactly once) only if in addition $s_0=0$; with $s_0>0$ the covering still has repeated pairs. The paper also distinguishes degree excess $E$ from pair excess $s(y)$. The same wording is used in the Lean README and notes.

## R5.9 Editorial consistency pass

*Done.* Attribution and third-party licensing are set out in a new paragraph of the data-availability section and in `LICENSE` (LJCR 1.2.1 and the Canli design are CC BY 4.0; a few designs copied from archived Covering Repository pages have no separate licence statement and are included as factual data with attribution). The Horsley and Gordon--Kuperberg--Patashnik bibliography entries are completed; a Canli entry is added and cited; the LJCR 1.2.1 date is corrected to 10 November 2026. Table numbering is consistent (Tables 1--5, with Corollary 11 pointing to Table 3). Terminology for feasibility, certificates and $E=0$ is as in R5.1, R5.2, R5.7 and R5.8. The LaTeX log has no undefined references and no overfull boxes.

## R5.10--R5.11 The v6 archive, and the pull request

The v6 manuscript, the reproducibility archive, the Lean source and the CI workflow are in `pair-covering-revision-v6.tgz`. Because pull request #2 was already merged (commit `7e4ae52`), these files are prepared for pull request #3. At the time of the first v6 commit that pull request had not yet been opened. The v5 CI on pull request #2 was green at head `06c5167`. Nothing has been posted to Zenodo or submitted.

# Part IV. Novelty correction (6 December 2026)

This part is an author-side correction of the novelty wording. It is not an independent professional review, and it does not change any of the fourteen proofs.

The title is now "Exact Pair-Covering Numbers via Degree Counting and Formally Verified Integer Certificates", in the manuscript, the READMEs, `SUMMARY.md` and this response.

Four lower bounds already follow from Hall, Horsley and Stinson, *Des. Codes Cryptogr.* 92(10) (2024) 2863–2879, arXiv:2309.00213, Theorem 1.5 (arXiv Theorem 1.3) and Lemma 3.4, because $k/v < F(m)$ implies $C(v,k,2)\ge m+1$:

- $(46,13)$: $13/46 < F(16)=(139+\sqrt{1081})/608$, so $C\ge 17$.
- $(62,17)$: $17/62 < F(17)=(147+\sqrt{937})/646$, so $C\ge 18$.
- $(66,18)$: $3/11 < F(17)$, so $C\ge 18$.
- $(73,17)$: $17/73 < F(22)=(239+\sqrt{3529})/1276$, so $C\ge 23$.

The Covering Repository had not recorded these. We did not find the exact values previously stated. The proofs in the paper, including the Lean formalization, are independent of that fractional argument. The other ten lower bounds are, to our knowledge, new: the best published bound we evaluated is the previous repository value. The same theorem also gives $C(45,12,2)\ge 19$, $C(91,25,2)\ge 18$, and $C\ge 15$ for Brink's cells $(47,14)$, $(64,19)$, $(67,20)$, $(81,24)$ and $(84,25)$. Of Brink's cells, $(70,21)$ does not already follow from it. Brink remains credited for the Lean proof that $3v\ge 10k$ implies $C\ge 15$.

The per-point model is not strictly stronger than the pooled model. On a frozen set of 298 cells, the pooled engine rules out ten cells the per-point model does not, and the per-point model rules out six the pooled engine does not. The implemented (F4) omits the block-composition coupling, so summing it does not imply (F1)–(F3). `tool/paper_check.py` now states the published Bryant et al. hypotheses, including $k\ge 4$, the equality-case parity and perfect-square clause, and the exception lists. The sixteen case verdicts are unchanged.

The correction is on the existing head of pull request #3. That pull request stays open and unmerged. Nothing has been posted to Zenodo or submitted.
