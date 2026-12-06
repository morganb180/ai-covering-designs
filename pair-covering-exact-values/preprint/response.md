---
title: "Response to the referee: Thirteen new exact pair-covering numbers via generalized degree counting (v2)"
author: "Morgan Brown, with computational assistance from Grok (xAI)"
date: "5 December 2026 (draft, not submitted or posted)"
---

We thank the referee for rerunning the MILP checker on all thirteen cases, for enumerating the witnesses, and for finding facts (F1)–(F3) sound. Below, each required revision is answered with what was done and, where relevant, what was *not* done. Section numbers refer to the revised `main.pdf` (12 pages).

**Novelty correction, 6 December 2026 (v6, open pull request #3).** The replies below are the round-1 record. The current manuscript no longer says that no prior proof of every listed value exists. The lower bounds for (46,13), (62,17), (66,18) and (73,17) already follow from Hall, Horsley and Stinson, Des. Codes Cryptogr. 92 (2024) 2863–2879, Theorem 1.5 and Lemma 3.4. To our knowledge the other ten lower bounds are new. The paper is titled "Exact Pair-Covering Numbers via Degree Counting and Formally Verified Integer Certificates". This correction is an author-side check, not an independent professional review.

## 1. Formal accounting lemma (old Section 2.3)

**Done.** Section 2.3 is rewritten. Lemma 1 (Accounting lemma) is stated for the actual number $L$ of low points, with $H=v-L$, $q=\sum(A_i-1)$, $D=L-1+s_0-q$, and proves $L-1\le q\le L-1+s_0$ and $E+D\le\sum e_i\le E+D(E-H+1)$ for $H\ge1$, with $H=0$ treated separately ($E=D=0$). The proof is the slot count ($r_0(k-1)=v-1+s_0$ slots, each other point at least once, so non-low points fill $H+D$ slots) together with $1\le t(z)\le E-H+1$.

**Agreement with the code.** We checked `standalone_check.py` line by line: the bounds, the use of $E-(H-1)$ as the per-point cap, the exclusion of $H>E$ and of $H=0<E$, and $D=0$ forced when $H=0$ all agree with the lemma. The code's pruning bound $\sum e\le E+s_0\cdot\mathrm{maxdup}$ is the lemma's bound weakened by $D\le s_0$, so it is sound. We found no discrepancy. One statement of the old draft (“$\sum(A_i-1)\ge(v-E)-1$”) was for the minimal $L$ only; the new lemma is for actual $L$ and says so. A randomized test (`tool/test_accounting_lemma.py`, 89,381 configurations, 0 violations) and a Lean proof (item 6) back the lemma.

## 2. A=17 arithmetic

**Done; you are right.** The balanced split of 68 into 21 parts is five 4s and sixteen 3s, giving $5\cdot16+16\cdot9=224$ (221 was only the Cauchy–Schwarz value $68^2/21$ rounded up). Since $224>204=12A$ the contradiction stands. We re-verified the other cases of the hand proof: $A=16$: $196>192$; $A=15$: 174/170, 180/172, $\ge190>180$; $A=14$: 154/153, 160/156, 166/159, 176>168, $>184$. Corrected in `main.tex` (Section 3) and in `c73_17_2/PROOF.md`. The correction is also in Lean (`case_A17`). Note: the copy of `PROOF.md` inside PR #2 still says 221; the corrected file is in the v2 archive. (We did not touch GitHub.)

## 3. Five missing upper-bound witnesses

**Done; all five obtained and verified** with the new checker `tool/verify_cover.py` (block size ≤ k, every pair covered). The live Covering Repository now answers download requests with a Cloudflare 403 challenge, so we used other sources:

| case | source | result |
|---|---|---|
| (67,18) | LJCR 1.2.1 `covers.json` (Zenodo 10.5281/zenodo.24119701), first 100 MB by HTTP range | 19 blocks, 2211/2211 pairs. Also rebuilt independently: our annealed (34,9,2) with 19 blocks, doubled, one point deleted |
| (70,15) | LJCR 1.2.1 | 28 blocks, 2415/2415 |
| (73,13) | LJCR 1.2.1 | 39 blocks, 2628/2628 |
| (65,14) | github.com/arhancanli/quantavane-covering-records, commit ad8554a, `coverings/C_65_14_2_28.txt` | 28 blocks, 2080/2080 (LJCR 1.2.1 lists 29) |
| (62,17) | our own simulated annealing, `cover_sa 62 17 18 2 6000000000 0.8`, success at iteration 2,579,703,198 | 18 blocks, 1891/1891. **Rerun reproduced the identical file.** SHA-256 5f3ac6bb…7200 |

All thirteen upper bounds are therefore now verified by explicit designs (Table 2).

## 4. Todorov 1989 (and Bryant et al. 2011)

**Done (update after v2.0; both papers have now been read in full).** The full texts were obtained legitimately (purchased from Springer) and evaluated theorem by theorem against all thirteen cases plus (81,21) and (91,25), with exact arithmetic (`tool/paper_check.py`, `tool/paper_check.log`). Section 8 of the revised paper quotes the theorems and gives a per-case table (Table 3).

* **Todorov (1989):** Thm 2.1 needs $k\mid v-1$ (no case). Thm 3.1 needs $(k-1)\mid v-1$ and applies only to (73,13) ($s=6$) and (81,21) ($s=4$): (A) gives $42-60/13\approx37.38\Rightarrow\ge38$ and $20-24/21\approx18.86\Rightarrow\ge19$, i.e. exactly the bounds already on the repository, one below our 39 and 20. Cor. 3.2, Thm 4.4 and Cor. 4.5 need $k\ge31$–$189$ (we have $k\le25$) or prime-power conditions that fail; the $q^2+q+1$ results need $L\in\{13,21,31,\dots\}$.
* **Bryant et al. (2011):** Thms 3.4 and 4.2 (and the “well-known” $L+1$ condition) give at most $L+1$. Only Thm 4.2 applies to any case: (56,15), giving $\ge16$ (ours: 19), and the paper lists (56,15) itself.

| case | Schönheim $L$ | best prior (these papers) | ours | verdict |
|---|---|---|---|---|
| (36,10) | 15 | 15 | 18 | nothing beyond Schönheim |
| (46,13) | 15 | 15 | 17 | nothing beyond Schönheim |
| (52,14) | 15 | 15 | 19 | nothing beyond Schönheim |
| (56,15) | 15 | 16 | 19 | weaker (BBHMS Thm 4.2) |
| (62,17) | 15 | 15 | 18 | nothing beyond Schönheim |
| (65,14) | 24 | 24 | 28 | nothing beyond Schönheim |
| (66,18) | 15 | 15 | 18 | nothing beyond Schönheim |
| (67,18) | 15 | 15 | 19 | nothing beyond Schönheim |
| (69,19) | 15 | 15 | 18 | nothing beyond Schönheim |
| (70,15) | 24 | 24 | 28 | nothing beyond Schönheim |
| (73,13) | 34 | 38 | 39 | weaker (Todorov Thm 3.1(A) = previous bound) |
| (73,17) | 22 | 22 | 23 | nothing beyond Schönheim |
| (80,22) | 15 | 15 | 18 | nothing beyond Schönheim |
| (81,21) | 16 | 19 | 20 | weaker (Todorov Thm 3.1(A) = previous bound) |
| (91,25) | 15 | 15 | 18 | nothing beyond Schönheim |

**Conclusion (as of this round):** neither paper proves any of our lower bounds, so no claim was downgraded on the strength of Todorov or Bryant et al. Remaining unread sources: Todorov's earlier papers (1981/1984/1985) and Mills' survey. The later correction at the top of this file qualifies four lower bounds by Hall, Horsley and Stinson (2024). For the other ten, the claim stays "to our knowledge, no prior proof".

## 5. Gardiner's index

**Done; no overlap.** Latest commit 26628d5f (27 Oct 2026); `RESULTS.json` has 205 results, 28 with $t=2$. None of the thirteen $(v,k)$ pairs is among them. The $t=2$ records come from families ($C(4k,k,2)$, $C(qk,k,2)$, $q^2+q+1$, $C(6k,k,2)\ge43$) and single values (e.g. $C(55,11,2)=31$, $C(70,14,2)\ge31$); their values (7, 20, 21, 31, 43, 57, 91) differ from ours. Reported in Section 7 (Related work) and `NOVELTY.md`.

## 6. Lean 4

**Partly done; stated honestly in Section 6.** Lean v4.37.0-rc2 + mathlib; `lake build` succeeds, no `sorry`, only `propext`/`Classical.choice`/`Quot.sound`. Formalized: the extra-degree bounds of the accounting lemma (`accounting`), the slot arithmetic (`slots`, `no_nonlow`), the repeat count at one low point (`repeats_at_low_point`, the counting behind F2), and the arithmetic of the (73,17) hand proof (`case_A17`, `case_A16`, `final_count`). **Not formalized:** a Lean definition of covering designs linking these to $C(v,k,2)$ (statements are about abstract finite sets and naturals); (F1), (F3) and the rest of (F2); the $A=15,14,13$ cases; the finite enumeration (DP and knapsack) and the thirteen computations. A plan is in the paper.

## 7. Pareto pruning

**Done.** Section 5.1 gives pseudocode for DP$(A)$ and Proposition 5 with proof: the increment $\delta(a,c)$ is independent of the cost pair, so dominance is preserved by every transition; by induction every unpruned cost pair is dominated by a retained one; and the final acceptance test is monotone, so $\mathrm{Feas}(A)$ is unchanged. The sorted-sweep implementation keeps exactly the minimal elements, and the state truncations discard only histograms that cannot reach the final sums.

## 8. Data availability

**Done.** Section 9 now describes PR #2 (folder `pair-covering-exact-values/`, `run_all_checks.sh`) and says it is **open and unmerged**, worded to hold after merge. It states that this revision's additions (new witnesses, `verify_cover.py`, `tool/sa/`, the accounting test, Lean project, corrected PROOF.md, paper source) are *not in PR #2* and are provided in `pair-covering-revision-v2.tgz`.

## Other changes

* Sanity test count updated (see Section 5): the run was still in progress; no false exclusion so far.
* Table 1 “checked” column now reads yes/rebuilt for all thirteen.

## Not done

* Todorov's earlier papers (1981, 1984, 1985) and the Mills survey, which remain unread (item 4).
* Full Lean formalization (item 6).
* The sanity run over all 527 entries had not finished.
* Nothing was posted, submitted or emailed; GitHub was not touched.
