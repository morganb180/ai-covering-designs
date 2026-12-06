---
title: "Response to the second-round referee report (minor revision) — v3"
author: "Morgan Brown (with computational assistance from Grok, xAI)"
date: "5 December 2026"
---

We thank the referee for the careful second-round report, for independently re-checking all 15 witness designs, and for confirming the accounting lemma and the Pareto-pruning proof. This is a draft; nothing has been posted or submitted. Changes are in `main.tex` / `main.pdf` (v3, 16 pages) and in the archive `pair-covering-revision-v3.tgz`.

**Novelty correction, 6 December 2026 (v6, open pull request #3).** Two statements in this round's reply are superseded. The lower bounds for (46,13), (62,17), (66,18) and (73,17) already follow from Hall, Horsley and Stinson (2024), Theorem 1.5 and Lemma 3.4; to our knowledge the other ten lower bounds are new. The sentence below that called (F4) strictly stronger is not true of the system as implemented: on a frozen set of 298 cells the pooled engine rules out 10 cells the per-point model does not, and the per-point model rules out 6 the pooled engine does not. The current title is "Exact Pair-Covering Numbers via Degree Counting and Formally Verified Integer Certificates". This correction is an author-side check, not an independent professional review.

## 1. Domain of the method and existence of a low point

*Done.* Section 2 now opens with a "Domain" paragraph: the method is stated for $2\le k\le v$ and $0\le E<v$, where $r_0=\lceil (v-1)/(k-1)\rceil$ and $E=bk-vr_0$. A new Lemma (Existence of low points) proves, from first principles and without citing Ball: (i) every degree is at least $r_0$ (this uses $k\ge 2$), so $E\ge 0$; (ii) $\sum_y (d(y)-r_0)=E$, so at most $E$ points are non-low; (iii) if $E<v$ there are at least $v-E\ge 1$ low points. If $E<0$, $b$ blocks are impossible outright; if $E\ge v$ the method is not applied. A new table (Table 2) lists $r_0,s_0,E,v-E$ for every case, and all satisfy the domain. The checkers now assert `2<=k<=v and 0<=E<v` (`tool/standalone_check.py` and the twelve generic per-case `check_lower_bound.py`; the $(73,17)$ script has hard-coded parameters and is unchanged; its re-run still ends with "C(73,17,2) >= 23").

## 2. Indexed-family convention and padding

*Done.* Section 2 now says that "$b$ blocks" means an indexed family $(B_1,\dots,B_b)$ of $k$-subsets, with repeats allowed; degrees and pair multiplicities are counted over indices, and all identities used hold for such families (a repeat of $B_0$ in the local lemma is a block with $a_j=A$, $c_j=h$). Padding argument: if some family of $b'\le b$ blocks of size $\le k$ covers all pairs, enlarge short blocks to size $k$ (possible since $k\le v$) and append $b-b'$ arbitrary $k$-subsets (repeating if necessary); covered pairs stay covered. So "no $b$-family exists" implies $C(v,k,2)\ge b+1$. Conversely, deleting repeated indices never destroys coverage, so the minimum is the same for sets and for indexed families.

## 3. Literature review (free sources only; nothing purchased)

*Done as far as reachable.* Sources: zbMATH Open (API) reviews, MaRDI, OpenAlex and Semantic Scholar citation records, and how Todorov 1989, Gordon–Kuperberg–Patashnik 1995, Horsley 2017 and BBHMS 2011 cite them. **Full texts of Mills (1979) and of Todorov's 1981, 1984 and 1985 papers were not obtained**; we say so in the paper. Findings (new paper subsection in Section 7; `LITERATURE.md`):

* *Mills 1979*: $C(n,k,2)$ is completely known for $n\le 3k$ (Todorov 1989); for $t=2$ Gordon et al. attribute to Mills and Mullin the lower bounds below 14 blocks. All thirteen cases have $v/k>3$ and need $\ge 17$ blocks.
* *Todorov 1981* (finite planes): parameters near $v\approx k^2$; the 1989 paper treats $n-1\equiv 0 \pmod{k-1}$ as an extension of it, and only $(73,13)$ is of that type (Thm 3.1(A) gives 38, already read).
* *Todorov 1984* (Math. Notes): values $p^2+p+1$ ($7,13,21,31,57,73,91,\dots$); ours are $17,18,19,23,28,39$.
* *Todorov 1985* (JCTA 39, and the 13-block paper): $m\le 3(t+2)/2$, i.e. $m\in\{5,6\}$ for $t=2$, and $m=13$. Todorov's 1986 table covers $n\le 30$; our cases have $v\ge 36$.

The claim stays qualified: "to our knowledge, no prior proof" of the ten lower bounds that do not follow from Hall, Horsley and Stinson (2024); see the correction at the top of this file. We cannot exclude a statement inside the unread texts that implies one of our values; the evidence points the other way but does not replace reading them.

## 4. Sanity run and the three CP-SAT/MILP disagreements

**Sanity run.** At the time of writing **340 of 527** entries (Covering Repository entries with $r_0\in\{4,5,6\}$ and $v-E\ge 1$, tested at $b=U$ where a design exists) have been run with **0 false exclusions**. The run is not finished: the remaining entries have $r_0=6$ and large $E$ and are slow. It is continuing in the background (`tool/sanity2.py`, `tool/sanity2_part.py`; logs `tool/sanity2*.log`); the paper states the count at the time of writing, not a completed run.

**The disagreement cases** $C(58,16,2)$ with $b=17$, $C(48,13,2)$ with $b=18$ and $C(76,21,2)$ with $b=17$. *On these three cells the per-point model rules out a value the pooled model leaves. The two models are incomparable in general, not ordered by strength.*

* *Cause.* CP-SAT imposes the local conditions point by point (condition (F4)): for each $y\in B_0$, $\sum_n M_y(n)=d(y)-1$ and $\sum_n (n-1)M_y(n)\le s(y)=s_0+(k-1)t_y$. The MILP and the DP pool the repeat budgets over all low points (F2) and over all points of $B_0$ (F3). (F4) as implemented is sound for the constraints it states, but it does not record how each other block splits its intersection with $B_0$ into low and non-low points, so it does not imply (F1)–(F3). On a frozen set of 298 cells the per-point model rules out six cells the pooled engine does not, and the pooled engine rules out ten the per-point model does not. Adding the composition coupling recovers those ten. The Lean checker `caseOK4` used for (48,13) imposes both.
* *Ablation* (`tool/relax_ablation.py`, $C(58,16,2)$, $b=17$): only pooling over the non-low points matters. For $A\ne 6$ the least feasible extra degree $e_{\min}(A)$ is identical in all variants; for $A=6$ it is 15 per-point and 12 pooled (the DP's value). With 12 the knapsack leaves $L\in\{19,20,21\}$; with 15 none.
* *Independent solver.* The per-point model re-solved with HiGHS (`tool/perpoint_milp.py`, no symmetry breaking, with and without the aggregate upper bound) gives the same local tables as CP-SAT for $A=1,\dots,8$, and the full knapsack with the HiGHS tables (`tool/case_perpoint_milp.py`) rules out all three cases. The solver-free DP leaves $L\in\{19,20,21\}$, $\{7,8,9\}$, $\{24,25\}$ respectively. CP-SAT treats a timeout as "feasible", so timeouts cannot cause false exclusions.
* *Supplementary cases, conditional.* Under the per-point model, $C(48,13,2)\ge19$, $C(58,16,2)\ge18$ and $C(76,21,2)\ge18$. The repository's upper bounds ($19$, $18$, $18$) were first unverified; we have since extracted the three designs from LJCR 1.2.1 (`covers.json`) and checked them with `tool/verify_cover.py`: 19, 18 and 18 blocks of sizes 13, 16 and 21, covering 1128/1128, 1653/1653 and 2850/2850 pairs (`supplementary/`). So the upper bounds are now verified; the lower bounds remain **conditional**: there is **no third, independent, solver-free implementation** of (F4) (only CP-SAT and HiGHS on one hand-proved model). They are reported as supplementary candidates and are **not** added to the thirteen, which are unaffected: all three implementations agree on each of them.

## 5. Reproducibility archive

*Done* (`pair-covering-revision-v3.tgz`): `LICENSE` (MIT for code; CC BY 4.0 for text and data; © 2026 Morgan Brown; the CC BY 4.0 legal text is referenced, see `README.md`), `README.md` with expected runtimes, one-command `./verify_all.sh` (with a `--quick` mode), and a complete `SHA256SUMS`. No nested `.git`, caches, virtual environments, Lean build artefacts, compiled binaries, covers JSON or copyrighted PDFs; the `lean/` folder is deliberately left out of v3 (v2 contained a nested `.git` there).

## 6. Final manuscript

`preprint/main.tex` / `main.pdf` (v3, 16 pages) and this response (`response2.md`, `response2.pdf`).

## Lean

As requested, Lean is described only. Section 6 now states that it describes the state at the previous revision, that nothing in `lean/` changed for v3, that a separate effort is carrying out the full formalization, and that the thirteen values rest on the computations and hand proofs, not on Lean. The referee's stronger Lean request is being handled separately.
