# Historical search record

The entries below record intermediate search results. The final attribution is in [the manuscript](preprint/main.pdf) and [the literature assessment](LITERATURE.md). Four lower bounds follow from Hall, Horsley and Stinson; the other ten have qualified novelty in the literature examined.

# Novelty / prior-work check for the 23 cases ruled out by local_ip.py (5 Dec 2026, about 4:00-4:40 AM PT)

Sources checked:
- Live coveringrepository.com t=2 table (form POST, `live/live_t2.json`). For all 23 cases the live U and LB equal Zenodo 1.2.1, so U-1 is still open on the live site.
- Zenodo search, paginated at 25 per page over 8 queries (`lit/zenodo_hits.json`).
- arXiv API (`lit/arxiv2.xml`): no pair-covering lower-bound papers since 2014.
- LJCR low.html / handbook (Gordon–Stinson) theorems on 13 blocks (Greig–Li–van Rees).

Relevant 2026 preprints (none peer reviewed):
- Adam Brink, Zenodo 10.5281/zenodo.24484544 (23 Nov 2026), Lean: **3v >= 10k  =>  C(v,k,2) >= 15**. Covers our 14-block cases
  (47,14), (64,19), (67,20), (81,24), (84,25) (all have 3v >= 10k), and also (70,21). -> ALREADY KNOWN.
- Thomas Ball (Frontier Research Laboratory; ChatGPT-assisted), 30 Nov 2026: C(56,12,2)=28 (10.5281/zenodo.24697581),
  C(51,11,2)=28 (24697420), C(36,8,2)=27 (24696835), C(41,9,2)=27 (24696100). (56,12) is one of our 23 -> ALREADY KNOWN.
  (51,11) and (36,8) are not on our list.
- Zhiyu Xiong (USTC), 10.5281/zenodo.24550537 (26 Nov 2026): C(61,11,2)=39, and Max-Cut Theorem 1.1: C(v,k,2) >= ceil(v(r+2)/(k+2)) for
  v=r(k-1)+1, r<k<=2r. **Remark 2.1 (q-cut)**: C >= ceil(v((q-1)r+q)/((q-1)k+q)) for r<k<=qr. With q=3 this gives
  C(41,11,2) >= ceil(451/25) = 19 and C(45,12,2) >= ceil(495/27) = 19. -> (41,11) and (45,12) ALREADY KNOWN (from a remark).
  It doesn't reach (56,12) (gives 27) or (73,13) (gives 38), and doesn't apply when (k-1) does not divide (v-1).
- Others seen and not relevant to these cells: Gardiner (C(4k,k,2) family plus 7 values: (55,11),(56,8),(65,13),(80,16),(85,17),(90,10),(95,19)),
  Algoflows Capital (upper bounds hitting Schönheim), Noon / Gippini Requeijo (t>=3 DRAT), Faust, Farahani, Özdemir (upper bounds).
- Unresolved: D. T. Todorov, "Lower bounds for coverings of pairs by large blocks", Combinatorica 9 (1989) 217-225
  (asymptotic in k for fixed v/k, "some exact values"). The full text is paywalled and wasn't read. Gordon's tables presumably include its exact values,
  but it can't be ruled out as prior art for the r0=4 cases.

Status of the 23:
| case | b ruled out | known? | indep_check (HiGHS) | standalone DP |
|---|---|---|---|---|
| 47,14 / 64,19 / 67,20 / 81,24 / 84,25 | 14 | Brink 2026 | agree | n/a |
| 56,12 | 27 | Ball 2026 | agree | - |
| 41,11 ; 45,12 | 18 | Xiong 2026 Remark 2.1 | agree | - |
| 58,16 ; 48,13 ; 76,21 | 17/18/17 | - | NOT confirmed -> dropped | - |
| 73,17 | 22 | not found | agree | agree (c73_17_2/) |
| 36,10 ; 46,13 ; 52,14 ; 56,15 | 17/16/18/18 | not found | agree | agree, folders c36_10_2 c46_13_2 c52_14_2 c56_15_2 |
| 66,18 | 17 | not found | agree | agree (tool/sa_66_18_17.log); no proof folder yet |
| 69,19 ; 80,22 ; 70,15 ; 67,18 ; 73,13 ; 91,25 | U-1 | not found | agree | standalone still running / not run (tool/sa_*.log) |

New live gap-1 cases (tool/results_live_new.jsonl, still running): 62,17 (b=17) and 65,14 (b=27) ruled out by local_ip.py only; not yet cross-checked or novelty-checked.

## Todorov 1989 (added ~4:25 AM PT, 5 Dec 2026)
D. T. Todorov, "Lower bounds for coverings of pairs by large blocks", Combinatorica 9(2) (1989) 217-225, doi:10.1007/BF02124682.
The full text is paywalled: Springer returns an HTML access page, saved as lit/todorov.pdf, which is not a PDF. What I could establish:
- Abstract (Springer): the Schönheim bound for C(n,k,2) can be improved "in many cases (k sufficiently large, n/k being fixed). Some exact values ... are also obtained."
- zbMATH review DE 4139757 (D. Raghavarao, via MaRDI Q910408): "this lower bound can be improved in some cases". Keywords: projective planes, affine planes.
- Horsley, "Generalising Fisher's inequality..." (arXiv 1409.0485, Combinatorica 2017), the paper behind most LJCR t=2 lower bounds, cites it once.
  His Theorem 17 (C(v, sq, 2) >= q^2+q near v ~ sq^2, affine-plane regime) "constitutes an improvement on a result of Todorov (see [25, Corollary 4.5])".
- Gordon–Kuperberg–Patashnik 1995 (arXiv math/9502238) used Todorov's *table* [34] (a different paper) for t=2 lower bounds, but only for v <= 32.
- Gippini Requeijo (arXiv 2610.31696) notes that Todorov's bounds concern t=2. Semantic Scholar lists 8 citing works; none restates a theorem covering our parameters.
Assessment: Todorov's results are tied to finite planes, i.e. block counts q^2+q or q^2+q+1 (6, 7, 12, 13, 20, 21, 30, 31, ...), and to the asymptotic regime k -> infinity.
Our new values have b = 17, 18, 19, 23, 28 blocks. None is q^2+q or q^2+q+1, and all have v > 32, outside the 1995 tables.
Horsley's bounds, which improve on Todorov's corollary and are what LJCR records, give only U-1 for each of our cases.
**There is no evidence that Todorov 1989 implies any of our values, but this can't be fully excluded without reading the full text** (MathSciNet wasn't accessible).

## Added checks (4:25 AM PT)
- Xiong Remark 2.1 (q-cut) evaluated for every slack-0 case: it settles (41,11), (45,12) and also (77,20) (q=5 gives ceil(77*21/85) = 20). It does NOT settle (81,21) (19), (73,13) (38) or (56,12) (27; known from Ball instead).
- Brink's 3v >= 10k theorem only concerns 14 blocks.

## Status after round 2 (about 4:30 AM PT)
See SUMMARY.md for the full table. 13 cases passed all three checks with no prior proof found at that time (the fourteenth case, (48,13), was added in v5 and checked the same way, see the (48,13) paragraph below). The 6 Dec 2026 correction at the end of this file finds that the lower bounds for (46,13), (62,17), (66,18) and (73,17) already follow from Hall–Horsley–Stinson 2024; the other ten remain, to our knowledge, new:
(73,17) (36,10) (46,13) (52,14) (56,15) (66,18) (69,19) (80,22) (67,18) (70,15) (73,13) (62,17) (65,14), and (48,13).
For each, a regex search of all Zenodo hit titles and descriptions for "C(v, k, 2)" found nothing, and Xiong's q-cut and Brink's theorem don't apply.
Already known: (77,20), from Xiong's q-cut with q=5.

## Revision v2 additions (5 Dec 2026, afternoon)
- Gardiner index (github.com/renidrag/covering, commit 26628d5f, 27 Oct 2026; RESULTS.json: 205 results, 28 with t=2): none of the 13 original (v,k) pairs appears (and (48,13) does not either; paper Section 6) among the t=2 records. The t=2 records give values 7, 20, 21, 31, 43, 57, 91 (families C(4k,k,2), C(qk,k,2), q^2+q+1, C(6k,k,2)>=43 and single values); ours are 17, 18, 19, 23, 28, 39. NO OVERLAP.
- Todorov 1989 (10.1007/BF02124682): tried Springer page (abstract, preview, 11 references only; JS challenge for scripts), OpenAlex (closed, no repository copy), Semantic Scholar (closed, 8 citing works), zbMATH/MaRDI review (DE 4139757), Horsley 2017 (cites it as [25] Cor. 4.5), GKP 1995 (cites the *table* paper, v<=32), Gippini Requeijo 2026. FULL TEXT NOT OBTAINED. Reference list: Schonheim, Turan, Mills, Todorov's finite-plane and 13-block papers, Rodl, Kuzjurin, Erdos-Hanani. Inference only: results tied to q^2+q / q^2+q+1 blocks and large k with n/k fixed; none of our b+1 in {17,18,19,23,28,39} has that form. Open item for a reader with access.
- Bryant, Buchanan, Horsley, Maenhaut, Scharaschkin, Combinatorica 31 (2011) 507-528, 10.1007/s00493-011-2639-y: new lower bounds on C_lambda(v,k) for designs with at least as many points as blocks (our regime). Full text NOT obtained (closed; citeseerx link returned HTML). Horsley 2017 says d=2 of his Theorem 1 yields their result, and Horsley's bounds are what the repository records (= b in our cases). Inference, flagged as an open check.

## Todorov 1989 and Bryant et al. 2011 READ IN FULL (5 Dec 2026, ~4 PM; PDFs in lit/, not redistributed)
Evaluation script: tool/paper_check.py (log tool/paper_check.log). Statements below quoted from the papers.
Todorov, Combinatorica 9(2) 217-225:
- Thm 2.1: n=s^2+as+1, k=s+a, s>=a>1 => C(n,k,2) > L = s^2+s+1 (i.e. n=sk+1). None of our 15 cases has k | v-1.
- Thm 3.1: n-1=s(k-1), s>3. (A) k>s => C >= s^2+s-2s(s-1)/k. (B) n(n-1)=j mod k, 1<j<k, s<j(k-1)/(j-1) => C > L. Needs (k-1)|(v-1): only (73,13) s=6 and (81,21) s=4.
  (73,13): 42 - 60/13 = 37.38 => >=38 (our 39; repository LB was 38). (81,21): 20 - 24/21 = 18.86 => >=19 (ours 20; repository LB 19). WEAKER, equal to previous LB.
- Cor 3.2 (q prime power >3, n-1=q(k-1), k=qr>2q(q-1)): C=q^2+q. Not applicable ((73,13): q=6 not prime power; (81,21): q=4, 4 does not divide 21, 21 < 24).
- Thm 4.4 (q>=5, j^2>=q-1, k>=(j+1)(q^2-q+1)) => C>=q^2+q; Cor 4.5 exact values. Needs k>=105 for q=5 (our k<=25); candidate (q,j): (5,1) for (65,14),(70,15) needs k>=42; (5,8) for (73,17) needs k>=189; (6,0) for (73,13) needs k>=31 and fails j^2>=q-1. Not applicable.
- Section 2: C=L=q^2+q+1 results (from [6]) need Schoenheim L in {13,21,31,...}; ours are 15,16,22,24,34. Not applicable.
Bryant, Buchanan, Horsley, Maenhaut, Scharaschkin, Combinatorica 31(5) 507-528:
- Thm 3.4 (lambda=1): (v+1)=0 mod (k-1), v(v+1)=0 mod k(k-1), v<=k^2-k-1 (+exceptions) => C>=L+1. Fails for all 15 cases.
- Thm 4.2 (lambda=1): v=0 mod (k-1), v^2+k-1=0 mod k(k-1), v<=k^2-2k+1 => C>=L+1. Holds only for (56,15) (the paper lists it): C(56,15,2)>=16. Ours 19.
- 'Well-known' C>=L+1 if (v-1)=0 mod (k-1) and v(v-1)=1 mod k: fails for (73,13) (=4 mod 13) and (81,21) (=12 mod 21).
VERDICT: neither paper proves any of our 14 lower bounds (nor (91,25), (81,21), which are not claimed). Weaker bounds: (56,15)>=16 (BBHMS), (73,13)>=38 and (81,21)>=19 (Todorov 3.1(A)). Nothing beyond Schoenheim for the other cases among the sixteen checked. No claim downgraded.
The earlier 'Todorov unresolved' caveat is closed for these papers. Still unread: Todorov's 1985/1984 papers, Mills' survey.


## Round 2 additions (5 Dec 2026, evening): free literature review of the remaining sources
See LITERATURE.md. Mills 1979 (blocks < 14 / n <= 3k for t=2), Todorov 1981 (finite planes), 1984 (GF(p) construction, values p^2+p+1), 1985 JCTA and 13-block papers (m <= 13), Todorov's 1986 table (n <= 30): reviews and citations only; all lie outside our parameters (>= 17 blocks, v >= 36, v/k > 3, values not of the form q^2+q+1). Full texts not obtained. Claim kept qualified: 'to our knowledge, no prior proof'.


## Round 4: novelty check for C(48,13,2)=19 (5 Dec 2026, free sources only)
LJCR/Covering Repository live entry (tool/results_gap1.jsonl and live/live_t2.json): 18 <= C(48,13,2) <= 19, upper bound 'Simple construction from (49,13,2)', D. Gordon (LJCR), 04/04/2010; entry page not readable (subscriber-only). Schonheim = 15. tool/paper_check.py (Todorov 1989 Thm 2.1/3.1/4.4, BBHMS Thm 3.4/4.2, 'well-known' bound): nothing beyond 15. Brink (3v >= 10k => 15): irrelevant. Xiong Remark 2.1 (q-cut) requires v = r(k-1)+1; 47 is not divisible by 12. Ball: (41,9),(56,12),(51,11),(36,8) only. Gardiner RESULTS.json: t=2 records with k=13 are at v=52, 65, 78; none at v=48. Citing works of Todorov 1989 / 1985 (OpenAlex, Semantic Scholar): none contains a pair-covering bound at these parameters. Zenodo search (lit/zenodo_search.jsonl): no hit for C(48,13). VERDICT at that time: no prior proof found; claim kept qualified ('to our knowledge'). The 6 Dec 2026 correction agrees for (48,13): Hall–Horsley–Stinson 2024 gives 18, the previous repository bound.

## v5 freeze (5 Dec 2026)
The research scope is frozen at fourteen exact values: the novelty checks above and in the paper cover exactly these fourteen (the original thirteen plus (48,13)). No further search for covering numbers was run in v5. (58,16) and (76,21) are unresolved further cases, not claimed (paper Section 6.3).

## v6 (6 Dec 2026)
No further search for covering numbers was run in v6. The two unresolved further cases are stated only as a conjecture (paper Section 6.3, Conjecture 13): we conjecture $C(58,16,2)=18$ and $C(76,21,2)=18$. The upper bounds are verified LJCR 1.2.1 designs; the matching lower bounds are not established (two-solver evidence only; the solver-free cell checks are unfinished; they are not formalized).

## Novelty correction (6 Dec 2026)

This note corrects the "no prior proof" wording above. It is an author-side exact-arithmetic check against published bounds, not an independent professional review. Nothing here was posted or submitted.

Hall, Horsley and Stinson, Des. Codes Cryptogr. 92(10) (2024) 2863-2879 (arXiv:2309.00213), Theorem 1.5 and Lemma 3.4: k/v < F(m) implies C(v,k,2) ≥ m+1.

Lower bound already implied (exact value not found previously recorded; our proof is independent):
- (46,13): 13/46 < F(16) = (139+sqrt(1081))/608, so C ≥ 17.
- (62,17): 17/62 < F(17) = (147+sqrt(937))/646, so C ≥ 18.
- (66,18): 3/11 < F(17), so C ≥ 18.
- (73,17): 17/73 < F(22) = (239+sqrt(3529))/1276, so C ≥ 23.

To our knowledge the lower bound is new (best published bound we evaluated is the previous repository value): (36,10), (48,13), (52,14), (56,15), (65,14), (67,18), (69,19), (70,15), (73,13), (80,22). Horsley 2017 (Theorems 1, 11 and 14), Todorov 1989, BBHMS 2011, Mills via the HHS table, and Hall–Kelly–Tian do not reach U for these ten. HHS misses them by between about 6e-5 ((80,22)) and 3.7e-3 in F(U-1) - k/v.

Other cells already mentioned here that HHS also settles: (91,25) ≥ 18 = U (the Todorov/BBHMS row "nothing beyond Schönheim" is only about those two papers); (45,12) ≥ 19; and Brink's five cells (47,14), (64,19), (67,20), (81,24), (84,25) ≥ 15. (70,21) is the Brink cell that does not already follow from HHS. Xiong's preprint is still the source we cite for the q-cut argument; HHS is the earlier refereed source for (45,12).

BBHMS in tool/paper_check.py now includes k≥4, the equality/parity/perfect-square clause and the exceptions (5,3), (8,4), (9,6), (14,6) for Theorem 3.4, and the exception (4,3) for Theorem 4.2. Verdicts on the sixteen checked cells are unchanged. (56,15) still receives Theorem 4.2, giving 16.
