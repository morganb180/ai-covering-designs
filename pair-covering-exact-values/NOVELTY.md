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
See SUMMARY.md for the full table. 13 cases pass all three checks with no prior proof found:
(73,17) (36,10) (46,13) (52,14) (56,15) (66,18) (69,19) (80,22) (67,18) (70,15) (73,13) (62,17) (65,14).
For each, a regex search of all Zenodo hit titles and descriptions for "C(v, k, 2)" found nothing, and Xiong's q-cut and Brink's theorem don't apply.
Already known: (77,20), from Xiong's q-cut with q=5.
