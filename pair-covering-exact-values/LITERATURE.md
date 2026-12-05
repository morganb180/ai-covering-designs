# Literature review notes (5 Dec 2026, round 2): sources reached for free

Purpose: record exactly what was and was not read, so that the paper's claim stays "to our knowledge, no prior proof".
Full texts of copyrighted papers are NOT included in the archive.

## Read in full (see NOVELTY.md and tool/paper_check.py)
- D. T. Todorov, "Lower bounds for coverings of pairs by large blocks", Combinatorica 9 (1989) 217-225.
- Bryant, Buchanan, Horsley, Maenhaut, Scharaschkin, Combinatorica 31 (2011) 507-528.
Verdict: neither proves any of the thirteen bounds.

## Not obtainable in full; evaluated through zbMATH Open reviews, citation records and how other papers cite them
zbMATH Open API (https://api.zbmath.org/v1/document/_search?search_string=au:Todorov ...), MaRDI portal, OpenAlex, Semantic Scholar, and the reference lists of Todorov 1989, Gordon-Kuperberg-Patashnik 1995 (lit/gkp.pdf), Horsley 2017, BBHMS 2011.

| source | zbMATH | what the review / citations say | relevance to the 13 cases |
|---|---|---|---|
| W. H. Mills, Covering designs I: coverings by a small number of subsets, Ars Combin. 8 (1979) 199-315 | 0445.05041 (no review text) MR 557075 | Todorov 1989: "C(n,k,2), n<=3k is completely known [5]"; Mills's asymptotic remark: for large n, C(n,k,2)=L(n,k,2) except one congruence class. GKP 1995: for t=2 lower bounds are "explained by Mills and Mullin when it is less than 14 [blocks] or has v<=5, or by Todorov [table] otherwise". | All 13 cases have v/k > 3 (min 46/13) and >= 17 blocks: outside both ranges. |
| Mills, Covering problems (1974); Mills-Mullin, Coverings and packings (1992) | n/a | surveys, cited the same way | same |
| D. T. Todorov, Some coverings derived from finite planes, Coll. Math. Soc. J. Bolyai 37 (Eger 1981; pp. 697-710) | 0565.05017 | finite planes give some C(n,k,2) under restrictions; e.g. n^2-n+5 <= C(n+1,n+1,2) <= n^2-n+6 for n>=6, n-1 a prime power. Todorov 1989 calls Thm 3.1 an extension of [5,6] for n-1 = 0 mod (k-1). | only (73,13) has (k-1) | (v-1); Todorov 1989 Thm 3.1(A) (read) gives 38 there. |
| D. T. Todorov, A method of constructing coverings, Mat. Zametki 35 (1984) 869-876 = Math. Notes 35 456-460 | 0548.05020, 0564.05017 | GF(p) linear algebra; for n = sum a_j p^(t-j), k = sum a_j p^(t-j-1), a_0>=...>=a_t>=0: M(n,k,t) = (p^(t+1)-1)/(p-1) if a_t>0, else in a two-value range | for t=2 the values are p^2+p+1 = 7, 13, 21, 31, 57, 73, 91...; our values 17, 18, 19, 23, 28, 39 are not of this form |
| D. T. Todorov, On some covering designs, JCTA 39 (1985) 83-101 (doi 10.1016/0097-3165(85)90084-6); announcement C. R. Acad. Bulg. Sci. 1984 | 0577.05012 (review by D. Raghavarao), 0553.05032 | characterizes n,k with C(n,k,t)=m for 3(t+1)/2 < m <= 3(t+2)/2 | t=2: m in {5,6}; ours have m >= 17 |
| D. T. Todorov, On the covering of pairs by 13 blocks, C. R. Acad. Bulg. Sci. 38 (1985) 691-694 | 0577.05013 | characterizes n,k with C(n,k,2)=13 | ours >= 17 blocks |
| Todorov, A table for the coverings of pairs (1986, Union of Bulgarian Mathematicians) | 0659.05041 | table of C(n,k,2), n<=30 | v >= 36 here; its lower-bound techniques are in Todorov 1989 (GKP 1995) |
| other Todorov: triples by 8 blocks (1986), A class of covering numbers (1985), Coverings of finite sets (1981), Todorov-Tonchev (1982) | various | different parameters (t=3; v=k(k-1)) | not applicable |

OpenAlex lists 7 works citing Todorov 1985 (JCTA): GKP 1995; a threshold-schemes application; lottery dominating sets; "New lower bounds for t-coverings" (2017); private proximity retrieval codes (2021); two unrelated. None is a pair-covering lower bound for our parameters.

## What remains open
Full texts of Mills 1979 and of the 1981/1984/1985 Todorov papers were not read. We cannot exclude a theorem inside them that implies one of our values, but all available evidence (parameter ranges in the reviews, GKP's summary of where Mills/Todorov are used, Todorov 1989's own summary of earlier results) points the other way. Claim stays: "to our knowledge, no prior proof".
