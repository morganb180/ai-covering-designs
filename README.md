# AI-assisted covering designs

## C(94,6,2) ≤ 302

Discovered December 4, 2026, by Morgan Brown in collaboration with Grok (xAI). This 302-block design is a candidate record: the live coveringrepository.com upper bound remains 303, by Jan de Heer and Steve Muir (April 11, 2011). It has not been submitted to the Covering Repository and has not been independently verified there. Optimality is not claimed.

The [construction](C_94_6_2_302.txt) consists of 302 distinct six-element blocks on points 1–94, covering all 4,371 unordered pairs.

## Attribution

- Morgan Brown: research direction and coordination.
- Grok (xAI): computational discovery, solver development and execution.
- ChatGPT (OpenAI): documentation assistance.
- Jan de Heer and Steve Muir: original 303-block construction underlying the search.

## Method

The supplied research notes report deletion of a block with the fewest uniquely covered pairs, leaving four uncovered pairs, followed by Nurmela–Östergård-style simulated annealing. The successful result retained 199 original blocks and replaced 103. The original random seed was not logged, so exact replay of the search is not guaranteed. Verification of the resulting construction is deterministic.

## Verification

Run `python3 verify.py` from the repository root. No external dependencies are required. The verifier checks block counts, sizes, point ranges, duplicate blocks and exhaustive pair coverage.

Expected output: `Blocks: 302; covered: 4371/4371; missing: 0`.

Reference: https://www.coveringrepository.com/

The original third-party construction and checker are not redistributed here pending license review. The search source and full research logs are not yet included.

This repository's own files are released under the MIT License. The 302-block design was found by local search starting from the de Heer–Muir 303-block covering in the La Jolla Covering Repository (CC-BY-4.0); that source design is not redistributed here.

## Candidate pair-covering exact values

[pair-covering-exact-values/](pair-covering-exact-values/) records thirteen candidate exact values: C(73,17,2)=23, C(36,10,2)=18, C(46,13,2)=17, C(52,14,2)=19, C(56,15,2)=19, C(66,18,2)=18, C(69,19,2)=18, C(80,22,2)=18, C(67,18,2)=19, C(70,15,2)=28, C(73,13,2)=39, C(62,17,2)=18, and C(65,14,2)=28.

This is a draft and has not been peer reviewed, and it has not been submitted or posted. To our knowledge, no prior proof of any of these thirteen values exists. The method generalizes Thomas Ball's degree-counting argument for C(41,9,2)=27. Todorov (Combinatorica 1989) and Bryant et al. (Combinatorica 2011) have been read in full; neither proves these bounds. Cases already settled by Adam Brink (Zenodo 10.5281/zenodo.24484544), Thomas Ball (Zenodo 10.5281/zenodo.24697581), or Zhiyu Xiong (Zenodo 10.5281/zenodo.24550537) are not claimed. Three further candidates, C(48,13,2)=19, C(58,16,2)=18, and C(76,21,2)=18, are supplementary only and are not among the thirteen: the per-point model rules out one fewer block, the LJCR designs were checked, and there is no third solver-free implementation.

[lean/CoveringC73/](pair-covering-exact-values/lean/CoveringC73/) is a Lean 4 proof that the covering number C(73,17,2) is 23. Its axioms are `propext`, `Classical.choice`, and `Quot.sound`. It does not use `native_decide`.

Code in the folder is MIT; text and data are CC BY 4.0 ([LICENSE](pair-covering-exact-values/LICENSE)). Reproduce with `bash pair-covering-exact-values/verify_all.sh --quick` and `bash pair-covering-exact-values/run_all_checks.sh`. The folder [README](pair-covering-exact-values/README.md) and the preprint give the sources and the remaining commands.
