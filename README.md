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
