# A 302-block covering on 94 points

Philip Morgan Brown · Independent Researcher

Read [the note](main.pdf) or its [LaTeX source](main.tex). A 302-block witness on 94 points establishes C(94,6,2) ≤ 302. The record comparison in the December 2026 audit used the 303-block construction of Jan de Heer and Steve Muir.

Run `python3 verify.py` from this directory. The expected output is recorded in [verification.log](verification.log). The input is [the complete block list](C_94_6_2_302.txt). This finite exhaustive verification uses Python's standard library. The source package contains no Lean formalization of this construction. The original search seed was not recorded. Typeset the note with `tectonic -X compile main.tex`.

The accompanying `cover_sa3.c` is the annealer from the discovery archive. Build it with `cc -O2 cover_sa3.c -lm -o cover_sa3`. Starting from the cited 303-block list, delete the block {2,20,28,77,86,92} and supply the remaining 302 blocks to the annealer. For a new trial, run `./cover_sa3 94 6 2 302 60.0 12345 0.35 0.03 start.txt trial.txt`. The example seed is for a new search; the original seed and shuffle were not logged. The supplied witness can always be verified directly.
