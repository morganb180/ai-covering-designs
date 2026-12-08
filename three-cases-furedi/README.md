# Three Cases of Füredi’s Conjecture on Fractional Matchings of Intersecting Hypergraphs

**Philip Morgan Brown, Independent Researcher** · December 2026

How much weight can a pairwise-intersecting family of sets carry if each element can carry at most one unit? The maxima on at most 14, 22 and 32 elements are respectively 23/7, 38/9 and 57/11. In the dual covering formulation the exact values are L(14)=7/23, L(22)=9/38 and L(32)=11/57.

Read the [preprint](preprint/three-cases.pdf), [LaTeX source](preprint/three-cases.tex), [short explanation](EXPLAINER.md) or [manuscript-to-Lean cross-reference](registry/CROSS-REFERENCE.md). The incidence supports and integer multiplicities appear in [Witness.lean](proofs/orders4-5/Witness.lean), [Q4Witness.lean](proofs/orders4-5/Q4Witness.lean) and [Q5Witness.lean](proofs/orders4-5/Q5Witness.lean). Expanding the types gives witnesses with (point count, block size) equal to (69,21), (152,36) and (285,55).

## Reproduce the proofs

Use Bash, Python 3, Git, GNU coreutils, diff, an internet connection and elan. In this directory run:

    elan toolchain install leanprover/lean4:v4.37.0-rc2
    bash verify.sh

The script verifies the checksums, checks all nine dependency commits against the manifest, acquires the upstream cache, builds the project, checks explicit theorem statements and compares the elaborated project dependencies. It kernel-replays each of the 51 project modules, then two supplemental modules for the conditional reconstruction in Appendix B. A successful run exits zero. For a standalone Lake build after dependency setup, run `lake build` in `proofs/orders4-5/`. For an offline replay with the exact upstream packages and their build artifacts already installed, set `SKIP_CACHE=1`. A fresh project build still needs the pinned compiler and upstream artifacts.

See the [kernel replay report](audit/kernel-replay.txt) and [axiom report](audit/axioms.txt). The Lean statements cover arbitrary finite pair coverings with nonnegative rational weights. The introduction gives the handwritten transfer to real weights. The preprint can be typeset from its standalone TeX file with Tectonic or a full TeX Live installation. The bibliography is embedded.

[Citation metadata](CITATION.cff)

## Licensing

The Lean code and verification scripts use the MIT License. The manuscript and construction data use CC BY 4.0. See the [license notice](LICENSE) for scope and attribution.
