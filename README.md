# Covering designs and fractional matchings

**Philip Morgan Brown · Independent Researcher**

These three preprints study how efficiently blocks can cover all pairs. The first gives a construction. The second matches explicit constructions with lower bounds for finite covering numbers. The third determines a sharp weighted bound for each of three block budgets.

| Paper | Result | Manuscript and verification |
|---|---|---|
| 1. A 302-block covering on 94 points | C(94,6,2) ≤ 302. All 4,371 pairs are checked directly. | [PDF](covering-94/main.pdf) · [construction and checker](covering-94/) |
| 2. Exact Pair-Covering Numbers | Fourteen exact values. Four lower bounds follow from Hall, Horsley and Stinson. The other ten have qualified novelty in the literature examined. | [PDF](pair-covering-exact-values/preprint/main.pdf) · [certificates and Lean proofs](pair-covering-exact-values/) |
| 3. Three Cases of Füredi’s Conjecture | L(14)=7/23, L(22)=9/38 and L(32)=11/57. The second threshold also excludes 22 blocks for Paper 2’s (73,17,2) row. | [PDF](three-cases-furedi/preprint/three-cases.pdf) · [published release](https://github.com/morganb180/ai-covering-designs/releases/tag/three-cases-furedi-v1.0) |

## Reproduce the results

For Paper 1, run `python3 verify.py` in the repository root or the paper directory. For Paper 2, run `bash verify_all.sh --quick` in its directory; the independent Lean build and replay commands are in its [Lean README](pair-covering-exact-values/lean/CoveringC73/README.md). For Paper 3, run `bash verify.sh` in its directory. The published manuscript explains the handwritten real-weight bridge.

Each paper includes citation metadata, provenance and license notices. The first construction builds on the de Heer–Muir design. Paper 2 credits the contributors of the attaining coverings individually. The manuscripts describe the AI assistance used for each project.
