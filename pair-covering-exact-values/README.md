# Candidate exact values for thirteen pair covering numbers

These are **candidate new exact values; no prior proof found in the sources listed in [NOVELTY.md](NOVELTY.md); not peer reviewed; not submitted**.

[SUMMARY.md](SUMMARY.md) records the status on 5 Dec 2026: nothing here has been submitted, posted, emailed, or peer reviewed. There, "new" means no prior proof was found on the live coveringrepository.com table, LJCR / Zenodo 1.2.1, a paginated Zenodo search, arXiv, or the papers listed in NOVELTY.md.

The method pads every block to `k` points, so every point has degree at least `r0 = ceil((v-1)/(k-1))` and a low point has degree exactly `r0`. A local lemma limits how many low points a block through a low point can hold, and how much extra degree its other points must carry. A count over the `r0` blocks through one low point then gives a contradiction. This is a generalization of Thomas Ball's degree-counting argument for C(41,9,2). NOVELTY.md records Ball's C(41,9,2)=27 (Zenodo 24696100).

SUMMARY.md reports that three checks agree on each value below:

- **CP:** [tool/local_ip.py](tool/local_ip.py), a per-point model in OR-tools CP-SAT.
- **MILP:** [tool/indep_check.py](tool/indep_check.py), a block-type model in scipy/HiGHS.
- **DP:** [tool/standalone_check.py](tool/standalone_check.py), a pure-Python exhaustive DP. SUMMARY.md says this was copied into each case folder as `check_lower_bound.py`.

In this tree, twelve of the case scripts are that DP with the case's `v`, `k`, and ruled-out block count as the default arguments. [c73_17_2/check_lower_bound.py](c73_17_2/check_lower_bound.py) follows [c73_17_2/PROOF.md](c73_17_2/PROOF.md) by exhaustive enumeration; SUMMARY.md notes that this lemma is also proved by hand.

## The thirteen values

The "was (live)" column is the interval SUMMARY.md records on the live table before this lower bound. The block count in the next column is what the checks rule out. Matching that lower bound with the listed upper bound is what SUMMARY.md treats as the exact value.

| Exact value | Was (live) | Blocks ruled out | Upper-bound source | Upper bound re-verified here? | Folder |
|---|---|---|---|---|---|
| C(73,17,2) = 23 | 22-23 | 22 | Franco Atzeni (local search) | yes | [c73_17_2](c73_17_2/) |
| C(36,10,2) = 18 | 17-18 | 17 | LJCR: two copies of a (18,5,2) covering | yes (rebuilt) | [c36_10_2](c36_10_2/) |
| C(46,13,2) = 17 | 16-17 | 16 | Karsten Schölzel (exhaustive search) | yes | [c46_13_2](c46_13_2/) |
| C(52,14,2) = 19 | 18-19 | 18 | LJCR: multiple of (26,7,2) | yes | [c52_14_2](c52_14_2/) |
| C(56,15,2) = 19 | 18-19 | 18 | LJCR: from (57,15,2) by deleting a point | yes | [c56_15_2](c56_15_2/) |
| C(66,18,2) = 18 | 17-18 | 17 | LJCR: multiple of (33,9,2) (Dambmann) | yes (rebuilt) | [c66_18_2](c66_18_2/) |
| C(69,19,2) = 18 | 17-18 | 17 | Flavio Perona | yes | [c69_19_2](c69_19_2/) |
| C(80,22,2) = 18 | 17-18 | 17 | LJCR: multiple of (40,11,2) | yes | [c80_22_2](c80_22_2/) |
| C(67,18,2) = 19 | 18-19 | 18 | LJCR: from (68,18,2) | no (repository value) | [c67_18_2](c67_18_2/) |
| C(70,15,2) = 28 | 27-28 | 27 | Franco Atzeni (Feb 2026) | no (repository value) | [c70_15_2](c70_15_2/) |
| C(73,13,2) = 39 | 38-39 | 38 | Terenzio Lazzarotto | no (repository value) | [c73_13_2](c73_13_2/) |
| C(62,17,2) = 18 | 17-18 | 17 | Peter S. (30 Sep 2026, live site only) | no (repository value) | [c62_17_2](c62_17_2/) |
| C(65,14,2) = 28 | 27-28 | 27 | Arhan Canli / Quantavane (25 Oct 2026, live only) | no (repository value) | [c65_14_2](c65_14_2/) |

The first eight upper-bound designs in this table were re-verified here. SUMMARY.md marks C(36,10,2) and C(66,18,2) as rebuilt. The last five rely on the repository's listed value: C(67,18,2), C(70,15,2), C(73,13,2), C(62,17,2), and C(65,14,2).

SUMMARY.md also records that real record designs for (73,17), (46,13), (69,19), (66,18), (80,22), and (56,15) were checked against the lemma's ingredients with [tool/verify_on_design.py](tool/verify_on_design.py), and that all of those checks passed.

## Already settled elsewhere (not claimed)

SUMMARY.md records further parameters that this method rules out, and that were already settled. They are not claimed here.

- Adam Brink, Zenodo [10.5281/zenodo.24484544](https://doi.org/10.5281/zenodo.24484544) (23 Nov 2026): `3v >= 10k` implies `C(v,k,2) >= 15`. That covers C(47,14,2), C(64,19,2), C(67,20,2), C(81,24,2), C(84,25,2), and C(70,21,2), each equal to 15.
- Thomas Ball, Zenodo [10.5281/zenodo.24697581](https://doi.org/10.5281/zenodo.24697581) (30 Nov 2026): C(56,12,2) = 28.
- Zhiyu Xiong, Zenodo [10.5281/zenodo.24550537](https://doi.org/10.5281/zenodo.24550537) (26 Nov 2026), Remark 2.1 (q-cut bound): C(41,11,2) = 19, C(45,12,2) = 19, and C(77,20,2) = 20.

## Todorov (Combinatorica 1989)

One caveat remains. D. T. Todorov, "Lower bounds for coverings of pairs by large blocks", Combinatorica 9(2) (1989) 217-225, doi:10.1007/BF02124682, could not be read in full. NOVELTY.md records that the full text is paywalled. Nothing found suggests it covers these cases. NOVELTY.md also records that there is no evidence Todorov 1989 implies any of these values, and that this cannot be fully excluded without reading the full text.

## How to reproduce

Each case folder's `check_lower_bound.py` is pure Python and uses no third-party packages. From this directory:

```bash
bash run_all_checks.sh
```

That runs every `c*/check_lower_bound.py` and exits nonzero if any check fails. A single case is `python3 c73_17_2/check_lower_bound.py` (and the same path for each other case). With no arguments, each script uses its own parameters. A failing check raises `AssertionError` or otherwise exits nonzero.

Optional cross-checks use the other two solvers. They need:

```bash
pip install ortools scipy numpy
```

From this directory, pass `v`, `k`, and the ruled-out block count:

```bash
python3 tool/local_ip.py 73 17 22
python3 tool/indep_check.py 73 17 22
```

The same two commands for the other rows use the parameters in the table: `36 10 17`, `46 13 16`, `52 14 18`, `56 15 18`, `66 18 17`, `69 19 17`, `80 22 17`, `67 18 18`, `70 15 27`, `73 13 38`, `62 17 17`, `65 14 27`. [tool/standalone_check.py](tool/standalone_check.py) takes the same three arguments and is the generic pure-Python DP. [tool/run_indep.sh](tool/run_indep.sh) repeats the HiGHS check over [tool/keep_step1.json](tool/keep_step1.json); run it from `tool/` after the packages above are installed. It calls `python3` (the archive's virtualenv path is not part of this tree).

## Other files

SUMMARY.md also records three parameters that were dropped because CP-SAT rules them out and the weaker MILP model does not: C(58,16,2) at 17 blocks, C(48,13,2) at 18 blocks, and C(76,21,2) at 17 blocks. Those are not counted.

Two further cases were still pending when SUMMARY.md was written. CP-SAT and MILP agree, and the pure-Python DP was still running: C(91,25,2) at 17 blocks, and C(81,21,2) at 19 blocks. SUMMARY.md says the upper bound for (81,21) was rebuilt and verified as three copies of a (27,7,2) covering; that witness is in [c81_21_2](c81_21_2/). Neither pending case is one of the thirteen values above.

Case folders hold `PROOF.md`, `check_lower_bound.py`, logs, and witness designs where the archive included them. Solver logs and the search scripts are under [tool/](tool/).
