# Stage 4 feasibility note: verified certificate checker vs. running the DP in Lean

Status: analysis only. Nothing in this note is implemented or machine-checked yet.

## What has to be checked for the other 12 cases
The C(73,17,2) proof here needed no dynamic program: the local lemma closed with one linear
("tangent line") bound `a² + ac ≥ 5a − 6 + c`, and the rest is double counting. The other twelve
cases are currently ruled out by `tool/standalone_check.py`: for each split `A + h = k` it runs an
exhaustive DP over `b − 1` blocks with Pareto pruning, then a knapsack over the `r0` blocks through a
low point. Measured on this box (8 cores, 12 cases run concurrently, so inflated by contention):
3 s for (36,10,2) to about 150 s for (73,13,2) in CPython; (80,22,2) did not finish within 300 s
in that run.

## Option A: run the DP inside Lean by kernel reduction (`decide +kernel`)
* Trusted base: the Lean kernel only (plus the kernel's GMP acceleration of `Nat` arithmetic, which is
  already part of every Lean proof). Same as the theorem delivered here.
* Performance: the kernel is a term rewriter, not a compiled evaluator. For calibration, the
  pair-coverage check of the 23-block witness (2,628 pairs, 23 blocks, `Finset` membership) took
  about 25–30 s of kernel time. The DP does orders of magnitude more work (sets of Pareto pairs,
  nested loops over a and c, for every A), so a direct port is likely to take hours per case or not
  finish. That estimate is not measured.
* Proof effort: moderate. You need a Lean DP function plus a soundness proof that a covering
  yields a feasible DP path (essentially the accounting lemma and the Pareto-pruning lemma).
  The soundness proof is the real work and is needed in every option.

## Option B: `native_decide` (compiled evaluation)
* Performance: comparable to compiled code, so seconds to minutes.
* Trusted base grows: adds the `Lean.ofReduceBool` axiom, the Lean compiler, the C compiler and
  runtime, and any `@[implemented_by]`/`@[extern]` overrides in the libraries used. `#print axioms`
  would show `Lean.ofReduceBool`. The referee asked for this to be disclosed. It is generally
  regarded as weaker than a kernel-checked proof.

## Option C (recommended): untrusted search emits a certificate; Lean checks it with a verified checker
* Python or Rust does the expensive search and writes a small certificate. A Lean checker,
  proved sound once, checks it by `decide +kernel`. Possible certificate shapes:
  1. **Dual or tangent-line certificates** for each infeasible `(A, h)` local-lemma system. Give
     integers `t` (or LP dual multipliers) such that summing `a² ≥ (2t+1)a − t(t+1)` and the linear
     constraints gives a contradiction. Checking is a few integer inequalities per case. This is
     exactly how C(73,17,2) closed here.
  2. **Pruned DP traces** for the cases where no single linear certificate exists. List only the
     Pareto frontier at each layer that the final infeasibility depends on. The checker then
     re-verifies one layer transition at a time. This is still kernel work, but on much smaller
     data than a full DP.
  3. For the final count (the knapsack over the `r0` blocks through a low point), list the reachable
     `(Σ(A−1), Σe)` states. The set is small and quick to check by kernel `decide`.
* Trusted base: the Lean kernel only. No `native_decide`, so the certificate generator stays
  untrusted.
* Performance: certificate checking should take seconds to minutes in the kernel if the certificate
  is mostly of type 1. That is unmeasured until certificates are generated.
* Proof effort: the general soundness theorem (F1–F3 plus the accounting lemma for general
  `(v, k, b)`) is shared by A and C. This project already contains the `(73,17,22)` instance of
  F1, F2, F3 and the double-counting identities (`Lower.star`, `Lower.sum_lam_univ`), written so
  they generalize mechanically.

## Suggested next step
1. Generalize `Lower.lean` from `(73,17,22)` to arbitrary `(v,k,b)` with `r0`, `s0`, `E` as defined in
   `standalone_check.py` (F1, F2, the existence of a low point when `0 ≤ E < v`, and the accounting lemma).
2. For each of the 12 cases, first try to find a type-1 certificate (an LP on the local-lemma system).
   Fall back to type-2 traces only where needed.

## Outcome (v2, 5 Dec 2026)
We took Option C, but the certificates turned out much smaller than DP transition lists. In all 14 cases the
pooled local lemma (F2) is refuted by 6–16 integer Lagrangian certificates. For (48,13) we added 7 per-point
(F4) certificates, which use an integer split on the number of blocks meeting the low points. F3 is checked
by an interval min/max enumeration computed inside the checker, proved complete by `dp_sound`. No DP certificate
was needed. Every case module builds in under 40 s. See README.md and MANUSCRIPT_NOTES.md.
