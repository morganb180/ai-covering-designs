#!/usr/bin/env python3
"""Solver-free (pure Python) exhaustive check of the per-point local model on a single cell (A, e).

Cell: block B0 with A low points (one of them the chosen low point x) and h=k-A non-low points with extra degrees
t_y >= 1, sum t_y = e.  For EVERY way of choosing the t_y (all partitions of e-h into at most h parts, added to 1),
the non-low points are grouped into classes of equal t.  The other b-1 blocks have types (a, c_1..c_m): a low points
and c_i points of class i of B0.  Conditions (each is implied by the per-point conditions (F4); pooling inside a class
makes this a relaxation of the per-point model, so 'infeasible' here proves 'infeasible' there):
  sum a_j = (r0-1) A ;  sum c_ji = m_i (r0-1+t_i)
  sum a_j (n_j-1) <= A s0 ;  sum c_ji (n_j-1) <= m_i (s0+(k-1) t_i),   n_j = a_j + sum_i c_ji
The cell is infeasible iff no choice of t admits a multiset of b-1 types satisfying all of them.
Exhaustive DP over the blocks with Pareto pruning of the cost vectors (domination is preserved because the increment of
a type does not depend on the cost vector and all acceptance tests are monotone), as in Proposition 'Soundness of pruning'.
Usage: python3 perpoint_dp.py v k b A e [e2 ...]
"""
import sys, itertools

def partitions(n, maxparts, maxval=None):
    if maxval is None: maxval = n
    if n == 0: yield (); return
    if maxparts == 0: return
    for first in range(min(n, maxval), 0, -1):
        for rest in partitions(n - first, maxparts - 1, first):
            yield (first,) + rest

def pareto(S):
    pts = sorted(S); out = []
    for p in pts:
        if not any(all(q[i] <= p[i] for i in range(len(p))) for q in out):
            out.append(p)
    return out

def feasible_t(v, k, b, A, classes):
    """classes: list of (t_value, m_i). True if the (class-pooled, exhaustive) system has a solution."""
    r0 = -(-(v-1)//(k-1)); s0 = r0*(k-1)-(v-1)
    m = len(classes)
    tgt = [(r0-1)*A] + [mi*(r0-1+ti) for ti, mi in classes]
    bud = [A*s0] + [mi*(s0+(k-1)*ti) for ti, mi in classes]
    sizes = [A] + [mi for ti, mi in classes]
    types = [t for t in itertools.product(*[range(s+1) for s in sizes])]
    # state: tuple of sums -> set of cost tuples
    best = {tuple([0]*(m+1)): {tuple([0]*(m+1))}}
    for jj in range(b-1):
        R = b-2-jj   # blocks still to place after this one
        nb = {}
        for st, fr in best.items():
            for ty in types:
                ns = tuple(st[i]+ty[i] for i in range(m+1))
                if any(ns[i] > tgt[i] or ns[i]+R*sizes[i] < tgt[i] for i in range(m+1)): continue
                n = sum(ty)
                inc = tuple(ty[i]*(n-1) if n >= 1 else 0 for i in range(m+1))
                S = nb.setdefault(ns, set())
                for c in fr:
                    nc = tuple(c[i]+inc[i] for i in range(m+1))
                    if all(nc[i] <= bud[i] for i in range(m+1)): S.add(nc)
        best = {s: pareto(S) for s, S in nb.items() if S}
        # (states with empty cost sets are dropped)
    return tuple(tgt) in best

def cell_feasible(v, k, b, A, e):
    h = k-A
    if h == 0: return e == 0 and feasible_t(v, k, b, A, [])
    if e < h: return False
    for part in partitions(e-h, h):
        ts = [1+x for x in part] + [1]*(h-len(part))
        cl = {}
        for t in ts: cl[t] = cl.get(t, 0)+1
        classes = sorted(cl.items())
        if feasible_t(v, k, b, A, classes): return True
    return False

if __name__ == '__main__':
    v, k, b, A = map(int, sys.argv[1:5])
    for e in map(int, sys.argv[5:]):
        print(f"C({v},{k},2) b={b} A={A} e={e}: per-point(class-pooled) cell feasible = {cell_feasible(v,k,b,A,e)}", flush=True)
