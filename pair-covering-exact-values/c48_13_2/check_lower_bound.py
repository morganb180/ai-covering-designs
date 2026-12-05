#!/usr/bin/env python3
"""C(48,13,2) >= 19: no 18 blocks of size 13 cover all pairs of a 48-set.
Uses the per-point local conditions (F4) of the paper (Section 5.2): the two cells (A,e)=(3,11),(3,12) are proved infeasible by
the solver-free exhaustive tool/perpoint_dp.py, and only then removed from Feas(A) in the pooled DP (tool/standalone_check.py).
Run from anywhere: python3 c48_13_2/check_lower_bound.py   (needs ../tool next to this folder)."""
import os, sys, subprocess
tool = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'tool')
sys.exit(subprocess.call([sys.executable, os.path.join(tool, 'promoted_check.py'), '48', '13', '18', '3:11', '3:12']))
