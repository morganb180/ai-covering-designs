#!/usr/bin/env python3
"""Run local_ip.test_case (same knapsack) but with the per-point local model solved by HiGHS instead of CP-SAT."""
import sys, local_ip, perpoint_milp
local_ip.local_feasible=lambda v,k,b,l,e,timeout=None: perpoint_milp.feasible(v,k,b,l,e,True)
v,k,b=map(int,sys.argv[1:4])
print(local_ip.params(v,k,b)); print(local_ip.test_case(v,k,b),flush=True)
